import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s18149 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 8855401018067335692328) (lf 1204363) (lf 1204363)) (node (lf 102266796662930) (lf 1949722) (lf 102266796662930) (lf 102266796662930)) (lf 6241755165) (lf 3285391)) (node (node (lf 7674638256168252833928) (lf 9298239993616737894484) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103916399648939) (lf 135255769301110) (lf 103916399648939) (lf 103916399648939)) (lf 1621361843598065704) (lf 9297942718657935556624)) (node (node (lf 990895282853224588) (lf 7231862342004387381256) (lf 990895282853224588) (lf 990895282853224588)) (lf 116561924391109) (lf 9445854496202495295672) (lf 9298086838244058185752)) (node (node (lf 102266259734699) (lf 1126007668512161806) (lf 102266259734699) (lf 102266259734699)) (lf 51132995624981) (lf 3473693) (lf 9298122869240100470812))) (node (node (node (lf 92369178460297) (lf 7600959373956556062766) (lf 92369178460297) (lf 92369178460297)) (node (lf 134702591025317) (lf 127554355527716) (lf 134702591025317) (lf 134702591025317)) (lf 8523604047) (lf 3219847)) (node (node (lf 117110136316053) (lf 17248927770) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 1071972173189103684) (lf 12685058221) (lf 12685058221)) (lf 138554371571884) (lf 9371909838938003128336)) (node (node (lf 1319069) (lf 9002812823478508863496) (lf 1319069) (lf 1319069)) (lf 1679437) (lf 9445872513900345000124) (lf 7822131141761518780444)) (node (node (lf 103915460010125) (lf 6567788569145960087572) (lf 103915460010125) (lf 103915460010125)) (lf 117112149942421) (lf 3522863) (lf 9297942726354516951070))) (node (node (node (lf 112711552835723) (lf 9298059833138968330294) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258007) (lf 107763280150566) (lf 65424633258007) (lf 65424633258007)) (lf 761945) (lf 5829855753602429288464)) (node (node (lf 118209782210711) (lf 2105594) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 16376496244) (lf 17114325179) (lf 17114325179)) (lf 9445818464107210014928) (lf 7600770210677578252312)) (node (node (lf 12282306727) (lf 1071947980174835724) (lf 12282306727) (lf 12282306727)) (lf 1712209) (lf 9445881518900173848766) (lf 7895990175650529263644)) (node (node (lf 131403384971407) (lf 15973122068) (lf 131403384971407) (lf 131403384971407)) (lf 1777753) (lf 3178821) (lf 9298113863140357341214))) (node (node (node (lf 783713206245908618) (lf 8855392028460266979400) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653868811560468630) (lf 945863685296504900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1777873) (lf 8855139796094808195088)) (node (node (lf 7969822190145161576584) (lf 6124985639985762959368) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1564833) (lf 1684415537855774774) (lf 7895990173451506008088)) (node (node (lf 101716168335497) (lf 82472901722126) (lf 101716168335497) (lf 101716168335497)) (lf 16174948497) (lf 3440913) (lf 8855337961075482624028)) (node (node (lf 16174686381) (lf 15973138454) (lf 16174686381) (lf 16174686381)) (lf 16711884953) (lf 3490133) (lf 9297978760649094119464)))) (node (node (node (node (lf 319497) (lf 9372026945722454507560) (lf 319497) (lf 319497)) (node (lf 64324987412501) (lf 765703207124254756) (lf 64324987412501) (lf 64324987412501)) (lf 16980353243) (lf 3506545)) (node (node (lf 12013723795) (lf 9372081014206750490710) (lf 12013723795) (lf 12013723795)) (node (lf 138001528610995) (lf 15839150130) (lf 138001528610995) (lf 138001528610995)) (lf 136905372803273) (lf 7600959357463881646096)) (node (node (lf 86441664369572614550765582) (lf 6567788562548890320904) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1646665) (lf 139654890217690) (lf 8855401009271242670104)) (node (node (lf 1417261) (lf 15973072910) (lf 1417261) (lf 1417261)) (lf 64327135043605) (lf 3440927) (lf 9372080982320913285148))) (node (node (node (lf 900812294652559497) (lf 9298086850338686091310) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702859460757) (lf 135250937036836) (lf 134702859460757) (lf 134702859460757)) (lf 14967070927) (lf 3441021)) (node (node (lf 954862087250813074) (lf 2105514) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091053) (lf 127557442535506) (lf 16980091053) (lf 16980091053)) (lf 16175194287) (lf 6420169582758764707864)) (node (node (lf 160531650773029) (lf 15973023752) (lf 160531650773029) (lf 160531650773029)) (lf 130306155323533) (lf 1720445434923499582) (lf 9371657643955939688476)) (node (node (lf 6936768500368374268044) (lf 9002758786880050085908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 134704470204565) (lf 3277107) (lf 7822239229252087496734))) (node (node (node (lf 774704907479523466) (lf 9371873831031705026614) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101717107957911) (lf 15839051814) (lf 101717107957911) (lf 101717107957911)) (lf 1056849) (lf 7600743184681767469072)) (node (node (lf 963870386419859607) (lf 6051171642093026263048) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226783) (lf 16510730358) (lf 12819226783) (lf 12819226783)) (lf 1675405039931916340) (lf 9297870665461944008728)) (node (node (lf 22542605918217) (lf 107761535320076) (lf 22542605918217) (lf 22542605918217)) (lf 7583965257) (lf 2105599) (lf 7527082315773431414812)) (node (node (lf 3288719405) (lf 9003056024455457079316) (lf 3288719405) (lf 3288719405)) (lf 5973385289) (lf 3539273) (lf 9372026940224896368670))) (node (node (node (lf 44531361898505) (lf 9298239987019668127816) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639513) (lf 15570649192) (lf 8120639513) (lf 8120639513)) (lf 9445732885817342951584) (lf 7379409277394614468624)) (node (node (lf 1270046982769180699) (lf 1071938084301602824) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1548449) (lf 17114783927) (lf 7600878297068635340824)) (node (node (lf 128105521160357) (lf 765702106136215566) (lf 128105521160357) (lf 128105521160357)) (lf 185823237144659) (lf 3178773) (lf 9298077833243826683932)) (node (node (lf 1466419) (lf 1071972170102095894) (lf 1466419) (lf 1466419)) (lf 12765570287955625000986) (lf 3473755) (lf 7896107275837910876200)))) (node (node (node (node (lf 1122313) (lf 9297978762848117375020) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 1071947981785448484) (lf 134702591025331) (lf 134702591025331)) (lf 14832803997) (lf 3309941)) (node (node (lf 1220629) (lf 1157516373229092878) (lf 1220629) (lf 1220629)) (node (lf 1126004373065261234) (lf 16778674226) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1117024664621220008) (lf 9298059812248247402512)) (node (node (lf 999903581619609750) (lf 1071947979906400264) (lf 999903581619609750) (lf 999903581619609750)) (lf 128107668906181) (lf 2072701) (lf 9298239960631389061144)) (node (node (lf 95119232770189) (lf 1071984264193310734) (lf 95119232770189) (lf 95119232770189)) (lf 102762974726248130400518164) (lf 3195173) (lf 7600815249972386922526))) (node (node (node (lf 93468018966667) (lf 9298113871936450363438) (lf 93468018966667) (lf 93468018966667)) (node (lf 9002857885867424759956) (lf 945849391376908326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14967038111) (lf 3359103)) (node (node (lf 30238650343447) (lf 15570575464) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 135254024044626) (lf 4228309023) (lf 4228309023)) (lf 1974385) (lf 7822122132363240767512)) (node (node (lf 98967590600869) (lf 78074720927756) (lf 98967590600869) (lf 98967590600869)) (lf 990906280989720716) (lf 140204578889967) (lf 7822176177757792567324)) (node (node (lf 97318524510375) (lf 129753781796884) (lf 97318524510375) (lf 97318524510375)) (lf 12618104422856315822102) (lf 3424567) (lf 7600959365160463040542))) (node (node (node (lf 918828892453732493) (lf 9371900852629469298742) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802505322675) (lf 16778575910) (lf 135802505322675) (lf 135802505322675)) (lf 1827033) (lf 9297843639466133225488)) (node (node (lf 84628054252200188107210772) (lf 78074452492296) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 466993) (lf 16779231350) (lf 466993) (lf 466993)) (lf 138555110105300) (lf 7600815246673852039192)) (node (node (lf 57727112241161) (lf 15973056524) (lf 57727112241161) (lf 57727112241161)) (lf 14027448521) (lf 3252619) (lf 7896026204447548293148)) (node (node (lf 3288670225) (lf 11409735702) (lf 3288670225) (lf 3288670225)) (lf 14564384969) (lf 3195219) (lf 7822203205952626606120))) (node (node (node (lf 79724190736521) (lf 9298122896727891165262) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 16510173302) (lf 16711622839) (lf 16711622839)) (lf 2023663) (lf 7379454313390888255504)) (node (node (lf 1286173) (lf 6124994647185017716744) (lf 1286173) (lf 1286173)) (lf 2105529) (lf 66528440393833) (lf 9297978751853001097240)) (node (node (lf 8560081976655523119240) (lf 91268994875406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 120410819158163) (lf 3375385) (lf 9298086840443081441308)) (node (node (lf 168229171806259) (lf 93469628743706) (lf 168229171806259) (lf 168229171806259)) (lf 137453719216338) (lf 3440993) (lf 7896134297435675148328)))) (node (node (node (node (lf 40134926082057) (lf 9298122878036193493036) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517816152213) (lf 97867541135396) (lf 99517816152213) (lf 99517816152213)) (lf 1826911) (lf 3277175)) (node (node (lf 1243039680132513813) (lf 141303217291284) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107381) (lf 15839297604) (lf 12685107381) (lf 12685107381)) (lf 139104127393965) (lf 8855391997673941401616)) (node (node (lf 270365) (lf 1044928581165973512) (lf 270365) (lf 270365)) (lf 1044953874766045380) (lf 139105067245805) (lf 6641539521041959993372)) (node (node (lf 130303739125901) (lf 6125057704176870785044) (lf 130303739125901) (lf 130303739125901)) (lf 121510330785989) (lf 3162407) (lf 9297915704756752678942))) (node (node (node (lf 86321394720907) (lf 9298239972726016966702) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 8560090982201348735014) (lf 1499191) (lf 1499191)) (lf 9371950412022486253726) (lf 3473791)) (node (node (lf 5838725143) (lf 2105582) (lf 5838725143) (lf 5838725143)) (node (lf 8523341855) (lf 134155988795496) (lf 8523341855) (lf 8523341855)) (lf 132507192107241) (lf 9371648634557661675544)) (node (node (lf 1368103) (lf 9395453964) (lf 1368103) (lf 1368103)) (lf 1695823) (lf 140204578824383) (lf 9371702679952213475356)) (node (node (lf 96218744414351) (lf 107762072190996) (lf 96218744414351) (lf 96218744414351)) (lf 1108007568621101266) (lf 3408193) (lf 7822347315643144585246))) (node (node (node (lf 43433863553039) (lf 9372080996614564446262) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642742935) (lf 11946770482) (lf 105015642742935) (lf 105015642742935)) (lf 1810649) (lf 7379400270195359711248)) (node (node (lf 119307280507029) (lf 1071934785766670344) (lf 119307280507029) (lf 119307280507029)) (lf 96718788214909369626001440) (lf 1135043461982617780) (lf 9371702677753190219800)) (node (node (lf 97318121824421) (lf 765693310043062286) (lf 97318121824421) (lf 97318121824421)) (lf 16174948557) (lf 3547567) (lf 9371765730346996776988)) (node (node (lf 11879702697) (lf 1126007669049032726) (lf 11879702697) (lf 11879702697)) (lf 16711885013) (lf 3375445) (lf 7379517376979811090472))) (node (node (node (lf 114910844559497) (lf 8855401042256591503444) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416524441) (lf 137453047726162) (lf 12416524441) (lf 12416524441)) (lf 1908841) (lf 9297915697060171284496)) (node (node (lf 103914386137229) (lf 1125982379341692936) (lf 103914386137229) (lf 103914386137229)) (lf 178125984563269) (lf 9445854497302812360920) (lf 8855337958876459368472)) (node (node (lf 96218878664843) (lf 137450363142158) (lf 96218878664843) (lf 96218878664843)) (lf 119860996235410) (lf 3162395) (lf 9298113862040845713436)) (node (node (lf 837769598330101906) (lf 11945787418) (lf 837769598330101906) (lf 837769598330101906)) (lf 6241820749) (lf 3539297) (lf 7896161319033439420456))))) (node (node (node (node (node (lf 1196170) (lf 9298122875837170237480) (lf 1196170) (lf 1196170)) (node (lf 1482805) (lf 16375513114) (lf 1482805) (lf 1482805)) (lf 8389369885) (lf 3375473)) (node (node (lf 10134659219) (lf 9372026969911710318676) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 107764085456946) (lf 138001394393267) (lf 138001394393267)) (lf 16712081641) (lf 7379517363785671557136)) (node (node (lf 8117414157133615890572) (lf 90169080578056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 13691846853) (lf 140204713140411) (lf 9371873814539030609944)) (node (node (lf 95669055742090) (lf 115458251046926) (lf 95669055742090) (lf 95669055742090)) (lf 64327135158341) (lf 3490077) (lf 9371909845535072895004))) (node (node (node (lf 109961364504713) (lf 8855337970971087274030) (lf 109961364504713) (lf 109961364504713)) (node (lf 134702591025301) (lf 15839035428) (lf 134702591025301) (lf 134702591025301)) (lf 6375989279) (lf 3375485)) (node (node (lf 117110136348821) (lf 11141390374) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 1126015368717549636) (lf 12685058205) (lf 12685058205)) (lf 1135039063399170220) (lf 9298239956233342550032)) (node (node (lf 1319065) (lf 115457848393736) (lf 1319065) (lf 1319065)) (lf 5167947789) (lf 9445872513899808129212) (lf 7895918118056491204636)) (node (node (lf 130304812884133) (lf 91269397528596) (lf 130304812884133) (lf 130304812884133)) (lf 134704470319253) (lf 3162419) (lf 9371729702649489375262))) (node (node (node (lf 112710479126669) (lf 7822347328837284118582) (lf 112710479126669) (lf 112710479126669)) (node (lf 93694038668630720082395158) (lf 1071964474594328614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 761937) (lf 6420151563962208682000)) (node (node (lf 819742003801809042) (lf 17248927980) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819292335) (lf 16510713974) (lf 12819292335) (lf 12819292335)) (lf 9445818464106941382832) (lf 7822131139562495524888)) (node (node (lf 12282355879) (lf 801734201555959820) (lf 12282355879) (lf 12282355879)) (lf 5436465225) (lf 1056895) (lf 8855220867485170778140)) (node (node (lf 8781505959783715651750) (lf 134150351650836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5973401685) (lf 3293509) (lf 9298122870339612098590))) (node (node (node (lf 927828394321764490) (lf 9298113886230101524552) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655849) (lf 129755526807620) (lf 3825655849) (lf 3825655849)) (lf 1777825) (lf 9297861653864642740240)) (node (node (lf 7969822190145161560200) (lf 6567707497755597504520) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 2105535) (lf 17114800375) (lf 8855220865286147522584)) (node (node (lf 97318121808009) (lf 9529671694) (lf 97318121808009) (lf 97318121808009)) (lf 1728595) (lf 3457297) (lf 9298059818845317169180)) (node (node (lf 11879653521) (lf 134150485868566) (lf 11879653521) (lf 11879653521)) (lf 1794139) (lf 3539285) (lf 9371765736944066543656)))) (node (node (node (node (lf 188431) (lf 9372080988917983051816) (lf 188431) (lf 188431)) (node (lf 64324987297813) (lf 6567788577942053109796) (lf 64324987297813) (lf 64324987297813)) (lf 14832853149) (lf 3539313)) (node (node (lf 14161207443) (lf 9372081028500401651824) (lf 14161207443) (lf 14161207443)) (node (lf 138001528610987) (lf 15973367858) (lf 138001528610987) (lf 138001528610987)) (lf 136905372803241) (lf 7822320286348798918672)) (node (node (lf 105014031999119) (lf 91268592222216) (lf 105014031999119) (lf 105014031999119)) (lf 57729259970569) (lf 139654890217658) (lf 9298122867041077215256)) (node (node (lf 97318390292645) (lf 134149948997646) (lf 97318390292645) (lf 97318390292645)) (lf 102762974726248130400632852) (lf 3490079) (lf 6420223629252828135454))) (node (node (node (lf 9597722763) (lf 9371873826633658515502) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 16778559524) (lf 134702322458773) (lf 134702322458773)) (lf 17114587355) (lf 3473789)) (node (node (lf 954862087519248530) (lf 17248927914) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091037) (lf 15839412306) (lf 16980091037) (lf 16980091037)) (lf 17114718415) (lf 6715317487938654404632)) (node (node (lf 160532187643941) (lf 135249057988616) (lf 160532187643941) (lf 160532187643941)) (lf 130306960629957) (lf 14093889002893308837950) (lf 6715371533333206204444)) (node (node (lf 8707709976289488486540) (lf 882798995385647124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8117540287063797563540) (lf 3309875) (lf 8855256897381701435422))) (node (node (node (lf 918820095555379338) (lf 7896161326730020814902) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135802102669491) (lf 15973269542) (lf 135802102669491) (lf 135802102669491)) (lf 663585) (lf 7822104113566684741648)) (node (node (lf 963870386419851410) (lf 6124958618387998687240) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 2048238) (lf 17114325167) (lf 17114325167)) (lf 1675407238955171892) (lf 9371657641756916432920)) (node (node (lf 57727112241189) (lf 115458116829196) (lf 57727112241189) (lf 57727112241189)) (lf 5436416017) (lf 2105597) (lf 9150395794262824747036)) (node (node (lf 3288719401) (lf 10066542614) (lf 3288719401) (lf 3288719401)) (lf 5973385241) (lf 3244363) (lf 9372080983420424912926))) (node (node (node (lf 82209907429036952849072140) (lf 9298113888429124780108) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 1933482) (lf 12416639157) (lf 12416639157)) (lf 1958121) (lf 7822131135164449013776)) (node (node (lf 1270064574955225115) (lf 9002677715489687502856) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 2105533) (lf 16577650871) (lf 7822239225953552613400)) (node (node (lf 128104447385737) (lf 90169483231246) (lf 128104447385737) (lf 128104447385737)) (lf 185823505580115) (lf 3277077) (lf 7822347314543632957468)) (node (node (lf 1378133375436881971) (lf 137454926610454) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 138003542139091) (lf 3318163) (lf 8855337967672552390696)))) (node (node (node (node (lf 22541666230281) (lf 7896134299634698403884) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915996995749) (lf 9002758795676143108132) (lf 103915996995749) (lf 103915996995749)) (lf 16980353229) (lf 3342709)) (node (node (lf 46731190542357) (lf 10805690382) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 9003056040948131495986) (lf 4094009373) (lf 4094009373)) (lf 139104396091597) (lf 7822347307946563190800)) (node (node (lf 999903581619609742) (lf 9002758780282980319240) (lf 999903581619609742) (lf 999903581619609742)) (lf 119310502109321) (lf 1711438235534524508) (lf 9372026936926361485336)) (node (node (lf 130303739125925) (lf 137454792327182) (lf 130303739125925) (lf 130303739125925)) (lf 119311307530437) (lf 3260709) (lf 7822176178857304195102))) (node (node (node (lf 1155085) (lf 9371900848231422787630) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 130853293572134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 17114587343) (lf 3383707)) (node (node (lf 47830836387863) (lf 1933473) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341879) (lf 16778936402) (lf 8523341879) (lf 8523341879)) (lf 1657395039200477232) (lf 7895909108658213191704)) (node (node (lf 11544101029) (lf 8559928838321111941132) (lf 11544101029) (lf 11544101029)) (lf 1062963875027648652) (lf 140204578889951) (lf 7895963154052764991516)) (node (node (lf 97318524510351) (lf 1098971777499824148) (lf 97318524510351) (lf 97318524510351)) (lf 119311441748119) (lf 3522871) (lf 7896107270340352737310))) (node (node (node (lf 1171471) (lf 9150548930943806783542) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 1071972171175837734) (lf 100617327796375) (lf 100617327796375)) (lf 1827025) (lf 5829873768000938803216)) (node (node (lf 84628054252200188107210760) (lf 7748272096877392019464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1056825) (lf 130857723117650) (lf 1056825) (lf 1056825)) (lf 138555110105268) (lf 7895963151853741735960)) (node (node (lf 57727112224777) (lf 135249326424076) (lf 57727112224777) (lf 57727112224777)) (lf 16174948559) (lf 3350935) (lf 8043600157037493141532)) (node (node (lf 7583703081) (lf 1098971777634041878) (lf 7583703081) (lf 7583703081)) (lf 16711885015) (lf 3227987) (lf 7895990182247599030312))) (node (node (node (lf 97316511015049) (lf 9371909873022863589454) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622761) (lf 2048170) (lf 12416622761) (lf 12416622761)) (lf 1958055) (lf 7600815242275805528080)) (node (node (lf 15944730714125) (lf 7231799291609604079624) (lf 15944730714125) (lf 15944730714125)) (lf 2105505) (lf 136905775554793) (lf 9371765728147973521432)) (node (node (lf 8560118005452542083208) (lf 1071947980309053454) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 120410953375891) (lf 3408153) (lf 7896161312436369653788)) (node (node (lf 102816619602099) (lf 11140382746) (lf 102816619602099) (lf 102816619602099)) (lf 137453853434066) (lf 3473761) (lf 8855364989270316662824)))) (node (node (node (node (lf 110511187435657) (lf 9372080991117006307372) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702322573477) (lf 107763145932836) (lf 134702322573477) (lf 134702322573477)) (lf 6376054863) (lf 3309943)) (node (node (lf 99516071190675) (lf 10805755926) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685107373) (lf 15973515332) (lf 12685107373) (lf 12685107373)) (lf 138554573168844) (lf 9298113855443775946768)) (node (node (lf 270361) (lf 129753781698568) (lf 270361) (lf 270361)) (lf 1044953874766045320) (lf 139105067245789) (lf 6715326497336932417564)) (node (node (lf 97318390243469) (lf 90169885884436) (lf 97318390243469) (lf 97318390243469)) (lf 134705007206611) (lf 3211559) (lf 9297933719155262193694))) (node (node (node (lf 95117487743115) (lf 9372026949020989390894) (lf 95117487743115) (lf 95117487743115)) (node (lf 34638307680295) (lf 1071954578989531174) (lf 34638307680295) (lf 34638307680295)) (lf 778333) (lf 3506559)) (node (node (lf 47832447049751) (lf 16375881844) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325111) (lf 135255500439656) (lf 12819325111) (lf 12819325111)) (lf 132507192107217) (lf 6198817661073102192664)) (node (node (lf 30239724216359) (lf 90169349013516) (lf 30239724216359) (lf 30239724216359)) (lf 1504253957957607438) (lf 140204578693311) (lf 7895981168451274506268)) (node (node (lf 131403384971431) (lf 115458653700116) (lf 131403384971431) (lf 131403384971431)) (lf 1108004270019068054) (lf 3440961) (lf 9371873817837565493278))) (node (node (node (lf 5301854223) (lf 8855365006862502707272) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651925158) (lf 129754318848050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810641) (lf 7600761199080276983824)) (node (node (lf 119307280490633) (lf 9076437670186895654920) (lf 119307280490633) (lf 119307280490633)) (lf 1564861) (lf 2023543) (lf 7895981166252251250712)) (node (node (lf 101716168335525) (lf 81373390077966) (lf 101716168335525) (lf 101716168335525)) (lf 14027432081) (lf 3178765) (lf 7600959364060951412764)) (node (node (lf 16174686383) (lf 115458787917846) (lf 16174686383) (lf 16174686383)) (lf 14564368537) (lf 3391829) (lf 7822239234749645635624))) (node (node (node (lf 7674566190327676371080) (lf 9298122900026426048596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 129757942726760) (lf 16711622825) (lf 16711622825)) (lf 62129453998121) (lf 7379481334988652527632)) (node (node (lf 846764701413179532) (lf 747672307484540936) (lf 846764701413179532) (lf 846764701413179532)) (lf 178126521434181) (lf 9445854497302812360888) (lf 9298059816646293913624)) (node (node (lf 102815948431499) (lf 7231925395697705566222) (lf 102815948431499) (lf 102815948431499)) (lf 119861130453138) (lf 3244315) (lf 9371900838335818137628)) (node (node (lf 102266796671155) (lf 137452107366426) (lf 102266796671155) (lf 102266796671155)) (lf 8389369941) (lf 3211625) (lf 8855392010868080934952))))) (node (node (node (node (node (lf 122889) (lf 9371909852132142661672) (lf 122889) (lf 122889)) (node (lf 29140480991253) (lf 16509747226) (lf 29140480991253) (lf 29140480991253)) (lf 14832853205) (lf 3408241)) (node (node (lf 12013707411) (lf 9372081013107238862932) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 115460666966066) (lf 138001394393259) (lf 138001394393259)) (lf 16712016073) (lf 7822239221555506102288)) (node (node (lf 1302559) (lf 7748371176069194350600) (lf 1302559) (lf 1302559)) (lf 14228717765) (lf 139105067032763) (lf 7896161310237346398232)) (node (node (lf 102266125508746) (lf 127552879132686) (lf 102266125508746) (lf 102266125508746)) (lf 46734814781461) (lf 3522845) (lf 9298239962830412316700))) (node (node (node (lf 109962438246537) (lf 9298059828740921819182) (lf 109962438246537) (lf 109962438246537)) (node (lf 103915996881045) (lf 15973253156) (lf 103915996881045) (lf 103915996881045)) (lf 8523603999) (lf 3391869)) (node (node (lf 810733705035423890) (lf 17248337958) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16980091061) (lf 137454792769604) (lf 16980091061) (lf 16980091061)) (lf 17114734831) (lf 9372080975723843518480)) (node (node (lf 1319057) (lf 127552476479496) (lf 1319057) (lf 1319057)) (lf 130306155323589) (lf 9445872510601273245884) (lf 8855148809891132719132)) (node (node (lf 130303739076749) (lf 8560036929110215540756) (lf 130303739076749) (lf 130303739076749)) (lf 134704738771093) (lf 3195187) (lf 7379517371482252951582))) (node (node (node (lf 112711552868493) (lf 8855364996966898057270) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407757334) (lf 115459861659686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1056861) (lf 6715299469142098378768)) (node (node (lf 963857191877664914) (lf 5534653800828964536328) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819292319) (lf 2048236) (lf 12819292319) (lf 12819292319)) (lf 2007157) (lf 7895918115857467949080)) (node (node (lf 100067236446375) (lf 11409653772) (lf 100067236446375) (lf 100067236446375)) (lf 7583965263) (lf 1056893) (lf 9297942725255005323292)) (node (node (lf 8781505959783715618958) (lf 135249863294996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5973401673) (lf 3342661) (lf 9371909846634584522782))) (node (node (node (lf 927837190414786698) (lf 8855401035659521736776) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655833) (lf 1098986072627380292) (lf 3825655833) (lf 3825655833)) (lf 2105553) (lf 9371648630159615164432)) (node (node (lf 50029859676187) (lf 81372987424776) (lf 50029859676187) (lf 50029859676187)) (lf 1548473) (lf 16712130775) (lf 9297942723055982067736)) (node (node (lf 128104984289445) (lf 1044913185855062030) (lf 128104984289445) (lf 128104984289445)) (lf 50033618231379) (lf 3490065) (lf 9371846795140289593372)) (node (node (lf 16174686377) (lf 135249997512726) (lf 16174686377) (lf 16174686377)) (lf 6376087579) (lf 3359063) (lf 7600959370658021179432)))) (node (node (node (node (lf 319503) (lf 7895990184446622285868) (lf 319503) (lf 319503)) (node (lf 101716973740197) (lf 7231871364596804927524) (lf 101716973740197) (lf 101716973740197)) (lf 14832804045) (lf 3178869)) (node (node (lf 14161436819) (lf 10805641224) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 134152364916786) (lf 138001260109995) (lf 138001260109995)) (lf 132506789159081) (lf 7896107262643771342864)) (node (node (lf 855771900802154638) (lf 8560036922513145774088) (lf 855771900802154638) (lf 855771900802154638)) (lf 12101532535098593320968) (lf 138555311210682) (lf 9371909843336049639448)) (node (node (lf 130304007577771) (lf 135249460641806) (lf 130304007577771) (lf 130304007577771)) (lf 102762974708232082422267924) (lf 3522847) (lf 6715371534432717832222))) (node (node (node (lf 11476770955) (lf 7896161322331974303790) (lf 11476770955) (lf 11476770955)) (node (lf 6936804533563976614036) (lf 801734203300790310) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14967070879) (lf 3506557)) (node (node (lf 954862087519273109) (lf 11946696754) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564735) (lf 15973630034) (lf 1564735) (lf 1564735)) (lf 17114718383) (lf 7379400274593406222360)) (node (node (lf 160532187676709) (lf 16778330120) (lf 160532187676709) (lf 160532187676709)) (lf 130305886822541) (lf 1720445434923302974) (lf 7379454319987958022172)) (node (node (lf 1433647) (lf 11409719316) (lf 1433647) (lf 1433647)) (lf 1761367) (lf 3326259) (lf 9297978755151535980574))) (node (node (node (lf 918828891648401546) (lf 8855392018564662329398) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717107859607) (lf 134151559610406) (lf 101717107859607) (lf 101717107859607)) (lf 106390194915959185433296928) (lf 7895891089861657165840)) (node (node (lf 1253401) (lf 6567680476157833232392) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 135256305746036) (lf 17114325151) (lf 17114325151)) (lf 136905641074869) (lf 6420223625954293252120)) (node (node (lf 26940786663433) (lf 127552744914956) (lf 26940786663433) (lf 26940786663433)) (lf 7583965201) (lf 2105593) (lf 7379517370382741323804)) (node (node (lf 7583703087) (lf 90170020102166) (lf 7583703087) (lf 7583703087)) (lf 5973286937) (lf 3359055) (lf 6715398561528040243240))) (node (node (node (lf 82209907429036952849072136) (lf 7896161339924160348238) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 1949866) (lf 12416639145) (lf 12416639145)) (lf 2023657) (lf 7895918111459421437968)) (node (node (lf 1270064576834273307) (lf 675614712641273864) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1515697) (lf 1144050661371592886) (lf 7896026202248525037592)) (node (node (lf 128104984289417) (lf 1071946880797409294) (lf 128104984289417) (lf 128104984289417)) (lf 185823505596499) (lf 3293461) (lf 7896134290838605381660)) (node (node (lf 168228903354419) (lf 747687700647411738) (lf 168228903354419) (lf 168228903354419)) (lf 138003676356819) (lf 3375457) (lf 9298059825442386935848)))) (node (node (node (node (lf 40133852274697) (lf 9298086849239174463532) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915996995733) (lf 11409850404) (lf 103915996995733) (lf 103915996995733)) (lf 14832738461) (lf 3211639)) (node (node (lf 1243022086335823893) (lf 17248141326) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8389107757) (lf 115461874925636) (lf 8389107757) (lf 8389107757)) (lf 139104396091565) (lf 9298086833846011674640)) (node (node (lf 8191210140627843072142) (lf 9076545756577952743432) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 128106595131529) (lf 1711438235534327868) (lf 9372080980121890029592)) (node (node (lf 103915460059277) (lf 82473304375316) (lf 103915460059277) (lf 103915460059277)) (lf 134704738771155) (lf 3309861) (lf 7895963155152276619294))) (node (node (node (lf 24740957921293) (lf 9298122879135705120814) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857884217955877012) (lf 1098971778707783718) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14966972575) (lf 3408255)) (node (node (lf 47832447000599) (lf 2105580) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243487) (lf 15839592552) (lf 4228243487) (lf 4228243487)) (lf 13577380161131920359472) (lf 8855139800492854706200)) (node (node (lf 12080971941) (lf 765693309908844556) (lf 12080971941) (lf 12080971941)) (lf 1062970472298815628) (lf 140204578889919) (lf 9150341751067296202780)) (node (node (lf 131403519221931) (lf 97866467393556) (lf 131403519221931) (lf 131403519221931)) (lf 122609976631447) (lf 3350935) (lf 8855337962174994251806))) (node (node (node (lf 25840603766799) (lf 9298239977124063477814) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418983) (lf 1099009162103128102) (lf 135801968418983) (lf 135801968418983)) (lf 2105567) (lf 6198808649475800924176)) (node (node (lf 84628054252200188107194376) (lf 8559928836122088685576) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 401441) (lf 137454792884306) (lf 401441) (lf 401441)) (lf 136355885252788) (lf 8855193843688383250456)) (node (node (lf 89464347826477860678582280) (lf 6051198666989325418510) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14027448465) (lf 3482023) (lf 8855256896282189807644)) (node (node (lf 7583703057) (lf 97866601611286) (lf 7583703057) (lf 7583703057)) (lf 14564384921) (lf 3293523) (lf 9297942731852075089960))) (node (node (node (lf 114908697059465) (lf 9298239990318203011150) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622745) (lf 129756466331730) (lf 12416622745) (lf 12416622745)) (lf 2023591) (lf 7895963147455695224848)) (node (node (lf 33537050976269) (lf 82472499068936) (lf 33537050976269) (lf 33537050976269)) (lf 9445588753034933305504) (lf 136905775554777) (lf 7822320290746845429784)) (node (node (lf 8560118009301034123400) (lf 11409670158) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119861130461395) (lf 3424537) (lf 8043735265026314502172)) (node (node (lf 100617462112403) (lf 130853024088090) (lf 100617462112403) (lf 100617462112403)) (lf 6241869909) (lf 3490145) (lf 9298086847040151207976)))) (node (node (node (node (lf 110512261177481) (lf 7379517380278345973806) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702322573461) (lf 8560172045895129923620) (lf 134702322573461) (lf 134702322573461)) (lf 8523604055) (lf 3449251)) (node (node (lf 99516339626131) (lf 17248206870) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685107357) (lf 134153572876356) (lf 12685107357) (lf 12685107357)) (lf 138554573168812) (lf 9371900831738748370960)) (node (node (lf 270353) (lf 1098971776694517768) (lf 270353) (lf 270353)) (lf 745549) (lf 139105067180221) (lf 7379409283991684235292)) (node (node (lf 130304007577765) (lf 8560027921910960783380) (lf 130304007577765) (lf 130304007577765)) (lf 121510330785941) (lf 3424553) (lf 7379481342685233922078))) (node (node (node (lf 95118293049483) (lf 9372080992216517935150) (lf 95118293049483) (lf 95118293049483)) (node (lf 30239992635415) (lf 9002812839971183280166) (lf 30239992635415) (lf 30239992635415)) (lf 778329) (lf 3539327)) (node (node (lf 5838921751) (lf 16510099574) (lf 5838921751) (lf 5838921751)) (node (lf 12819325103) (lf 16779116648) (lf 12819325103) (lf 12819325103)) (lf 132507192107185) (lf 6420178589958019465240)) (node (node (lf 1324087980348211239) (lf 6567788564747913576460) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 131405666967695) (lf 9445881521099733975230) (lf 7600842270470639566876)) (node (node (lf 105015105904783) (lf 127553281785876) (lf 105015105904783) (lf 105015105904783)) (lf 1108007568621101206) (lf 3522881) (lf 7896161313535881281566))) (node (node (node (lf 43433863667727) (lf 9298086864632337252424) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076626847213796245654) (lf 1098976177022730290) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2105565) (lf 7822122127965194256400)) (node (node (lf 6789122479188201341064) (lf 5534689829625983565832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1564857) (lf 69826975031351) (lf 7600842268271616311320)) (node (node (lf 92919941079177) (lf 8559955861018387841038) (lf 92919941079177) (lf 92919941079177)) (lf 16174948553) (lf 3293453) (lf 7822320292945868685340)) (node (node (lf 11879686313) (lf 127553416003606) (lf 11879686313) (lf 11879686313)) (lf 16711885001) (lf 3424597) (lf 7896026211044618059816))) (node (node (node (lf 7674638256168252850316) (lf 9371909876321398472788) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 1099005863836680296) (lf 16711622809) (lf 16711622809)) (lf 66527500509225) (lf 7822203192758487072784)) (node (node (lf 990879889489035404) (lf 1044909887320178696) (lf 990879889489035404) (lf 990879889489035404)) (lf 178126521466949) (lf 9445854497302812229816) (lf 7896134288639582126104)) (node (node (lf 102816082649227) (lf 97866064740366) (lf 102816082649227) (lf 102816082649227)) (lf 1744981) (lf 3293467) (lf 8855401011470265925660)) (node (node (lf 100067639189650) (lf 15570108442) (lf 100067639189650) (lf 100067639189650)) (lf 6241820701) (lf 3260777) (lf 9298113868637915480104))))) (node (node (node (node (node (lf 188425) (lf 9298239969427482083368) (lf 188425) (lf 188425)) (node (lf 64324987412517) (lf 2048026) (lf 64324987412517) (lf 64324987412517)) (lf 14832853197) (lf 3457393)) (node (node (lf 14161191059) (lf 9298239994716249522262) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276715) (lf 127555295051826) (lf 105015911276715) (lf 105015911276715)) (lf 16712016041) (lf 9297978747454954586128)) (node (node (lf 17044242358287) (lf 9076536749378697986056) (lf 17044242358287) (lf 17044242358287)) (lf 14228750533) (lf 140204578660539) (lf 9371900836136794882072)) (node (node (lf 102266259726474) (lf 15838855182) (lf 102266259726474) (lf 102266259726474)) (lf 64327135158293) (lf 3359007) (lf 9372026939125384740892))) (node (node (node (lf 109962438312073) (lf 7822347324439237607470) (lf 109962438312073) (lf 109962438312073)) (node (lf 134702859460773) (lf 134151425392676) (lf 134702859460773) (lf 134702859460773)) (lf 14967070935) (lf 3416479)) (node (node (lf 954848893111279762) (lf 1392801) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992669) (lf 1126035159927144516) (lf 12684992669) (lf 12684992669)) (lf 16175194319) (lf 5829873772398985314328)) (node (node (lf 1351717) (lf 15838806024) (lf 1351717) (lf 1351717)) (lf 114912724033677) (lf 2089087) (lf 9297870667660967264284)) (node (node (lf 130304812884109) (lf 1071947980711706644) (lf 130304812884109) (lf 130304812884109)) (lf 121510330671253) (lf 3227955) (lf 7600878300367170224158))) (node (node (node (lf 112711552966797) (lf 9298086854736732602422) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 127554489745446) (lf 101717107957927) (lf 101717107957927)) (lf 729169) (lf 7379382255796850196496)) (node (node (lf 963870386017198226) (lf 8559919828922833928200) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325175) (lf 16376512628) (lf 17114325175) (lf 17114325175)) (lf 1675407239156768820) (lf 8855148807692109463576)) (node (node (lf 1384489) (lf 97865930522636) (lf 1384489) (lf 1384489)) (lf 5436465169) (lf 1056881) (lf 9371729701549977747484)) (node (node (lf 1450033) (lf 16778428436) (lf 1450033) (lf 1450033)) (lf 5973401625) (lf 3490121) (lf 9298239963929923944478))) (node (node (node (lf 927837191354318991) (lf 9298122893429356281928) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825541145) (lf 14094254162) (lf 3825541145) (lf 3825541145)) (lf 1712289) (lf 6198817656675055681552)) (node (node (lf 50031738724379) (lf 8559955857719852957704) (lf 50031738724379) (lf 50031738724379)) (lf 1548465) (lf 16712130743) (lf 7379517368183718068248)) (node (node (lf 101716168319113) (lf 6125057700878335901710) (lf 101716168319113) (lf 101716168319113)) (lf 1522266157846528083) (lf 3522833) (lf 7822338307344378200092)) (node (node (lf 16174686353) (lf 16778444822) (lf 16174686353) (lf 16174686353)) (lf 6107586587) (lf 3424599) (lf 7822320299542938452008)))) (node (node (node (node (lf 319511) (lf 9297942734051098345516) (lf 319511) (lf 319511)) (node (lf 101716973740181) (lf 91270471270436) (lf 101716973740181) (lf 101716973740181)) (lf 16980353237) (lf 3277173)) (node (node (lf 945853788350218387) (lf 141303217225740) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 855787295844221098) (lf 135251876560946) (lf 855787295844221098) (lf 855787295844221098)) (lf 136904835670185) (lf 8855337954478412857360)) (node (node (lf 999887088878010510) (lf 1062940780651659272) (lf 999887088878010510) (lf 999887088878010510)) (lf 114912455598217) (lf 139654822838458) (lf 9298140881439586730008)) (node (node (lf 103915460059301) (lf 16778379278) (lf 103915460059301) (lf 103915460059301)) (lf 102762974726246480931749908) (lf 3178789) (lf 7379454321087469649950))) (node (node (node (lf 11476787339) (lf 8855392014166615818286) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 11409866790) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 17114587351) (lf 3539325)) (node (node (lf 1237015) (lf 17248436274) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 134154512400466) (lf 4228309039) (lf 4228309039)) (lf 1144046262788145326) (lf 7600761203478323494936)) (node (node (lf 99517413531813) (lf 130857722511368) (lf 99517413531813) (lf 99517413531813)) (lf 130306960629901) (lf 14093889002893308837950) (lf 7600815248872875294748)) (node (node (lf 11142112670088899641358) (lf 945849390168948756) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 65426781003799) (lf 3359031) (lf 9371765731446508404766))) (node (node (node (lf 918828892453707914) (lf 9298113876334496874550) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015642841239) (lf 135251071254566) (lf 105015642841239) (lf 105015642841239)) (lf 1827037) (lf 8855121781696298680336)) (node (node (lf 13745439023113) (lf 7231763262812585050120) (lf 13745439023113) (lf 13745439023113)) (node (lf 516129) (lf 16779214964) (lf 516129) (lf 516129)) (lf 139104664330421) (lf 6715371531134182948888)) (node (node (lf 31338833174537) (lf 15838838796) (lf 31338833174537) (lf 31338833174537)) (lf 14027448525) (lf 2105585) (lf 7822239228152575868956)) (node (node (lf 3288702993) (lf 91269531746326) (lf 3288702993) (lf 3288702993)) (lf 8120901657) (lf 3162451) (lf 7379481348182792060968))) (node (node (node (lf 82209907429036952849055752) (lf 8855392031758801862734) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 16375955572) (lf 12416639129) (lf 12416639129)) (lf 1908903) (lf 6420223621556246741008)) (node (node (lf 1270064576834289691) (lf 6051207670890045292552) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1515681) (lf 2039929) (lf 8855256894083166552088)) (node (node (lf 8560118009301034123428) (lf 765703205647859726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 120410953392339) (lf 3326229) (lf 8855364982673246896156)) (node (node (lf 168229171789875) (lf 11006148634) (lf 168229171789875) (lf 168229171789875)) (lf 122060556427474) (lf 3408225) (lf 7822347321140702724136)))) (node (node (node (node (lf 40134926016521) (lf 7896161321232462676012) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702859460787) (lf 130853293555748) (lf 134702859460787) (lf 134702859460787)) (lf 16980353181) (lf 3252619)) (node (node (lf 1243039680132481045) (lf 10805739540) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107741) (lf 127556503011396) (lf 8389107741) (lf 8389107741)) (lf 132507057627309) (lf 7896161305839299887120)) (node (node (lf 270367) (lf 11409621000) (lf 270367) (lf 270367)) (lf 128107132035209) (lf 14020102025498824769596) (lf 6420178592157042720796)) (node (node (lf 130304812884139) (lf 9932324884) (lf 130304812884139) (lf 130304812884139)) (lf 119311307530389) (lf 3326245) (lf 8855193846986918133790))) (node (node (node (lf 1207006484530167821) (lf 9371909855430677545006) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 9002857885867424645268) (lf 97867675353126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 17114587295) (lf 3441023)) (node (node (lf 3691241495) (lf 1949857) (lf 3691241495) (lf 3691241495)) (node (lf 8523341871) (lf 15973810280) (lf 8523341871) (lf 8523341871)) (lf 13577380161131920359472) (lf 9297861658262689251352)) (node (node (lf 12081004709) (lf 82472767504396) (lf 12081004709) (lf 12081004709)) (lf 1062970472097415308) (lf 140204578824415) (lf 9297915703657241051164)) (node (node (lf 105015105904807) (lf 8560090972305744085012) (lf 105015105904807) (lf 105015105904807)) (lf 135804116164759) (lf 3375425) (lf 9298059819944828796958))) (node (node (node (lf 43432789811215) (lf 9372026953419035902006) (lf 43432789811215) (lf 43432789811215)) (node (lf 135801968418967) (lf 137454926741542) (lf 135801968418967) (lf 135801968418967)) (lf 1826977) (lf 6420169578360718196752)) (node (node (lf 84122774184073) (lf 1062927586511929352) (lf 84122774184073) (lf 84122774184073)) (node (lf 1056817) (lf 16779165932) (lf 1056817) (lf 1056817)) (lf 138554908508340) (lf 9297915701458217795608)) (node (node (lf 89464347826477860678565896) (lf 6124985643284297842702) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14027432137) (lf 3514795) (lf 9297978754052024352796)) (node (node (lf 11879702701) (lf 107762206408726) (lf 11879702701) (lf 11879702701)) (lf 14564368585) (lf 3342675) (lf 9371729708147047514152))) (node (node (node (lf 114908697043081) (lf 9372081009808703979598) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 1098993769208774738) (lf 16711622837) (lf 16711622837)) (lf 135255904026790) (lf 8855193839290336739344)) (node (node (lf 85837127663781805736230924) (lf 8559964864919107715080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1613893) (lf 136905641238745) (lf 7896107267041817853976)) (node (node (lf 8560118009301034107016) (lf 130853293375502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117661972979858) (lf 3522841) (lf 8855392004271011168284)) (node (node (lf 102816485367955) (lf 1392666) (lf 102816485367955) (lf 102816485367955)) (lf 8389369947) (lf 3514795) (lf 9371873823335123632168)))) (node (node (node (node (lf 110512261243017) (lf 7822239238048180518958) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716973625493) (lf 115459727441956) (lf 101716973625493) (lf 101716973625493)) (lf 6376054815) (lf 3187075)) (node (node (lf 99516339658901) (lf 1318938) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091067) (lf 16778821700) (lf 16980091067) (lf 16980091067)) (lf 131957301805228) (lf 9298122862643030704144)) (node (node (lf 1319071) (lf 97865662087176) (lf 1319071) (lf 1319071)) (lf 181425459019852) (lf 9445872513900345131196) (lf 7600770212876601507868)) (node (node (lf 130304007577741) (lf 765703206050512916) (lf 130304007577741) (lf 130304007577741)) (lf 134704470319301) (lf 3522857) (lf 7822203200455068467230))) (node (node (node (lf 112710479093899) (lf 7896107283534492270646) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633258023) (lf 9076599816266155704358) (lf 65424633258023) (lf 65424633258023)) (lf 778273) (lf 5756068777307456864272)) (node (node (lf 118208171548823) (lf 17248993398) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325087) (lf 1949932) (lf 12819325087) (lf 12819325087)) (lf 132507057856689) (lf 7379409281792660979736)) (node (node (lf 11745435815) (lf 91268860657676) (lf 11745435815) (lf 11745435815)) (lf 122059751022734) (lf 9445881521099197104318) (lf 7822203199355556839452)) (node (node (lf 131404458746027) (lf 15838904340) (lf 131404458746027) (lf 131404458746027)) (lf 1108007568553951382) (lf 3547567) (lf 8855392005370522796062))) (node (node (node (lf 87420906365067) (lf 7896161336625625464904) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653869361651826838) (lf 13154730052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810593) (lf 7895909104260166680592)) (node (node (lf 7969822190145161576596) (lf 6051198663690790535176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1564849) (lf 1684412239320891446) (lf 7822203197156533583896)) (node (node (lf 128104447402149) (lf 1071938084704256014) (lf 128104447402149) (lf 128104447402149)) (lf 14027399313) (lf 3326221) (lf 7896107269240841109532)) (node (node (lf 11879686289) (lf 15838920726) (lf 11879686289) (lf 11879686289)) (lf 14564270233) (lf 3473749) (lf 8855256902879259574312))) (node (node (node (lf 7674638256168252850312) (lf 8855419056655101018196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 134156257673332) (lf 1531963) (lf 1531963)) (lf 1621357445551554600) (lf 8855220860888101011472)) (node (node (lf 990895282853224596) (lf 6125057697579801018376) (lf 990895282853224596) (lf 990895282853224596)) (lf 117111747322053) (lf 9445854497302006923448) (lf 8855364980474223640600)) (node (node (lf 837765199746654346) (lf 107761669537806) (lf 837765199746654346) (lf 837765199746654346)) (lf 48933972369429) (lf 3391773) (lf 9150548916650155622428)) (node (node (lf 102266662445202) (lf 1933338) (lf 102266662445202) (lf 102266662445202)) (lf 8389369933) (lf 3309929) (lf 9371900844932887904296))))))
set_option maxRecDepth 524288 in
private def p18149 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfb61f583ed08d1138629384e0963b090458e4b39862a0c122afc55f0b89187e30f861a966b00344b54b318012240a58fc0d7004d2c7610381ec961301c40124b0189e2132257fc28303fd2bee10481ec95f3089409b4af7899217cc2d14af3875e27322ddc1cd0b75230e2ea85949183081445f451b8a36143245fc58f03d922e60448253040120861c183688c43035c053461f8baa0da21b6c3e706d91876259858d8c0e11322a4c1190b190b362a482cc8c1f2bec41045cd82321732306c3cb167917de0448b348a2b151428a45eb8a8e2c7a2e3c119163916fe13988be8a5b150c29645298a8614a2037c11d00dd01ae08e806a81ab046c06a40d182360342069c11b01a5145e2a285168a27151428944b38a8e12ca2d0c5bf0b4116162df85848b6b17dc2e3458b8bee162a2d6c5b50b5915be2da856e8abf16d42af457d8bd615f22b6c5eb0ad915762f5855c8bcf18742f345dd8c3a17722d8c61d0b611806300860e8ad718042b545fb8c4217ea2f9c61f0c1911362f9844c8be317c422645ef8bde1132036c11d00d9042608b8108896f0d2425b454b8a922ce2267c54b099d15362a68af69153049459d48a5824a2cc244ec547161122560908b008bf3047c57f454f84e62bca040c125010101ee092807a80ff049403f40ff824203fa03ec12500f903f609080fc81f7048407d41018242040208ac11f0229044608f81108987153c26144c18a9e1302071c12301c5037e09180de8a4b152c29245018a9a14022a0c5490a8113fe2a684fe89fb153427e44fb8a9a13ea27cc54d09f1043e08f810e8227047c089453f8a9214fa29ec5490a79148e2a585228a43152c290451f8a96147a22ac02d08a90276205809c8b7b0a9c57c459d8c3a167216cc2d9089a17e42de489187520c1a3bfc2d90b7e16f230cc02b00e201322e4c02f0b91119627880f30efd11560cc818485e313c426f42e38c0218620bec2e302f90bae02c805d0cd905f60be800d114905f60be82e388e622e20bec2f102fa229422a8089113905f645c82e308ca22a40be82eb03820a440c342f185e22292232c89511211156001817d82fa22a219fc15d026505f62328455005e0cfc2a4854b1182142c0be817b0a9e1524257854b093a230a59ec1190126099c06a44b78a8e074c23d84b69677077c03e4b398856150259bc42f07712cd61278201057e030a599c357080e11a225ac54709692cc61af807c899f133c2078520820704840814b2f811a0dea28ac2970a2910de2c38570859b10dc166846d0a812cb62278453066917b622685ed021103de08c8293006a03da595c207041626d2594c08707460de22b1c44d0ac603422e4c1b9030d159e2b385bf0b912c9e30485658bee1592592c20309a52c8e1d483048b1b100c58e85170c5a160e2fb85828ab315642c64b21805e000a319c291030915fe08d857e8aeb18742ba45bb8b760b622f0c5750c3a15822abc5570bc116ce2ac85b28b5f18cc2d74b1f839a12da58ec29701ed2c6e04383768bdb161c2f645638aea18742f845558aaa158a58cc6030b0f18cc2c34b05960a17722bfc0d50afe03da58bc5a50c2b188430a4b1581ae020c0634b13862a0c0a588c2fd160f2c1c0954b0f8ab2159a313c08d00050be617c8b07025115fe2bf86270ae5181e2aa8606961b00b4001459f8ab2167a585c16b026501060208002961307541a684b68c4b189c3124b078b2a170e2f585c2960b187431445778ab215da581c12f02dd10ce2a4843308d12c06205810095ff0afc089452b889a14ac31885ec813b0a8c090809d01fd2bf61bb83ee95f7016402b86bc90431b0402a86dc8b7316e416c47b181761ba23cec7b100b2015c3ce47b18f62015441045b78b6e0b623f1c12f02ed17e62ac85f88f9b1f8c15b87cc95f3048420a80470201176e31385da8beb155c2fa844c8b6f16dc318c6330c612bde1ee84fe8c2f03bc2e9857b8c2e15ea57ac1dd054204bc0d44af3825e0a8411748bf8542077417a40dd8246037245ac21f02b604d2070c12301c1043608f82bf0219173614b85cc8a5f150c20e852e915f0a340c345e58a8614ba2e6c54508060b6407b85b90c4e15fa2e5c6330bc9166630186330b99154611581368673156c2cc42f185e2152c2a4850b051a22a2178c2f108e20b8c178854f0a9615241758339095e142c14781c111290ce62a585490a120f8c19c88af0a9e152c2a4850b04fe22fc44c85a70aa2172c18f8321093622d22cbc6170b950bc62a5854905e214222a9c5530b2d2bc62e9836a95df0e0c576c36b05fa15a62e085ce88bb187c2b442f185e21172575c0f301d92ba60f788ab06d517562f585d488bb117422a83ee95cf020c0014ae586da07c4455c5d50bd616aa178c54b0a92142c455828d05e12b8e045837695c303cc04c4895801a2252450c0870005226611f81f0911f081c179858f825a15e62d1855b8c3e163a179c20703dd0bc6455827f07c6153c2a588a115c60c841788899118612740c48199111e03cc07680370af2187c2ad42f18a9e152c232845d05e60bc4175808715c2230c24e8193033208bc0808331074202aa571c54f0a96126c4614ae18a9a152c1d184d08b5318042d445c18c3e170256fc02b00e2019256ec08900052b6e079803695b300ac001489d801e22722cdc6210b35) (ReplayFast.packedGroup 6 0x66430c40dd81ba037c1ef8024809b0124026841501fd0cbe19782f4986f18442644c35845e0a8c0534121824204940244c3381e203b216cc11705b130c61198237051a09ac59e48ab811a021c119436991560da2617c2c302f930b658b82f09857262c1c1898298530aec11a4c27853a03fa612c1530901308e0a38b10984310b40874c1f89e226320cac02d03292dd6095847d96ea164a0d3c1a7033e08d217dc55b0b8217cc09582fb08fa132260ec5ad17cd306e1298c08983302340fe4c17851a1152469c00911a530561038b4c982700244684c1187660dda130c28d04c12f260c48bc8976b021c5864195832a2ed25c5cb8b09912eb6007896085b3150c16c41c384da070a1f9c3f3030115ce1e585728b1b151c2c6461d823a1872295c1170a5509d60ae827496e70af45b94549852e1522259c1d509652eae0db8bac82e706c45d5417182e60bb40b8431186222f8a5bec08916f9133e01784ce8b8f100c2e34c078112301a29fc2c10a7d011e153804697ef0f645fb4bf3805e2fca607c08d06ed2e5613e8b9497970b045e54b9788262e5a606c193026d103e18582fa85530aa4207852298170a045f441c3858607640e181c504be096c11a802f01120a040ff84690309302604481fc89670d340358b2709650fce0c1802f17250fc61f9844f07e12e4e00080d7162a2e4c0614c0784ae07f2602c1a50265176e09d80d3048a16bc2b8453f8a0e10ac29f4573812603541c885db0ae5300e1a684b287ef0fdc289458d869a163444e4c0188e2130a5ffc193030112ce0ea84b28c3b07541a6861c8b0316040374b87884a2e1a28ac4030a292ff6201851697f70b2c25681c508ea150228dc4070a352fe614081ff0002061238ec119023a045c329801b0e39040e2358540808f011c0814bf784ee13342804bf583be02025f9c1c1030d2fc6150822c86ab22a41aa8361095d2fbe28c850c97db101c19a45918bf616421a9c4a706a6130a249c49f09261282073c0e703dd2fae10d84d697d306f40d9823497cf08145f2c12d03de062413f818497670aec09b8bb302692f8e1c9830497c30e141b5456b8ad6164a5efc5190a1a142c16584ad0a952f7613f8ae897b708145744bd9843604d21b3c3830ad20d9a2c7c58f03dd0a0e141850a89030c2c27882fb0bfe12025ebc1a5026d2f56010802706be22a22f0c02700420f441af82f4877f178403643bb877e11441dd4b4580aa0ad408441a3801a2d12060c08d01820804086c10d057e044c1da81a28183023416280c10226068e216837a8343068c0ce82348337066c0d082348ad315a417d45ff8b8617fa5b8c56f0b8909d65b8827502692dc601088a516e12f4e28f8525089e10242a0850e97a310242914bcf830a061c0c7818b036e08d25c7c191171d2f360c9849e971f060c0c28b8f16e52f2e21585070a792f161ee83d9060916fe21385be977f064c2504b6188622d825b9c19116e62efc5e28136979306b40c14bc7830a060c099813717860a645e34bc585322f125e3c2bd178b076411a4103882a040a5e1c13704e604ca5e0c16702692efe0c88b7304e604da5dec35d09850cde0ae8133054204d20afc18f05ce0b6c0c08185005e04dc09981c5054a057c5d24333866e116c1994bbb82c205125dcc1870536060a2fec1bb03050b8e17185fc8b7f0f442df4bb78662127a0cbc197176b0a140c24bb384da2ec208ac1871762060a060c2c5018210c408a4bb183ba0a6c11a4baf86d615bc2eb4bad828a0aec0c34bab8316060a5d4c12502462ea25bec11f02462df25d4c15d0041133e0dc806089270a9424984cf060d2e9e24e849f054a104c2904ba5894212745d1c35909852e86218810e973f0afc2168110973b086c0fd404b805601c430c804b054e03fa5cdc3d309fd2e6604583b706ed2e5e15484990a45038e1f0827d01c52e561f080de972710c42fc4b91865a0c0a5c7c02d03060af40c24b53880e10341bc4b338972127a0bec17d16a50fb60be83ec8b7f05f4599446982fa16fa17ac17d08d108d60be82f4846708d417282328983130c26081db171b06340c146118b8618425c5c5d50c212e26461836a960f2c1c17d452b884a0ae42954b87857214b216cc42505720b6238dc72301621aca355c71b01661aaa5c2c231026d2e0e03880228b0315542c04b818baa0daa5bfc7950fe2015c33a4b7d84a6030a5bdc02f03052de61f3836a96ef0e0c17d4b758b5207b25b9c19102652dc60ae802696df082c0954b49828e2d221b3c38306cd2db60cc802d03052dae31285ee8c73181c31c4b6984e213fa2f8c11d089a17c42aa857500da0b4406a407b80fa01ec0f1802696cf03f408082a301510f5622c845107b60f5457e4b6588220a740804b63810a08640ff4b618592044a479c009001e23ca5afc4ef09bd16e631285b896bb01640364b5b891e13525acc3ad06fa0dda5abc24103e12d561c482fc96a70a840eb82f48a4f143c28584090a4d2d462398a44969f13c4240413d847e04f25a6c23f03d9131e27884c69697084c57f4b49840604d2258c0d7015111fe258847e8b6f16dc2964b4784e605d25a2c00512152d0e0b4821f02692d061ad88a8967f0eb41b44b3d811a080259dc50d0a160b1c2a54527854a1492130c08d03fd097613082dd04b90e76043839d06f1)) (q (ReplayFast.packedGroup 6 0x3232090c0e7024e04f422f84711916002400681211166249c4c385c50b5a2e12090c0010242064c254818288bf039c22f8abe85f7039c093847908da322c17d889788d629b217dc0e7027a0ba417d85d5112d2ae628c8ba49163064c22ec51909390f7e1108bc085f7136c2d58127012207a464788b1047e22645a68afb04fe080c22e8009026a2f7c0b5892681cf0f7c50a8acd08f22ae409e820501ce04b40c4838501220ba423a83e717c22ba453585cf04fe0bec2398bc8959b2ae42378a68957304f410280e7188228bc55c814b1945039e1c285950b2615b42ea85a90132039c5f04ab9827a22fe1028b4d0b5a17121efc3df117e283c4e2c473144922fe09e82050aa6175c44bc3e717c118562d58be687bf04f41c2800107ce2f8400680090b9e175c2ad85c10b5a0bf45f383210646288c4b5890307be24ea126c24d177504f609f88bd027a04fc44b861491772734041899a912f225c0418c9e827b04fc45e813f117e26f445a846b08e6169409e88ba937b279404189c4917f04fc23888b4917b274404189ac9177273c04189a2916b278404189c08c2b277c04189be8b4b277404189bc89bf0cdc5d4815d067e062c5d5413f827e137a277c47313e51386285861509c1137e5008473189d04fe26f8473027e29b217dc9ad14d20bec53744df989a04fe09f800f09be11cc1748a37051a2fcc005897089bf05cc09f82e90002002c5458989037222ba0b9c00f149504fe007813f145e11cc0b9436989ae134410184ef03da06c658b84de82e729b409fc00f0b4a04fc2398c9c827f003c057836303d2023c2d288bf05d200040d8837d07063274005817308de289445a822b0aa204d426a813f09fe061c231828b176105ce51388bb185605cc55c85c8836302bc1b181e9011e000464e88bd06d2002c13f81870b9206c40db8893176e25aa45ec8bd145222d40b98bcf15730a2c5db48bf88ea32722d2c00f05d2169423888bf157211cc5278ae514912ae61c18473149922fe2d28471001e11cc5278369001609fc63e45a580022ae423c8c95159a11dc652837d15920ebc120800b131206e42e4818304fe06245ab88bf0b4a080c30a8b5e994f06c45c64ca5992a2ae423c847715920da4005827f0b922622566cc95159a0e0c5634c95801e2b7e23a8a4a9573003c6528c9515722b360078adf159932561748ca5192a2b94524846f156d2ae61c18a4d08de2ae264acc95149d2b7e10385530bae2b7a566ca4d159a0da4005827f0b92262a652c46d08ea291a651ca7108da29a2650c5190941327e4e6889b178d32766478a2e9917322c53848b1916229a222eca6f144e11745604bab975608d264cc9970106272a640c00d131d0ba65398c81193228ac1748ac4993332644e3808313ce003c64dcc8714a132666408a91040a154c2e244f389e6134264bc00f13a932562378aba827b052c09e4c9388d62882648c00b13c532361018c8c85d300045e3819305d1227e44f89ff178e27ba44bc89713362f1c4df4c8f9492228c5e38a0e916322c455a8bc71441322e45e8c8b158532365eb894499172f1c5144c8981122792640cc81190f11cc5654c8588e62702641c08501122652640ca51011231fe00789e698fb2fcc4b84a578a32126a4f5c9eb001e295a2e2c3850bae17145f0831d05f931ee1288b9c80ff078c03f4bc98a322fbc2858ba505be152a319c4d3178218ca2cdc37d15c10ce61c48b00835b318457d413d8002166c44c827f030a061c0c481ad02520ce409e459b8b4a168c2cd855b179204f2572c3af048214645ef827f16ae2b942d283e30c2a13842844bdf80022f7c0c34c758a3231d45f74c798a32135a5dbcaf9116a08d25c2c001169a2264101827f026e2f040c3818f17d118ce1ec84fe88cf08242af445f80022f1c09084670981048617b8001178e064c09042e985c20ba4319412188be119c0908bb68bfb064c2fe445d978e064c17482ef1709025e22e8096978f00040c98bc68ad30e0c2b48ade98ef1504284456b8ad604aa5e4cbc902512f9600789ea8aa700042a985ad17c911f623e8c4098a70e0c6294af9831e2be21b4c3af06d22d5a2acc5e50212156431e4191832204da154c4d50552134a63ac50918e70b042a04c71971e06440904b9b84ee2e6a5afcb5f09a931be006895a98db31b4041808b137531b64ed8087132931ae04489ca98d300344b14c67939e00344b04c65801a25f2631c209144d31862d185f31601317e006898a98bb0a641184c5b853a03ea197c329065d316610583890abf0c8c2af4c5787122b824d7c389135d315619182fc9887310c0f842fb84160bea01bc03705f9187e1d7861e98a70ebc120861f8c3e0bc230dc5d50c35185e30b836a98a3002c4ad4c4f801e27ca626c00f145d312e1c3836a96f30a2c0c34adf87062de22afcadf15c100de2af8036886b10d40884c4995c207bc22ec45d0b45311e07d829d054e0612452c021114a009a4d9c385136515de2bb862e988b05542cf860a93670e0c4d94c4381de15f42d54c41840a04aa60ec55318392e261be8b88809301c40244c3f819a025a61ec1b9030530ee185815305f12dbe0078970816f02dc572456b8ad6025a461c8c316dd30e62a98b6e96e30a340c24adf96e20bf206ec0dd0041018e000807115be018c164811087bf) (ReplayFast.packedGroup 6 0x30022ccc263027609122b1c11b07fa024c2b14559896e005c23d8c44884b109402e8558835f17942d081ae83e307c402e82b511e10cee1a281f10b320cea2b0c2890a1e0b1c100444d8562108c08443cd802a09941e680d287330e6418343bf801224b216bc89d164e2482169c5f105a60b5c06ac3bf01a90a6e2b085550aea113416980d283570a6c11a828b03552ff61d18b1a97d30a5c5fe4be188420d0c2fa4b6b8232100c5b58514891b07942468bbc902712242a6480d81062b62175c81305d6203258cc0b104ca034a3eec117068e015c3c6c4230bd9038613e83e101c11b3e1ad84cc8d771aec3c686d301761b3a3c6c0b101661f7235dc7950d7602d43c645bb8a8e16ea29ec2c10a7924861a689208a030acc2f241718a0205c40ba81dd0aa123de14c82bd046923c658c810891df23dc477814b11e10dbe1b784d6933b26640a8899c97bf052c4854bcf829623825e3c43107712a4e4eb89dd061623d2532c9b9137626544da80b7132d298621880c3077526ae1968306821f043c089497b801a25ea30ec61d14c20e1c4d549b3936629924e4c57d01d926de4db820504162a4a4dbc9c9040e26da5dbc01700dd24860ea806c91d70b9c1768230854f021c1d0811e8077035c5e7803b004103ee00080d7014a00f415380fa882f020c06b80c481ff105c15580fe91c723ac490820b11c523ae103820511d52ece1cf811e976302141004b7d85ca09cc0b64b73801a25d208fc11f06ed22de14c82348b7f0544240411f823e16fa05ec11f017922ce08f8bde915b047c5f048a7823e2ec2451c11f176d0cbe08f832e9137047c5e34893823e22ca0d3c11f034d070e08f81c2911b047c605419b823e066a0d0c11f0341178608f85e0907f047c5f446cd823e2eca08ac11f022919be08f8b7282fb047c0be43ed823e0fb2219c11f086511a608f846885eb047c17a4235823e08d227ec1e1177913ae12b8200899b01145fa4491826604d41818305092e124423683d9099a09dc27e44cf833a11f60f2813282471c6c3a8411f8246229c08f8c8e8247048c44d4125832604ca08fc125023e133c45181231919115e1038b7485df0a3410042e1851a2cf2091c12301122df445388a31642003444941438f9e19bc00a86cc82831f543fa805d0f31048e45682ef05c2050c0458123023e030c092814085df0b84177800511190bbe092811f1126133c45342e18286022c0f482ef023e0b8409184570189118e102847c88af030c1db825a82830504010414383d213ac00082ef024a047c170812308ae032441f825b0282050c01080611929115e2318457077220fe23888b689d7118c22b811f0246030c06284eb07711ece3d9883f01661e923d9c0b501621eca64ac88d000a224a647c00b11253236007889a99170064325461181b20e94053440f881e18445804c8984f6320e0ee817498fb2f1427f4c71828207f25e8c3a909a92ec609a8bb1026d147e28f8bd117ce148a635c307063102060f18080825f04bc26b410f858a031c0874c53854a14825d4cba90223031c088453d8a0614f231cc34f06620ccc209849c887f2acc16ac3e7140d0b3e22582d5059e10fc25a86390a59313e28c84d281f705b407d4c4d86b20cc25afc1df0351010e0218b5e986700040ff4b5786c22d5a617c18b1857058c0994c2981ae02925f3c39b06f12f861358c28812f0e1c104809715f52ebe1c38baf15c12f7e1358b71185e22ba202c51917de142c215840507dd092e125820f03f92f3e06b8bd482db02940548411020101e603c816d062e00a205ec1bf01792a8e4fd83e715452eae10d8130975302240884b8f800222ba5c2c45907792c5e0c78184886b056458b406580c210d4032463d882e04022d9c5b30c792d7e20a810084a7094c0a2409f813e03fa2d0c5a10c792d5e0f3807c962f062c0994ae587ba13e24d7c4d709a20f7413b84fe8b7f16fc182435d86ba126a44fc26b04e2134a2dfc3070b7e0de230ec383135d169e11581348ae70ff42b941c38286070a2c6c11d0b1915262a3861c8a57150c295427585da09d2270c5450a9107c61a285ea817b06d411a40b985360a3a05bc89f017a02e405b827f03e2138400585a689c329c453983af0482314c1b68a6b14de174428c84e08b4f1724284c473131107c6534800b0b92261205cc00b017102f600580bc82e7146428440bd88ea02e66268b6f016e09fc5f98172816f0f9c05b80ef0af6169c2e981f1017a0db205bc0b9016d2b360e08b6d127d22fe0c98550913f11bc44f48b3805a2e3a44fc00f08d6292a2e0c16b026908f60178184827f041c11e8c42806f00dc09f82e9006e170444f89f68bfb11c450045c1806e04fc64c8a0108e2281445f84ee85d331ac4fc40e788e62a2a01bc13f01ce04f400082e90b822dc40c4828d0112039c09f812113be0e1422a893701e60c8c01b45c58a3217122e0c0e7027e00040908a8907ce0e142e08be08b8b066425045c18ba6173c2bd85c105fa0c84191894708aa066413f8c33009d117e6448a8e827b296404489d08243320c4ea80831369039e09e8121070a0f9c5f085cf0b820bf419180e705f711cc53640e781ce0484237800118e2117c2fe894e8243039c0938c9d027a0e1417d812114d60f9c2e28be114da16b42e784710b82322c17e8b4d0646))) (q (q (ReplayFast.packedGroup 6 0xe321bbc40708520fba15bc3e1172a032c21682f4852b303c4d980c913d1018e6508c790a32134424e81cf080e309c2838299090600d41d6835904ee08b4021845107820f841ee8bc5052a12f42538473046a22b415f80c9026605d415b83770662018c633838d871a02ec05a86c10d7e1a9c16c86c8871b1aac1c6841f01661b2c37386e90de2150c1c7c34316d50e363d387a50f5a0b6620d83430a8a2daa15bc40707dd0a561ac847d0985010e6508c790a32134424e848306b209dc27f848b026500d66508519093a0d642688c7904ee010c0e78407006a323c1f682f5085610b4213850b0532309c24184ff09b611d4600848b09ce071c0ed81e7052a04cc116429583ee0a3406580df045226ec14a80930f061d043b687510e460adc38d8424852b1b8437686d3039304ec51840359942146424e835909a231e427b803505ce0a6426184a50a1500d663c851909a2127402181cf0a32134427a83d307ba0f8427b83c11942101c24e8c7904ee131450e850b184e00d411a8353115a23dc15f829510f621f440b882d10be1c143b9886d10961ef414b81c908060b6214acb3d165e0a4c3c087830ebe1acc39d87410eda1d44391829503920b661a1826505b10a4e08c80930dee1c3438586fd0a86144c5f0862c806b071c0f281db03ce08a459e838d10ce206438588030d3e1e041338019006a0a4c049857e871b151428986290c5618bc2ee855507160e34359873b0e661d0408d829504ce1dfc15b8782871b024c37b86db0c9a1b4c01a834b176d08a643d83ff10fa205c3fc882d0e0a1dcc2a2829504ce0adc2dc8514839f09dc0b98bef05820a6411a84bf097a027e27184ff08a231d2021c519093a134463c827704520e341e0804302e62fbc1608235097e138c27f4043871a110421e83c118f208a40488ca10a3212741ac84d104ee131420382f5085610b4213804310f61ef443e85130c46120c31884ff09b62c02021c3590782101c17a8427085a323c2238441098a0f241e5801b0a2618a4315862d0bba15542c1838f05ee0cc401985c70886027c02186db0d8a1bf43268057039e01aa221c75f09120c6200dc27710ce206438588131952027c00d80110f02141434f438d98f208ac10e82290122328428c849d06b2134413b84c5141a106422889b705ee2c8c19683091026122426d853308ea05cc46c842d084e22546548c010a9a071c0f380210e3a110c2db838d0bb2155c318862d0a261f0c58088888b6f212c43d887d0ff2205c1598295088b098c2db4443888a110c59e887b16d61dca506cca10a3212741ac84d1141a101c17a83d316bb2c6c1f74b3d87fa0fec3c04b2f87162a4e2ec85570c6218b428987c3170e2222510c4c305be13041474a1d8a3212745e584a51791283663c82290a321274268827702e62fbc1608235097a138c2a049b79942146424e835909a231e413b8451136e05cc29d8537097e08d24dbc451089e328428c849d06b2134463c82770856142c198848309fe300416f81db16da0a3a2e0c00f13b50f6e18a8b390b8205ac050802886270c4c18283db004513b612b83b718322cbc60784ed08da2fda10bc2e111660982108c211042e08d24d9c42d1751269610e83a3015119be22a866f16d926461458234815708ac0554903824a12345e640818d9e02041af8302892305ac18a849092030a3461988ae89fb14641818ca109fa126a435c0d700451f9e0008bb28de705240a989a48d971bcc05d86ca8ef32a4c3f3452f82a626da122c4dd0566099405a852f0b660912297c4dd0a5d1da61a585ee8ecf02cc05a87a888031d3c3b984dd0ef50ffe08e81190cb90fe61fc83ff07f60ff43b443ff87f21d9c201886a87f30fe41ff84010ef114de299853709fe0bb426148e7856a109246cc1e502dd0c2e46c89030616288246fc1cb00262d7246cc901143a054450647d791ce2f3c46f45b78a8616da20ec41b083a1fda13ec3e104fa13fa3e6c7cd05660abc3eb46f58dea322c34546f5802e004c37a469d93661a1402c869d132223640a8879293671ffc09d88508d3b0ad4212899111b2054435d46858d3a19ac3258685056e02c421249198292052c48c461d8c3a26cc53b40d181260342297c2b30a5d06be09d81ae96030ae42f24aff84162c040a58c390c252b9657084cb0adf15bc30945818a32142c27184d089f32b945f184f88a7f0f645fb8b6903f913b659e84ed08e214fa26ac22b0aa2169c64484d4842b085457f4505839e1602194c1a5065232821b7c50506dd32a6236831a994b035c0614ca3843a07f207fc21903fe1b340fe405180a203fc2504c9f82ca04ca64ec20d02f932662308459192b0c1419840d184ca02d406845178a2e2c141c548ad853222b2647c429069e0bd2646c1d905da0b7c08a4c45841231845a64c11872e30422a6c27109ce153214fc4d7010a07fc14f80aa8a9b12142a6422f84d6096c16d822e986f07cc59d41f98112093c14381f8986b2be409a813703ba08d2605c193024a06140c181371786076447b4b6784f205d2593cbc3017a060a2f0c2ff0be10de606b802700420d7c18c40a781ae0de41bb80a9014e0ed4151840b045e09cc2f04921986a02a217ecc3705f923c617382ed045d17c65b380a6853f0a7c31e45a184da08d22c0c0f7006a1602245c1e50916) (ReplayFast.packedGroup 6 0x4c65486cf0d1a1a24348868f039a048a0d7c267035e08a406985710c6217943d785db0f4508a61e383cb0f7906be13381af04522c0431b857501a60f1c1e5886c8453099c439882b10920f1c2ed41af84ce06bc114805d021216242ba85b101a616641e383cb109508a63a3883d106620ec2a283cb068a158a0d7cb0111ce18dc2ba80d3078e0f2c416412f825e1a9c35486af11ce1ae2097c2b7025e1b7c38388e70d8504be08c83fd025e08a40d783c30e1a239c37042b782321c0438186dd0dd20a5c0e5844484530d1438988e70dc506be175852b0e2904be15b86c4808731e428c84d100360a8413b849b09ea054411a853502e6142c213841908a623dc2de8407191e0afc456828b055a11d426d84c5016a046402184cd008a01f40088af50662014c35d82f7016204bc0d78229056f1b2436386c1039b0d141f141af8e1a1c2437686e1039a06ba114c0bb07861ba437886ef02a70d14175412f8dd61c1405d86c28163099c2b987670f7a02c44254043803631e4150851909a209dc11a850b0b7a0afc45680b502e6101c64788f70516131411480f7008604bc60286bb06620c1417b831b0022054a021c1a902de0cb435d804300521ecc185801917be2492114cc790a32134413b850b11ee006c1508235057e019c2de88ad0516075c11581a902de0cb435d8043005225a448c896e83af019c064835900aa25620a8c01b03ae11c40ef81dd031a06740cf82df0a32134427a847509b6126c63c84c507020bdc195832505ea14cc2858173191e018c21685bd0172019c0f9821d03ee032c15b81510636004402a89950d7602d40a9895712aa052c4ae415381ee08a4133857280ab019c220896101ee08a402a809302a611f2220c067016a1104214c96301e624c20a8c067005210a40a8805512c20f4e05a83d30dfa1ec436043d387a6024c436405581ee08a4049871f0cb6015439e415180ce0544221896101ee08a4049847d8e2e015c32b444380ce02d45b7844181ee024c114415180ce054c4b081510d75054e07b822900ba0164049865282a3019c05a8151124a033c07b896501e624ca0a8c06702a2242c34e814b012603dc464415180ce033c0a9815101ee259a214c9950d7610963eb86f313390e0628c84d10702138c28543e387860baa1c0c51909a2126c272838087c30f245b543dd8c6e179c1d8439187f6144a175c54507f60baa1c0c01b031a067c16f851909a202e4607837709c605ca1bfc45908c20cc21aec50d0a1610ac1f7845908b6101c27f849b0a620784261404380860d5c1ae4377880e0fbc229833086b30a840d281a7051208b2175c5ef0c4a144a14ac11d078a1da2068c3c301a10a4e227840718e90a3e05d81f083cf098c09d82af0485076e165817c813f098c09d855880d305cc203842d07dd018e203842705e9010e1ee8318806b05cc5f7853b116d006e28c849d09a2120c650806302e6101c63c85190a1600d424e835909a209dc262829309fe323c17a84db1802122c27384e5083210b40e381db03ce019c00d821d03ee309c15b80cb013e010c4b080f70452046c1bf838101260ffc2a285130c4618a431686310aea17d4034865316021992034c069068e034c133872e8453048c11487b900aa209a114c05700b21e7a091c6930d0a19f207bc60f0c92190402e86428087010c1bf8381016a024c091870d0e161bf4326854301ed048e3658543024602ec2958645068e1ba2091c6410d921b0407bc34716d502d609186ab017602d4353409f80ce31444ca404384521d9c36180bb0dd5006e650806302e6101c1498c8f0a3212741ac82f5085a134463c827709fe30040ed81e7038e0b7c20c84e509ce11c426d83e30a160a6413f8035040613140218a21051e08b40008b6d0122027c06588950662033407082f716460044184837700360a5421283ff07fa0e442ec85e30c6216141f080f71022206c3cd881505d6203a212c3fb07222c1428943ff8ee21e2439387450eae0bae159842480370bd420c8441088e0f0c00d85130c4618ac31686310aaa160c1ff82eb0f0614043a843ff8cda2c0435042eb81ee0bac036437795d22a2a14ac295167a0ff41fd872701761d5a14ac3910bb2178c2ab86310b0a18b4289829506ee0f8407b87890a021d5a1f0c6a50a021a1a1bbc81101761e6a14ac8190d3e03dc3c042939942018c0b9803508a2101c1b183ee839f2cf414941c986c62992031cca10a3212741ac84d118f2018c203842b05ea13dc27a8a1c80c7328428c849d06b209dc5f78299058208d425f84bd00c6138c63a406388a214da01ac519093a134424180350a1a142c2718a1c806b1464268849d090600d41d680631636072413e84711559072601a83ad00c62c6c63c851909a212742418ca106b209dc04f82df058230040b984ff080e11441f7409f98f2087414c851909a212742418ca104ee08d425e81db0392027c0b941c986b2101c1478a2116da00042f8406398f20a6428c84d1093a120c01a83ad19420d6413b81cf080e141c6138063181e07cc0fb828d051208d425e81e503b6079c15b89b301920ddc14a89e9075a1aec1c680bb016a13fc35e847503910a561d689b3181e146426882950d560e3417a841913760f4c36586eb0c8a1ba43788543068e0f0c5b543d381261d9a1c6c3c107ba)) (q (ReplayFast.packedGroup 6 0x7c43cc41af8f261f440f887fa82a7045c1c882eb0c460f242c3878f0f9e2d1433840b38082146426884850a3231e42688277008213cc237846b022211e424d801b098a01a4059834106b6054c0ed8117035e1fc43ca87e90ff2200c211832e835f06bc20d841f0f2106be0d783e30fea201c3ea8141067506be3ed87930fa21fbc14787fa822f045c08e866682a702cc1a0804108d601a428c8c7909a209dc279846f022211e424d801b098a142c16c85bd0f9a0b3c20e81af070215140a984dd0e561f641f087da82a7054c3ff42cf8fe220143f487f9100620041678421065f0f2417540b3808211ac03480b3065e146424d84f3052631e4268827708de044427b84790036131417a84190856142c2de82d90f9a06bc1988033034e0d641448091078e1fc43ca87d310022a2c0d481f0878f0e04270873909ba1caa1c0c80b09ba1f82059c51918f2134413b804109e611bc23581110936006c59c8b230d9e02ca197c04108d601a428c849b09e60a4c63c84d104ee11bc088801b02e62fbc63a82c108a600d40d381df06622ce459180b381c61aec05940698082146424d82cd0a1605cc0348ae3173d044661b8b3b0576096a059c5190936006c2688c7904ee0324088850b0b7a0b64059806712c10b6615e817c81671314059415180660cc2088c0c90052010428c84d109ee126c00d8c7904ee13140ed806702220dd458d85bd08560cbc4b080f716fe0f1c203800506d1044663c851909a209dc00d849b0542044411a82c10a76143428d83ee8223146402084f30036126c16f819f0206113c2298c94816703dc5bf83c705b1010628c849b18f2134413b804109fe2e6c4d78151022202ca1b4c8ed118a03cc46e430b83ba1f8a06ac76f01aa21d215bc11b08360bac3c2883907fa024c02c82d281ab18342bb8514816731e428c84d104ee006c182846108b20da419882c1034d01761fe809300ba1a3c432886910b6208c3da8545056a02cc3ee405d8a8e035433d86890cd20d1415a805d0d1a046c20d80b30bd903560e9826700261e741a680d483e719643b0875b0ebe1d8c221875c82230c2c63c851909a209dc00d815103b6010427f83c108a226bc5cd827d09360a842628c0f043a2fac02382b70582141c0f981f7051a0d64234854102222d7c239802905b2109422083810d5a19643b0875b0ebe1d8c3ae811b08870d3420d83e2888303242208019088602d447744438032024c222847b088621e44838af31209111646380f311f9110e23d814b10fe1efc07288fa8883019c1ae80f7002e232c46a814b11910ade28c8c7909a201045cd827709fe114422c82b70a190e061ff854517d20e041c7864687ff1bec0498862870318a431585750c0e300c37c88610026183216cc40705b219c43f687e90fd61f94201838085b30b641ff834b0a8a2fa45b5862b0c0e300c400841b0fe50b6633a867305b219e2203c72f0e5a195439887330e6e106c1a1811d05d50ffe3fe88030fea201c1fe838083ab106c0ea438f81261a5c349869b0d16106c1c743dd8cc2024c34c43b18a2a024c4404381883615221aec64d0c7e192432382d90ca10c2e28c8041135e31e42688b9b04ee13fc24d801b06160da4607835c86d331e400d82a10a32134413b830506fe06941168b1b06b90c2e0a8851909a231e413b804109fe114416084ab0a810ade60783ee83af1d3426e876483ab0d0c1f1415198f2146426882770036126c0208b9b09fe1164228850b02e626bc0a88c98835309041b4415196ba0d62020c519093631e400d82a109a209dc26d84f502a208d429a850b02e60a2c45688f7057e101c64785bd00820fbc19782f5173206a41ad822b09ca2e54021c05503ae002c4ca404198f214642688277003611d424d84f502a22c0c15082350a6a142c2de8173080e323c15f88f7115a0a2c15684db098a10642138043035e073404d812303aa02bc02041d587860ffc08c83fd03aa0adc3e5883d111601742a383450f190ade1ee85e483ab211c43b88290bca16cc2cc412387860e4431186310b9617940ea812301760ec2091c5450e521f2409187ba83ab151442487590246215a04dc2a104ee08d415684c5013602bc0ea83910c4618c42c385e510e61f1441b805d0211075641a87c31112239c438409b854201065ca822b013601040d4409f83aa027a035c39109c218ac3b687410cbe1c8c3af855500ba072c1a5806a839b0a8413b8235055a131411481cd0f7a21ec43c884b0ee6045c2a28be903a6098c14b85b8845308a413182b70bca1dec419888511060a5c2cc85b1023216ea15bc6350c6e18942d885990e7e1454418422990a21ea440f88e7108507361508277046a0ab426280af172a024411581a9006601140e6874f09c2213a0e6c0bb04c619ac39087c10f7e07542e641af835e1fe43ed8793017604ba0d7c1530bca18d431d86250b160e4440187e10f3205043fa80bb0899054e402880b0fee202439c83c30a8a048e1a28b6a808731e428c84d100360a8413b849b09ea054411a853502e6142c213841908a611d458185bd080e323c15f88f7115a0ab426d84c50086048c09780d10bca201436c880b0fee20241e3811b02a5034631a86370c4a15d41c8880307fe1b5c06887e0825f1ffc3c987d111ce1fba091c4db025e046c0d780110032) (ReplayFast.packedGroup 6 0xd640d08bf103d207dc57e8453066201bc17b80b5019e02c205cc0b903a2072c1ee864281c7009407140f5885a17e205cc09f017202fe0a487428173098c09d80b90efa1e1c12286b4817303d4314859d02aa1bd404987090e221bfc20d833a813f1bbc42680930ea9018e63c851909a209dc00d803501220d6424d80470542010427b84f3035e054c16c82eb08de11ac0888485090e02cc23c84c5017205cc031842706820ee41de8373015e027c0d0823517e2071c0f4806f017e043402980e1023a03d431185af0292048c37780931099048e13181230276090a0a4c82f01261b8a091c2af056620ea08ec76f0f0a1e1c3b086610eee1d0c35a83fb08420f2408e80170536237a07ac3b117d21c42070c547029a026c08c86090c0a18945f4830d033a0ffc0cf809307fa2f8438a406f8122019c035811900d2024c1fe8123061a10a40a780f70a8e099407186030c12182c00885af0aca052407082630232090c09d877f0d0203d40374149908221641e48be0824704642a282970a2a188c315862f0c62181c04d81230efe098c42b81491089048e070885705721eaa070c2af05620acc3d1409f85b20a2c15f80670062000a034c19d0a2a188c31585870c0e026c034406b80d603843b186630f0a1d1404f8756817310bc6394035808211ac28c84f3006a02e40b9842f18e902e601a851909a231e413b801b0542126c02084f709e606bc0a982d905d611bc2358111090a121c0598479098a018c21385070b7a0d041dc83bd06c60dcc057812301720c340ce83fd02a202fc0cf838b0bc6177c587860701361a8c41c88df0e21067e1e583c90df505460338150833b218c440884f0d36027c4184151823213141fe814f03a60994304855707160f2441282d70d21053e3e388690d4620e444582b500ae0f242a1878c817302bc20185150c4618a431585870b5e177430380b9013601a41c5843d07921a3c4118b450f6901a643787bf109a01a434c40b9815e02fc15f8235038e063425a80b903d2053c41781e71099053e1c583cb07921be2091c0af098a048c05f82bf021a08d402981c7029a1dbc3c287870ec219843bb86b508420f2400b83fb05a5053625a86030c12181431885650c4a053c1c8814d0619053e32e86f500d905363c4875705660526210852c82471314033806b01c20c34331878505ae1d12070c513072210ec3bb876b0e7e07c4390406b8c4618ac2c3860700d6026e0e984b480d71dbc3aa87250cc201a602b844c806b14642688c7904ee006c24d804109e606bc175846f08d604442428487006a114c63a80690b7a01ac1f78afd1636022c01280e1016a2652035c5190936134402084f709e606bc0a98c7904ee006c175846b006a114c63a81510a8a121423784870166046414b85150c5e0fbc6078b1b17e200940d088e9055a268c0a7814d0efd00d628c84d118f209dc00d849b008213dc27981af02a60b64175815108de11ac0888485090e02cc26282f508320cbc01a842b0b7a026c59c8029066200cc0cc81a7033e0ab40a481cd024601aa0a4c4e10a8a067204dc01b0a32126c01a85bd008213cc0d784d109ee0bd4215832f083231e413b815305b20bac0a8854508de11ac0888485090e02cc262814916460cc40198199034e067c27082ad013624ac0cec40107220fec035862b0c4a075c30384b7052a198204dc4c5033a02bc064834f0452048c04d434f89c210041c8806b0c56075c30384b7002e19820cec4e100ce038405a86f512c201ac09180f70032075a0a4c01b0a32126c01a804109a213dc1f68c7904ee12141ac830506ed00d628c849b09a2010427b84f3035e054c63c827700360bd4237846b090a121c0598035033e06741988b391646268c474814913350d161fb839117d21dd219dc1190a8a2dac1f183c510c10cbe23582cd085a05ca175c35b099a011459c833082a331e428c84d104ee006c16c804109e611bc2358111090a126c27b81af02a6121c059830d02a2146424d84d1008213dc27981af02a631e400d84870166121413b846f08d6044416c830d08f20d042298c7500d2141c0338293110e20e442a87c7111602ec26e88e68527074c16784b50c1216d414982d780b20bac16b8973045605244b6430d90ba211c4148695013e21d20a8c0410a321344242849b09ee13cc0d78153090e02cc23c815110d21a8c440883907920d0c00b81d100b20c342b3806c82a3146463c84d104ee0104279846f08d60444242849b09ee06bc0a98487016611e4167830502a10bae02c895e859f1a1c340813b149505460e982650c1216d41a28151052720c441a88250786005c186415180b20544259428f8a1a10ac2854265868a12d20d7c46b0525054e1a78c8f086605ca059c51909a2010427b84f308f2126c63c801b054209dc26280b308d611bc2428111052606bc285817305b216f4031842706820d6c1de80af02a602fc15f8235038e0a3c16787fd10161fb43f087370dae150c1e482650fea10842b142cf87222fa4398428f8c5218ac2ba8607096a1fac36a8677079a1f7a0d7c479059a076c21782f5077a0d041ad80af0b7a054e0a9843b035e181431285130fea108c3cc41af835e108c339889d0fe506be3cb85eb0f15054e0a9872f0fca19cc3f987ef0fea100c1e4858c82a706bc0a988070faa)))) (q (q (q (ReplayFast.packedGroup 6 0x32c06b8078833f0df4622419d843e2f020bec3eb17cd00fe20a803f0201043e006897880970cb402540c5821e03120b8c1930479056e0d28b3280db064c0364159855618f20abc08b164105565cb8523054a04da0a9c137178631720a8c3570631053e0a580b482870c940a1414d985a2bea0a4c39f0025050e187830282830cac1cc413b85ea0fb41da837a822308cc61882e105ca0a94088412f98620a3417382a5021a0a0c1478bf317f5018e06b8062824714bc471411d993e08d208dc15902b608d208cc9e30706276a08bc21d03fd034e13480d2822b0a1c11a4113836606f40be88f70479043614082a10301040e1c18b8b104103fe1c1861e81ef0a040178b8d046903d6410861b05e1009e06b886b004e078c02f816f05ba044a072c00d126101ae10e806a81c7045414385c881c301741bc40d587ce2bb2068c0fd08162f9a022c0451681019e03381fc819f080428681ff054a09ac11a40cb808e08d4107824903f9032600788ba817f2864044800f139902ee546808913c502e627883af048206c458e40b5847e118a059c23f08ad02c600789d6815f230c62540ad87ce312a04fc5bd015902761be80130c39026e26984d707b22da2049c001018d01fe04280fe80fb1014009406f84f605c2036c493026d01ae1d4829e80d3020c308406784e60c2a031c087134901760438c1080b302141254057843a2f4202ac281162d011e0428214808702242754041886a228a01ecb91065a0694602848d093d00761af801d00fd00d648183028053158463b401b85920b0c0614015802a2a345958a18803301f40114017939e293c1d78a44802b0054102820713850056631899a80271464268801b0026078400a848306a5005663c801b0026078428c84d104ee0a8411a803d115a0afc1608173002e00541b084831802130c27f827d173611cc22c845116062d741ac802717e9005e00d851909a2004c0f08489135e11c45de40158036004c24b830118f20a8428c84d104ee078411a803d058205cc00c84c5002e019c020803508e211cc27f827d17362c0c22c845107821aec01480c916ba045c3bc8359184e101c1b48143002a25845bf814100b2075433840158fca19cc00a86d0806b146463c801b0542134413b801303c208d400c8017008200f41608173055a1314261803508b60d0422984db08ea2c0c08b84e516ba309c07186bb025e03442948805101610741f140418a3213442418012807b146428585350a72120c01ac4c308c213fa00cc2cb057a142a00bc01b0026125c1808c7905421464268827703c208d42628019097214e42858173051211c423984ff04fa2e6c22c8451078203245ae8c2707f200d437a803d071a005c54981cf03920e2a01ec009139d00d600d8c790542146426882770026078411a80190a72142c14484b908e213fc22c8173173611445ae814704fa00a461380c911ea051c268827d0052019c1c6800b11b606a44664019828e006c0098c7905421464268827703c208d424184c308b6114c23084ff09b614d4272850b02e60a2c5ae8359184e038c0648042802f0a8405a809d112a00f4001401398f2006c28c84d104ee131424d804108f213cc27b81af02a6121c059846b08de121408880130a1a142c14782cd03b6152c17a82eb055a0d0400c8b37077a0d8c05785bd00d601a408c80350122024c07180f7008e018c28a82d104c618ac00b8644808f0c343648711008e1b9201ac3fd006a0c3402a838b0bb2177c2c3860701361f1c42a844d00ae1a8a02ac43d07921edc43481f1104900d61fe811900c60a5c28a82630a2e188c21e83c90b0e1a0c3d28b451039006628c8c7909a209dc02084f308de11ac088849b035e13dc009828f05ea14341a0850b0a960ab400d815303b60bac1668485090e02cc23c801916ba038a00cc067098a16f401a811b04ce0154031830d033a067c049805d0526006435182b7110d018e2a282970a2a18ac31786070efe026c0e581d10cfd015605a806a806b03dc02a803503a2005c315839117d21ac202ac30d0d921c44378870b0dca02ec023c42303e100d61ae864d0786192a009c51918f2134413b804109e611bc2358111090a126c27b81af02a6006c24380b308f20a8426282d905d600d4048804700c6004c16682c10a0e040c0d0823508322fc40e381f701962e54014805500de03dc0368607002e026c327406d8c5617a41a2870f033a1adc364870b07ea0d9407283e8802f1554303806d0136005c37c406f80aa046c03780b1013e0c341a2862b0c0e026c06a886e813f242c05c809b013e04ec05f40b98c1218142b2862500da237c1a280570f4102c61ee809b0c0a18941a282ce80ab112c224844700aa0d741c7806f0172197202ac34b069a0d1c42d401380c631e428c84d104ee006c01a809106b2126c023804109ee13cc0d7815305b20bac237846b0222121424380b308f213140b980e30052004c1a0844705ea0cbc03380c906620bdc02a80b101ee0d744b0834707a502c6064844b012201bc05c840101620da205cc44b012607cc1a4834301a901be37a8019012607ca009c091008e09dc16c82a10172074c04d80e10c161814029859f0c4a03d407b826700de08b409381570dea006400983910d2101be144827705b2024402380b903a6038402980f501ee) (ReplayFast.packedGroup 6 0x296401489ad001200e402c804704a208d44e8891701ae095c03981110046031c65183e706120eb41b38a6e8053002401c829f005206d4014811106460f9c5778aed06fa29740098a5a805300a4141803913a229c45348917128a035c0a58b83061229ac0d782c514dd00fe1918a6905ae052c5884029864604441f38aed15de0df406283230066011c141813900be000c4e98a7d14fe075c06b862102960c242fb85f1112a056401f82f90196113c0148189097a128a14fc29f056e00e214fc11106460d8c1f38aed013a26c2141c00f05060a7c23582e5955a0b8604589e085070b8417282eb02220814236846b07ce2b240048b4d125216ac1418b3885d70a7c007846b11690b9614f803708d62a6a171c2e3011a02244ed42e3950a022c4ea42e1801e0a7c2358a8b0112278216ec9e508e2278216cc47114d90b5e1be838301810b4e20683aa819b2e0c58480cd028e15aa15cc12b160e1654184856d187e2e0a15bcad912690a5e0c4829685432c8401c429f88d600e45908a6c85070df45c0426186fa0302121c00911c908761918aee836b2b644a141179642296207cc02f03a100e601c8110818b246c009891c818329bc0098a6a81530cb45b681990952127a01cc0390152003406089850296003c121896108e2020c14f40c1801e25f40448960815300e4054800d001e022c4b040a9807200340608009015200044c188d112fe25f41f38b3906fa0dac00785d712c225d40418c1d12b5030601c808904a902a601b825e80ef050c0a08063823e0e4c09d403980120034468800d007203e4031807703e625f44c2814b001e258406b805d0276114c06283b7131a08fc5ba8203040e02a41d1898a80ef018c01c800d12fa2eb4153897f03e601dc06b805d15ce00b42f8813b12620df41d183170646262c58f8207184501e65948bfd022e08741b7406380f200e4060800d027226140a5800f12c20af42768ca5082e018c184898d04720eb44c58b4f05c60bc203cc039001a030403c8bac81f3003407c82b712fa256c4c2814b016a069e150898c81f306d40068039027207a40d380f916e6085c13082ef057200b4135823712b626144c580f305b60b9c08682a505460a0c0a582d102de0714298827d183e1cd207cc13908d60b4c23680f885a70b4c5d641b5801a25fc0da800d12ea00344be895b040a2c34498898718b2157c0e7898a836b00344bf81e9001a00e416b897504c2080c16c895b057206d42af42d992b626144c5838915fe003c4c684ed12c10b5e00682b685a72c4c5a98311000604ec193803085a305bc45242cf85ce23c40b6407783e62b9c02e803102760c5c03b886a80f307cc06b85f700f2105a02bc0571946153459142b992620ae44be42cd817a2de411a42c98a16102429242c5843a328c28c809a857b075c57342b9805a074201cc039161a2dca01cc03904d10ace29381fe8073097c072800d05660f9c15c897d057a262c1038baf12b600e4150c471131100e64be898b02722eb44c682a10166175c004814706da00e446842bd802601f41be83a904fe2f6c4ad42b9801a0f9c15b89850296262415c898b015e256c004800f000623444b0803101ae06342fb80ca857301f41468974856f11ac4c4406b80d601f413f828d15d626b2159c2b3049500e61d68038856b082c5d742b3801a03944c1832307ce2bbc4c58aed036b0df40098986831b0a340c681b503010ac614681fe855f127c184847e855b001448b4197832e08d441f8b8c855728a42388a2484a309441448bb08353080c0d4426f80120034467405f808e087408b8ca302da0a24137805e854316b40068c1513190a7e4ad80b5131907ee27481fa8537165430a4297847e230214ac00f13bd0a4e28c82368503002448b4277806e2b62134c00d130d099e004892684cb020c5864263801a304a12fc00d130509560068bac849700344bf4245801a234a121c00d131108be00789d0845b044450341e7805e07040c141d58752004a088c2150222079c4f7814b13f228042388a05016a0752114c27f00f9079e0f3821483e30cb427e41e783e2079c4fb41d583aa27da0e9ca0703a608562778a0083a717f44fb811113de074c4fc82150296118c0eac00d03aa265c0f18962842b08fc50242118746004a0e9c08d03a60b82088c11113f904be153821704c21f9c097420f895a0a0a0a6c14d16b2311209dc08b027507e60178adc822311ac50040f9842e09843f3811081b30cb430c406996460ea40418003037a0c1c1ab831b08b2036403485f101f200fa0ddc1bb014907de12a82ee83e70fac1ce41d183a20bba0f8c08903a9079e0e982ee83c7020c59041e1810a2b746528b1503ae0f445e341d78362075a0edc0d70be1075e6528b150862009a03dcb0d01ae01ec43541d5801e272a0e9c1d1005e31a20e8c28d116607fa0d6c387041206b20e7c37d0025029601680d701f602940548b65030107360618b61018d072e10881fe839300bc60541c784561544591801f013d06f606b8ae701060ea4183862101520a8c01f41b3843207e461a409f8752027c18340f7911a0a1c07b41b190d62c7c0f1826d02dd06be5bb85ff169d017e06b825e8073105c06b8ae7162a0b14010822f04b6017c05282ed007222920d4cb4f0b2204aa0d3c7e70c4d01e604683b30276)) (q (ReplayFast.packedGroup 6 0x8e41be85d5167e2c520ddc5090222075c0dd800b03bd06ee1f3800301ae06f40e7820303762b1a0efc9e303aa277a0ebc11107ce13141038473039e035c0e9c00b13c1073e01982cf114a051c0b0812b171224820e3c4731559038e07182fb036b11cc586895081c711cc54d803901c604420acc0051251038e1918aad07ce08745768ac706fa004c55f4039854e038c23a847308de2a6c0ac803904222afa01cc323158e2b244c48ab713c2081c278800505fa24a41be803882b3002c4c440e388e625445da8a6c80f311d4025c08f06c6321c0ac808708e6074c51281b505c626d40e3846f000e247c0258a8314b206e45b68079128e3164546404b950e021c4da8a8f0282052402588ab151a005427c894700ae038a0e3ca89036b023c0ac8473010e289400081b51592270412088c1031230f453641b5811e056423982e081c713c4071407583e604ec03a886a81c703cc3a5408f990e0bec0dc802f115e023c50f81c7036a01e62e4828b00f206e428c80e3113e2eea0e3c08f08e62b4a0daca85037200bc0c181890b9209fc4478aae82ef0f9c10e408f85f611cc0478b21024300dc54d408f990e0bec0dc802f115e04b40c181890b9209fc2398159036a048404781d502ed06d60dc8473005e17244578183031209fc0718177944a2b1c4478a8a81c706e42e4828b00f2038c0bb8223189d05de0dc85c9051601e4071802f177211bc28c889f09a605dc0a2415996420bea02bc15918b6015c28641198232275a096c473157d048e0948123025906a657a80fa81c709ec138814480cf00bc0dc80e308de17240c18bb9050e01940ef8235048e2eec033814481c700bc0dc825318e209cc07141978342127a0bbc27302ee11a411b81e508b9065601b8b2082ab073c5134151801a283a07cc0f905b60b9c08682a5038a07dc61b413d89e21d2a090c5c903720a2c1268078822f054424f4109907e0132074caf703dd034e0068992819f080c3194073802601cc03e403197ae04dc0c98030819b0c8c57640cb859e032616880911149031e007800911f102fe101855e817702ec10280be818b0e2423340bf8412284a05dc999040e26a205acba118420dea057c135190604da053c193006a049424e81e51745027e1c48c54812b1584067409184f22df203cc02f032d01de045807680e3027c2a8406b88260552030c1c70b4d017e1e780d280b3020c6524057881603f2011c127004500e604180a68053008c0148091019100a6011899b005200e402b80231669015e029802313de0f9c0008023144a0aac11f8a1503822fcc13f8899188616ac082857d00c22bac038893a80a7008c50f4039804602fa014cb31004700e414180230052003c5548a691642022c4ee404d805e061a014c00900720164029804d029600a402b805f03e62c84406891714e2035c11f85f116ea0e8c1038a6e80bf017c026806b0071015e004805900a6017c0268283007204e45cc806b101a0e8416c847100ae24a2035cb2113590166026800f00b200e202fc029029e0134007814b0072014c0888c410b2a15b41028059164229c456c8b990b36251202ccb2113a1014e026802300722c84533404d801e008c636811100520134045814f001e0b72026c029029631042c985a9001e008c01c804d05e609fc5338bf305c9013601482050012052c62085930b5216542be856d0aba003c011803900a601344a580f315c202541be83cb00b2017c13f8bf3047a062456d832106460c1c550405f83d603b4074823b07ca042421b8b1880b329dc0098a74809b02440048023009a299c0cc8aaa809b00040118039124601c4026819514cd00a6007802305c601640148117007100a601c80f913a200e407c806b007203e41418a69029613b45388111027200cc02f89ad008e01e45378281005229a202fc009122e29ac03b8a5f18b229bc060851906fa14fc592855e80b3008c01c8a8501f2299a011c00f0222016402f802300020a0c01c83e70176052c0628205015e0a6c62080b50baa164c1b585a906fa07bc13f8bf315922afc2c08ac6818b00e4141802300be016405d814b000222d40e08bf308e2060c13f89bd031222642bc8128817700042d28ab7038211c40c18297157501ce1be8bdc80b3008c17480390506008c02f8059029604e41f38121015e000406280bb09b611dc0e088af03062a240c48013171204a202fc05f029601cc011811107ce22f40578c410b2a1754130836a818b117c23882dd01122a2a039c13d00450166543808913b9008e01c8b2105020164011805f0296003c4e880c5135a06f453780b300e5031605a807385b229c202bc02f01ae01cc646805680e7035c1bc8b1f08b20f5c2f840598542016401c806b95b2251202cca5f06460b5c02c405f850629a202bcb7d02dd008e007803916420b6452c802300ae0a0c01c8a6915b200fc0a58945015e04445378a6b06c6004c035837d0af62bc202bc283007204e44d689d114e229a4023880d00ae052c5378009122e00a615e80d7061206a40b6402394be008c0148a5900be0e14141803913a229a44a28c070296002410182b9122d00a6011802914b1017e1c2832300b32bb401fc3e7022100a61c28283007229c45348aff0296002453780c114d6245c29f851909a6080c01f8b07128a0c24066402394be) (ReplayFast.packedGroup 6 0x98c0ce80a700da30bc57c8003003209a40c98c0b174e2c2c05880bd17fe09fc15d8b93087e325c5748383023202dc50140b5974e02c62618ba308b6314c5df40ab8d9a07fa053c00314e501d600c88f2807b26044ec813f13f5000e01e81f30006224c57c810100ea0174006800911a201c44c44075810e0e8c055407195f2067403680bd051614e45ff804c80bb00bc450404f8a720132001ca6d007a00642358009122e07cc0438a6b16e62b64001800f13a2017409d80750976045c0d480e0807b01c401e828d16c500f6038803d009e00bc6058a8880e301fc01e8a58809f319401ec03d0b8200f402781e304bd00f6027803d003201c405880b50cde029a05ac01900e202c406480b5117e0a52064c937016e24e205ac00f13c605dc4e540a793be02dc4ff40719126029c09c80c9117e01c41be894f064602d457640c983c603940f1800d131605dc4b140b587ce27fa053c01903c6092a051c1ab021101c6041822b09621352037c08301ae07341f9406d95f230bc0ce823480cb0a2c29a804c809f299c09c803d14d60b64027801900ca29a452f8a7114de274411f80fe80cb04e401e8a6b05b2013c0f48019027229a452f8a7114de08fc00480f5122e0eb45b9819d082e2c54085825a80b306846158234809f169c11585190026134c1d2863300dd0136164850e807b225c01e8193009a2c2c131403d88d62afa00dc16b0501006615380590046006405c8029164201640118a148033006403f803d0036078c64b403d803201fc52c401b803201fc632401980b2006c00c889300ca00bc6058abe8033006c00c802b009e29aa00cc03d0502006409c806d00fe29ac0da8a71047e067427d8a6714de29a42788071077609744e883af10a501c603880a7044a0402022c32d034a30145e1849f099e05d200dc13900b201b403f8b7311262be4131819d185e08d4145801b04a900f602c803d009a011201eca6b09220a0200fc01f0079006600c8471007a2afa00cc47105b20204605802f04c6302c0178018810311c455f404f93560cb40d28bd70146013a032c1e3005e2be40e08bf3164e0a2c0c582cd033a087c09a808100c9013657c8b43022620fc11a828b0099029e03881c704060df463081ec80db01b4030c3a900c21352052c1e502e901b61d48b230b4e08ac5ad401f865a056a00cc1b51136006400f83048037020c06b8ae700360294452854f030100666178c0d006a050c05082ff003101ae0d0811c803f049400f85f080b30a9c09c8a7300b201b445f806a80db0164539806d005e302c562406d80b229cc09c80c901a62be409281b5181a226c337819300da0c94048852107e22e9c05384cf16ae02f411a817517fe0c4c05a82bf05820bd423883bb094e10e2089c18b193d032602c8045808a098a034c11303050166034805917c901a653981e3190101662358059001e01a44f3405988d629cc09c83bf03a62b140a68c7f03c603245738453061e009e01381b100b1074e5398085164232020e8c1b103c103ee157830280e304dc0418ae701f6074409a406b80c201ac03841d1812202ba0e7c1e30b81072e14381fe80e315442d3807103ba2d9a022cb13161601141ed406b87522c8c2d388910456123c03584d881f307d407c4071845601c20e3c0830c4106f613a803280f301e4019404b809600ca047c08f0065029604180a4817302e44b541bb810a07420dac32b074e0c1a0a8c28d0565032601980d7010601ec167831501910536016832d08aa0664183804f0942104414e852080f7020c03d4121847e0532073c5190a1614e40e540d1872e17c205cc151006714242398acb08e600cc0058a6d051a22e44f040b581ae178403d40ad831209fc2c7405181162c3200ec01d00a100ce0198c8680e70ce42b78c5680730c8c54c403381ce271417d803308e600e4056898908de022c043836308ea11cc00080730c262afc05a80d100260dc41cd8c7508a613041988a56816b2b1c00a800b13ae31b44ee833913c902b62398121155901ce2a98205001631b201cc03308e600e44c4808b03a500e6237812d08e600e456381d503e201ca01cc47308ea11bc5568ac9156e000410380b90aa628044f085d7015a2b9c6424033938a0bec01c80330a1202d4002815988e624a205acb0d016a01ce039815882c3004c03e837d04fe3122039c111190a08140da816108e62ab41f38073157d06d60888473155a038e1f382b4816b04445d98015046614245868159176602d45608077192102d65868c8501e611cc55f8bb308de01dc0a08475016a03f427c87190e96041c55b84f113c900ce01c803281a300b423785c50332329c5d1845c806706d401980e301a206ec4dc8111040a2a541f38073153106ee08881bb040a157c1be838500262aaa0ddc32313760f9c576837d002626fa068c01513862a7455783850abe0442019c1bb006611cc54d4033822200cc1018c850abe0df4009812c806704440198205190900ce191803301a211cc4e0855f01e60df43a48013066506ee071816188e62b1a071cb0d01c60566239895081c7044423989c118b22a6a01cc2fb036a0564071803914de0754535403982b200e45338975001627440b082ac82b3038c01c81c7037611cc0ac850882c3081c262803301ae0b3c452814702c204ac5ba89210b2a))) (q (q (ReplayFast.packedGroup 6 0x144b9401b943e000e001801b00ba00e40d280490006006c09c801f00720174015805e80730174027801b000600e202ec01b00b9017e00189c680bb000c4df40499616090a022c193024a04dc5a381e5044e0b7c0ec845d05222ffa015c01d00ba017a00dc02b11260114024801b18090126015889314d5011600f802b008a224c09c804900be29aa024c049003e00ac0228893000604e4535805d8a32004c5eb81a500ba0194250840d044e08841d5806f08a214e41f78172809300ac449804880bf14645eb8c05034a017c24e82210149019628c8013034a0ca424e8395094a0fb40b9405f8a3230140d28329093a058c261405d8a322f5c60281a5093a088425e8174808b0304015c0450056007c001805d00be00f4036405f80ba01140368267003e0f7c034826880bb01140368ac503262b2c0f38c80808b000c015801f008a2a4452c8a89007b064c009803d1136064c458817d189a3282015c01f00560d8c0278065181a302c101802f01a2017c02e827f00fa320202ec1ef001a16ac02e896280cb2afc4a7802b008a2a240278363003e000c2388ac3047e00241348927005e079c5f98c2f07be311c0c781ab052227fc16a83f1057603cc3a9402b803e00ac042889b17660192042c01f15562ecc0458294805701b400f804500562a12034c02f00d2062c646813280d300bc0348081831e028a034c069026d00ae0638bb2803f00ac001801f137e00e60e48c6e805700e401540658392097a02fcc0b005e0392015c02b1582011400f802b0006064c0698c5e8057011400f802b00060194104805f0326034c00680e504be02144b1405f80ca0824015800f15560e1c0048081047e2d3404b85ab0b4615b42f980990992132c28a857700bd02060408ac280cb011400f800300ca064c0698c6480cb011454440399126007a015c01f112600ac00f800d001e262c0ab89e28057035400f802b00ca037c11f8afb0b56170c01c809f001a07244bf403980722d5454c40df801e003416e808b1642069a032c94900ca25441c48471188a254a015c0d5003e011400180db157e11ac2388ab50056067c56140db832630340a98bc3030208c4152815f01b312a424e40d5808a0d8c00f800f001a0b8c590897c81a7054c11e402b860a0c1c08f8b2d06ae2fb40458335170a0dd200fc003135a2dcc02780450006007c5eb8c05034a09cc11882a300560a0200fc0d301b2298c55f8a7f071211c42358a81188a29ea00ec01f00390126001804901a903660248003009e035600e8a6a81a7011452c401d980a0694196801d1721012609c804f14d6007e0d280d9003d00ae015804881a3011463240c78116325a032c94d08d62542027c04500da2962022c139008a013c063828d00ca064c44d817117fe080409982c304da076405e81c4819f086c28c84d300fa0a2409a827b114d032611a84bd032d031e022804f050208bc058c075011202745a5805880ab127428184ae809f0114535828d00ca013c10d81ff173a240400082c3019216845ec404f808a29ac032828d009a02bc02780550a822f4c1474055808a015453540af858e0b2c5c782ee809f0a34032804d095a24040c0820d0316013a032c213031e2fe2027c04f0469015614680af000201545b888af009a019464e81fa815f054427482ee814f0f9c077409d85120272042c3e7175d0116058821b14e6021402280a70326226c5d58bf903fe05a408a408594e602c4057821b181a30bc03a8137031e0aa411a8085050e31ec27f40af827202c410d8a73181a04dc09a80af04f60aa2058ca73014e031c0c98c2f00ea2c2c09b8213174e01640588287037e2ffa063c26314e6029c0c9889b02e203dc106813104da07f2060c89314e5029e0698a73018201d4617802f00aa08d441f80a68183038453980c7005e015456b81c117e6060c143818b046a02fe1068249181102de23080de814f0a1c0c3409d8112093c100408588b20f642918bea80eb08345e04045831605945d5401f803e0112037c235033630aa036c28100da003c0018a6b135a251453989f713a2124403b8a6914da299c2388a71047e06b453780c10a32033c0b0406d801e2744140800314be29ac4d6894514e627dc1918a6d08d629a4036808b08e229c40908a6f018214641be80bf0c6501b652f8a67013a035201ec03d1941017607983e7139100f61bf82d2800700f404380a7161a017401e8087014e2c840018019185e01b45628193181600c45d3806f161602c425d831900f631fa037c0db00dd01b657c8087117e147c036406f810e1164068406d874608ac26b405d8502098c02e803d80ea029c036803d043202140e5403d814e00f4037802f1816006454c403d803201bc4bd8003003201bc03a819d014e30bc0368af9016e064c45f813716162a8c5d380b1017a2ffc13f82bb07e600f205bc003003201bc5524075814e02dc017806f15ce01d205bc01904de01be07f80a7000601b461781010326302c45f8b0b026e00bc5d380b1037e2ffc15d806f016e1702080c0b700062b5207fc0a701fe02dc0e740ff816e0912070c009001a235a064c18b026607640bf40b7814e02dc10c8191006e02dc0538003012206cc63f4091843e024409a40b7816e00dc59080a6816f00dc0538af904c602dc0c8816d01ae095205bc22b0406) (ReplayFast.packedGroup 6 0x17244498183032602044978bbb115a2f02013c021005e002c009c0030042302c524400b8042002c009801b0066292a00dc02f003629245088025809e015c088401b805e023c23a82170095004e013800b8042002c01180b9005e01740078a1880170084239805b00a6009401c800b002e08440438b2100562c8406b8b0d0195002e010805b00a600e4088802508e6004c0548047141e268c102801b12e2002c4e78077002d011e2388a0b1472268451f893d01e6005c0a4814109f208cc51e80fd041604f2009c02108e6016c0298025007228dc0888473002e011c009837d00be01440f38bf3031209fc50780490b1d014605c89711346002c102855f139e014449f405f88e62902023c02508e211cc5208a370176293452389a3149e017c1c484f108aa09fc074402588e62924146805d000208040ff826b17e611cc60b818d012a05bc16883d500c2011c0508235017a02bc0c0850b06aa126424a802518d60d44257406180ba0004146818d01ce08040ff826b046e043428e820e80bb085c00b4053804211cc02e828d17e6014c465405d88e623fc484802100ba11cc487801708e6079c0c48bf304fe223c489801307462384102801a80bb00cc485405b88de11ac51280231495015e0118c1712820a340dd821700fa269c52980e314a9013e011805c804301a4010403f81ba2f5405b88a8807714745d24029813a22e460d82990235008617d8a2e8033023c03c8033011a019a007c02100d2000c01180b91446003c00c802903ce2fcc05484711336062413f893b145208b444c80f30b5615742be8adb063a03b2014c003004f008c512400f8006008c5128003004602e40f3806f033224ec116800f139a009c0ab8a1e804f0c8c1f38aed043a0552010ca731596000c64080211456079c017827f0312163c10289c71142005a010ca7317e6320200bc027002e008400c806c8043005c238802100462b44011846b0052053c55e40298046003c03289e700462a440fc8c808043005c00180b9142a2c840148a2a802f11cc00b8a4880372fcc05681e6802f11cc0138017015228ba00bc473145e009c00d8017006e11cc02b8a0f08d6291c01f805b028e008401781c117e6079c457827f031228dc4478a4d009e07541be8bdb1345008649f89710016273c4f9806106fa0dac2e9857b0042268c15a8aeb04522932010c14300f62b9c06b803b05fe00845ab849e80c327cc038893e80b724fc03089710016273c4f9805b06fa01c6027830701c60cac4d1808303b5016e4f9836b0ba2174c2e785fb0af6165c2ad81290256062410180fb06420c7c02d80a701d609fc07880f3030a268c0008c2880c300bc0e08bf303ce22bc13f8189146e223c0948b89009d015e2398a0f1216014c4b88a2f007e00bc0e08bf303ce015c457827f03120df451b888f009d015e003836b139e175451781e3005e07e44d1829b146d014e23981a2806f11cc5284017807200dc00b81e9004e11ac2398a2f14a2224c606893f040627cc02989a302c2036a029c06100e100e62398a48806f11cc5178a490326079c01c401d800a25c200bc47308d6005c5288a37149228bc6068125031a2d1a00bc47314a2009c235847108e628dc03a8c7d00fe268c5278a47149202c4067801d0776005c52689f300ae119449f401b88e629142388ab1004e11ac01b801900362aa40a789ba806f000c50f802314f22a14007825f03f2276a013c0270006014c01b8027000601cc05c8023190101ce013819500d3000c50a8065804629ca01bc06f004f2d4401384c508e62904517803712e2079c10a83e714920664027893f06fa033201bcb5108e629045178027042a11cc238803708d613141f38a4914a2013c28c807d06fa09fc1468617146e04140838ae9139e080c04d84d304fa030a013c06916a211cc0348065148229445178473149a0e0c01b8471149e11ac5238073141e30944858b2113e625c400589cf15ce009c184856880e711cc5268471149e11ac5238071121612045a4840e80d301a4037c0031436008c54f402781ae009c0d88a61012501a60378065013201a4039847108d611cc0118ad10706003c0a58023000616fc05981af061224b44f381d1152101ce01b800301722b6404b40698006014e0298ab280cb11cc032807300d20214036c00300d90216042806f800601ba042c08501330264011846b157902660018c92810b000c2388085143e000c13b80b8810b0e240118aff15a101a654a846b08e611c40328073000601a450d40739482291401b8b0d145d019623980650006268c239806500062934239806500062914239846b08e201940428003006e291c527893f0132005c02f8003148e293c04f820300e6085204fc0ab18110266278803701ea040c11c8203041207f451b408580062902032c47108d601940428a1b152a01a654b89b900d22a72042c06508d611c4036806f0712021404b802315a22bfc55e4097945624ec01f821c810b01bc50f847108d62aa41c48aff156101be5138023159d01b64cd8023138d01a6011838715fe2a9a032c47108d611cc50789f31482291c5278a4d134624fc105807280bf28dc4f98a41148e293c52689a3127e0824039402b805625c202ecadf024e012c525404f949a004c5284049840a268a01cc1a312e100ae00589ce803f)) (q (ReplayFast.packedGroup 5 0xf400b8005128227d44d380c514a9005e001800f0022224c01e819300650056536800f001a226c0c9801514760a34177813317fe010c0e1401595160a3445c40139422006450b4003801600240098a2f001a004c5288017024e004c00180150015005e0018013001e2844605802f0026007c00540058022290a001c013000a283c00180830022003c048819315f202f45ff828b005a032425e863900a9001600980111482004c001893f00160c8c00e81e7031230ec2358a468007099400180130106002c56c80b9000a008c08740038026003c33780028027005c00984730016020c56c802a802f003c041847305f6006404888bf08de10d40c98029016a04da008c0170106003c008832b064a006c018832d006a023c048847314da00a621a8041005a06dc5ff4017806e29b401a80170036003c0928029002e00d4237801b001e10d40c98ab9006500de2398035802e0034007800b003a07245174017801a003c008832b064a006c018808f002e292a018c08b00c5006e00580091935004618380111596004400680368023004400b8011001a003c00d803514d9006e005808f1466005600d801e802300340078011149629b401a801880230e4c0078141027600341be84bb0936127c28881890062049c005800f08d611cc0a482a7002228bc09781230b26180400a84cb149900c60078473006227b40c989f08063144400784bb08e211cc22980310172282419e8bf3038214f42574031801e052415381a5032600c449f899f146a28b41048ae48067003c5e1813708de23ac01d82308063027405f81a08007000c5174005800a25ba015c00512ed009e003800512c1008600e800a801f04b4524800d8012002e0058ac5001600840138c0b001e0032013c021005e002c006c98f001a009c0058a50804f008400c802703260cfc0ac4027801611cc56b401391260062007c01300162a4401080190016003c528401380262c840104013802602240108019001627aa009c08d002d002e009802b001600840138167024a00ca013c0130056002c0018021121e064c5e140138056002c0108013004e00c4019c003149100c60c98bff017a147406c4027801600ac0018a4a802700ac005800300420a1414580131492016448840138042002c0168c2f001600ac0108285005a062c009828d051609fc01380031212243c018806b097a11c4101890d008a127448a81ef122614442d185f3098d00ae239800b0042009c0158928805b0a144c8402b805600b40de815d024a10d419f833702f205ec11a8145058e096402685a7007d00ae26f88930379009e0058021005e009c21a84730372) (q (ReplayFast.packedGroup 2 0x52000c013001a291400989f30026000c0088a411346002c1f38013002a0004007838515da0c8c566801c802b002c004800108e628ba009c473000100160dc8b7a80032b2c5368003001a0014009800f003200940278001051a0bbc1588043049230dc07c8292800b00340018011001e00540f48a6d1126) (ReplayFast.packedGroup 1 0xc17d800f000600640c980050002009c00540038006003400089ce8007001c005400180160024000801300410006000808b1642))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18149 : (runProg 6 (evenMask 217) (s18149,get4 s18149 0) p18149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h37 h50 h51 h53 h57 h66 h77 h99 h101 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u54 := (R u53 (R u49 (R u37 Z2687 37) 49) 53)
  have u55 := (R u53 (R u49 (R u37 Z2693 37) 49) 53)
  have u61 := (R u53 (R u49 (R u37 Z2698 37) 49) 53)
  have u21 := (R u53 (R u49 (R u37 Z2700 37) 49) 53)
  have good : Claims4 f s18149 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5404,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R (R (R Z7457 u35 35) u55 55) u77 77) u99 99),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u48 Z2363 48),Z3823⟩,⟨⟨Z405,Z5848,Z405,Z405⟩,⟨Z1497,(R (R Z7680 u21 21) u54 54),Z1497,Z1497⟩,(R (R Z2652 u50 50) u51 51),Z4824⟩,⟨⟨(R Z721 u77 77),Z6796,(R Z721 u77 77),(R Z721 u77 77)⟩,(R (R Z1759 u97 97) u114 114),Z3104,Z5034⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z7136 u61 61),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,Z2143,Z3455,Z5181⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5543,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1348,(R (R Z7533 u35 35) u99 99),Z1348,Z1348⟩,(R u48 Z2409 48),Z3868⟩,⟨⟨Z501,(R (R Z6336 u55 55) u77 77),Z501,Z501⟩,⟨(R u96 Z1556 96),(R Z7750 u55 55),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2785 u114 114) u117 117),Z4893⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6836,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1924,Z3207,Z5066⟩,⟨⟨Z1138,Z7216,Z1138,Z1138⟩,Z2171,Z3543,Z5233⟩⟩,⟨⟨⟨Z283,Z5670,Z283,Z283⟩,⟨Z1376,(R (R Z7588 u35 35) u99 99),Z1376,Z1376⟩,(R u48 Z2461 48),Z4734⟩,⟨⟨Z557,(R (R (R Z6600 u35 35) u61 61) u99 99),Z557,Z557⟩,⟨(R u96 Z1602 96),(R (R (R Z7788 u35 35) u54 54) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2887,Z4929⟩,⟨⟨(R u115 Z971 115),(R Z6967 u55 55),(R u115 Z971 115),(R u115 Z971 115)⟩,Z2030,Z3262,Z5109⟩,⟨⟨Z1190,(R (R (R Z7261 u35 35) u55 55) u99 99),Z1190,Z1190⟩,Z2242,Z3632,Z5296⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5770,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1412,(R Z7645 u21 21),Z1412,Z1412⟩,(R u112 Z2481 112),Z4764⟩,⟨⟨Z616,Z6751,Z616,Z616⟩,(R u96 Z1646 96),(R (R Z3025 u51 51) u57 57),Z4973⟩,⟨⟨Z1023,(R (R Z7059 u35 35) u99 99),Z1023,Z1023⟩,(R u112 Z2076 112),Z3394,Z5153⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7366 u35 35) u55 55) u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2287 112),Z3713,Z5361⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5414,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1317,(R Z7489 u21 21),Z1317,Z1317⟩,(R u112 Z2377 112),Z3831⟩,⟨⟨(R u65 Z446 65),Z5862,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1505,(R (R (R Z7700 u35 35) u54 54) u99 99),Z1505,Z1505⟩,Z2671,Z4860⟩,⟨⟨Z749,Z6807,Z749,Z749⟩,Z1818,(R (R Z3152 u117 117) u121 121),Z5043⟩,⟨⟨Z1095,(R (R (R Z7141 u35 35) u55 55) u99 99),Z1095,Z1095⟩,Z2156,Z3463,Z5192⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5564,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1352,(R (R Z7537 u35 35) u99 99),Z1352,Z1352⟩,(R u112 Z2429 112),Z3876⟩,⟨⟨(R Z509 u66 66),(R (R (R Z6460 u21 21) u35 35) u99 99),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1560 96),(R (R Z7776 u35 35) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u115 Z2820 115),Z4907⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z6852 u35 35) u55 55) u99 99),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1966,(R (R Z3233 u55 55) u61 61),Z5072⟩,⟨⟨Z1142,Z7224,Z1142,Z1142⟩,Z2182,Z3559,Z5251⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5686,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1389,(R (R (R Z7600 u35 35) u54 54) u99 99),Z1389,Z1389⟩,(R u48 Z2468 48),Z4743⟩,⟨⟨(R Z563 u67 67),Z6734,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1606 96),(R (R (R Z7792 u35 35) u55 55) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2970 u50 50) u57 57),Z4935⟩,⟨⟨Z992,(R (R Z6992 u35 35) u99 99),Z992,Z992⟩,(R u48 Z2047 48),(R u112 (R u96 Z3300 96) 112),Z5118⟩,⟨⟨(R u32 Z1203 32),Z7280,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2253 48),Z3660,Z5309⟩⟩,⟨⟨⟨Z360,Z5784,Z360,Z360⟩,⟨(R u32 Z1432 32),(R (R (R Z7654 u21 21) u35 35) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2487 112),Z4774⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6760 u55 55),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R u96 Z1650 96),(R u115 Z3043 115),Z4994⟩,⟨⟨Z1030,(R Z7083 u21 21),Z1030,Z1030⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3412,Z5163⟩,⟨⟨Z1254,(R Z7379 u55 55),Z1254,Z1254⟩,(R Z2318 u61 61),Z3738,Z5376⟩⟩⟩,⟨⟨⟨⟨Z141,Z5452,Z141,Z141⟩,⟨Z1337,(R Z7497 u55 55),Z1337,Z1337⟩,(R u112 Z2387 112),Z3848⟩,⟨⟨Z459,Z6120,Z459,Z459⟩,⟨(R Z1515 u77 77),(R (R (R Z7704 u35 35) u61 61) u99 99),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R Z2680 u114 114),Z4866⟩,⟨⟨(R Z773 u77 77),(R Z6814 u55 55),(R Z773 u77 77),(R Z773 u77 77)⟩,Z1858,Z3158,Z5052⟩,⟨⟨Z1127,(R Z7159 u55 55),Z1127,Z1127⟩,Z2162,Z3489,Z5200⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),Z5570,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1356,(R Z7571 u21 21),Z1356,Z1356⟩,(R u112 Z2434 112),Z3880⟩,⟨⟨Z518,(R (R Z6578 u35 35) u99 99),Z518,Z518⟩,⟨(R u32 Z1578 32),(R (R Z7780 u35 35) u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2840,Z4914⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6892 u35 35) u99 99),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R Z1972 u101 101),Z3248,Z5081⟩,⟨⟨Z1175,(R (R Z7233 u21 21) u54 54),Z1175,Z1175⟩,(R Z2214 u35 35),Z3575,Z5269⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5692,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1399,(R (R (R Z7604 u35 35) u61 61) u99 99),Z1399,Z1399⟩,(R u112 Z2473 112),Z4749⟩,⟨⟨Z588,(R (R Z6739 u35 35) u99 99),Z588,Z588⟩,⟨(R u32 Z1636 32),(R (R (R Z7796 u35 35) u61 61) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z2993 u114 114) u121 121),Z4944⟩,⟨⟨Z999,(R (R (R Z7005 u35 35) u55 55) u99 99),Z999,Z999⟩,(R u112 Z2061 112),Z3322,Z5132⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7334 u21 21) u35 35) u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2273 112),Z3699,Z5333⟩⟩,⟨⟨⟨Z380,Z5826,Z380,Z380⟩,⟨(R u96 Z1446 96),(R (R (R Z7658 u21 21) u35 35) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u115 (R u113 Z2612 113) 115),Z4789⟩,⟨⟨Z671,Z6766,Z671,Z671⟩,(R u96 Z1654 96),Z3054,Z5000⟩,⟨⟨Z1038,(R (R Z7098 u35 35) u99 99),Z1038,Z1038⟩,Z2116,Z3432,Z5170⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7411 u21 21) u77 77),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R (R Z2346 u77 77) u101 101),Z3760,Z5391⟩⟩⟩,⟨⟨⟨⟨Z161,Z5497,Z161,Z161⟩,⟨Z1341,(R (R Z7513 u35 35) u99 99),Z1341,Z1341⟩,Z2401,Z3855⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6220 u55 55),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),(R (R (R Z7736 u35 35) u54 54) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2780,Z4885⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6823 u21 21),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z1865 u99 99),Z3189,Z5060⟩,⟨⟨Z1131,Z7202,Z1131,Z1131⟩,Z2167,Z3498,Z5206⟩⟩,⟨⟨⟨Z275,Z5582,Z275,Z275⟩,⟨Z1360,Z7582,Z1360,Z1360⟩,Z2453,Z3884⟩,⟨⟨(R u3 Z530 3),(R (R (R Z6588 u35 35) u55 55) u99 99),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1582 32),(R (R Z7784 u35 35) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2867,Z4920⟩,⟨⟨Z936,(R (R (R Z6937 u35 35) u77 77) u99 99),Z936,Z936⟩,Z1977,Z3252,Z5087⟩,⟨⟨Z1186,(R (R Z7248 u35 35) u99 99),Z1186,Z1186⟩,(R Z2236 u99 99),Z3615,Z5285⟩⟩,⟨⟨⟨Z310,Z5707,Z310,Z310⟩,⟨Z1403,(R (R (R Z7634 u21 21) u35 35) u99 99),Z1403,Z1403⟩,(R u112 Z2477 112),Z4758⟩,⟨⟨Z595,(R Z6744 u55 55),Z595,Z595⟩,(R u32 Z1642 32),(R Z2998 u114 114),Z4951⟩,⟨⟨Z1016,(R Z7041 u21 21),Z1016,Z1016⟩,(R u112 Z2070 112),Z3339,Z5137⟩,⟨⟨(R u96 Z1232 96),(R Z7361 u61 61),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2280 112),Z3707,Z5353⟩⟩,⟨⟨⟨Z398,Z5839,Z398,Z398⟩,⟨(R u96 Z1456 96),(R (R Z7672 u21 21) u61 61),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2628,Z4797⟩,⟨⟨Z714,(R Z6778 u61 61),Z714,Z714⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3099,Z5017⟩,⟨⟨Z1071,(R (R Z7117 u21 21) u61 61),Z1071,Z1071⟩,(R (R Z2134 u97 97) u121 121),Z3441,Z5176⟩,⟨⟨(R Z1301 u81 81),(R (R (R Z7435 u35 35) u77 77) u99 99),(R Z1301 u81 81),(R Z1301 u81 81)⟩,(R u48 Z2359 48),Z3764,Z5397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5406,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1307,(R (R (R Z7458 u35 35) u77 77) u99 99),Z1307,Z1307⟩,(R u48 Z2364 48),Z3826⟩,⟨⟨(R u65 Z434 65),Z5849,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,(R (R Z7688 u35 35) u99 99),Z1499,Z1499⟩,(R u115 Z2659 115),Z4839⟩,⟨⟨Z723,(R (R Z6797 u35 35) u99 99),Z723,Z723⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3135,Z5035⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R (R Z7138 u35 35) u99 99),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,Z2144,Z3456,Z5182⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5547,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1349,(R (R (R Z7534 u35 35) u54 54) u99 99),Z1349,Z1349⟩,(R u48 Z2410 48),Z3873⟩,⟨⟨Z504,(R (R Z6414 u35 35) u99 99),Z504,Z504⟩,⟨(R u96 Z1557 96),(R Z7753 u61 61),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2786 u114 114),Z4899⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6849 u35 35) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u37 Z1931 37),Z3208,Z5067⟩,⟨⟨Z1139,(R (R Z7218 u35 35) u99 99),Z1139,Z1139⟩,Z2172,Z3553,Z5234⟩⟩,⟨⟨⟨Z288,Z5680,Z288,Z288⟩,⟨Z1381,(R Z7593 u55 55),Z1381,Z1381⟩,(R u48 Z2462 48),Z4737⟩,⟨⟨(R Z559 u67 67),(R (R Z6676 u54 54) u55 55),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1603 96),(R (R (R Z7789 u35 35) u54 54) u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2891,Z4930⟩,⟨⟨(R u115 Z980 115),(R Z6971 u21 21),(R u115 Z980 115),(R u115 Z980 115)⟩,(R u48 Z2035 48),(R u48 (R u32 Z3274 32) 48),Z5111⟩,⟨⟨Z1196,(R (R Z7262 u35 35) u99 99),Z1196,Z1196⟩,(R u48 Z2243 48),Z3639,Z5301⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5772,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1418 32),(R (R Z7647 u21 21) u54 54),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2483 112),Z4766⟩,⟨⟨Z617,Z6753,Z617,Z617⟩,(R u96 Z1647 96),(R u115 Z3030 115),Z4975⟩,⟨⟨Z1027,(R (R (R Z7073 u35 35) u77 77) u99 99),Z1027,Z1027⟩,Z2083,Z3395,Z5155⟩,⟨⟨(R u96 Z1244 96),(R (R Z7367 u35 35) u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2295,Z3715,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5417,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1327,Z7490,Z1327,Z1327⟩,(R u112 Z2378 112),Z3832⟩,⟨⟨(R u65 Z447 65),Z5871,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,(R (R (R Z7701 u35 35) u55 55) u99 99),Z1507,Z1507⟩,Z2672,Z4861⟩,⟨⟨Z767,(R (R Z6809 u35 35) u99 99),Z767,Z767⟩,Z1834,(R (R Z3153 u117 117) u121 121),Z5045⟩,⟨⟨Z1122,(R (R Z7142 u35 35) u99 99),Z1122,Z1122⟩,Z2159,Z3465,Z5194⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5565,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R (R (R Z7538 u35 35) u61 61) u99 99),Z1353,Z1353⟩,(R u112 Z2430 112),Z3877⟩,⟨⟨(R Z510 u66 66),(R (R Z6480 u21 21) u55 55),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1561 96),(R (R (R Z7777 u35 35) u54 54) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u115 Z2830 115),Z4909⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6854 u35 35) u99 99),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1967,(R Z3234 u61 61),Z5076⟩,⟨⟨Z1145,(R Z7228 u21 21),Z1145,Z1145⟩,Z2184,Z3560,Z5254⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5687,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1390,(R (R (R Z7601 u35 35) u55 55) u99 99),Z1390,Z1390⟩,(R u48 Z2469 48),Z4744⟩,⟨⟨(R Z564 u67 67),Z6735,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1607 96),(R (R (R (R Z7793 u35 35) u55 55) u61 61) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2971 u50 50) u57 57),Z4936⟩,⟨⟨Z993,(R (R Z7002 u35 35) u99 99),Z993,Z993⟩,(R u48 Z2048 48),(R u112 (R u96 Z3306 96) 112),Z5124⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z7298 u35 35) u77 77) u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2255 48),Z3665,Z5312⟩⟩,⟨⟨⟨Z377,Z5800,Z377,Z377⟩,⟨(R u96 Z1440 96),(R (R (R (R Z7655 u21 21) u35 35) u54 54) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u115 (R u113 Z2602 113) 115),Z4777⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6761,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R u96 Z1651 96),(R u115 Z3045 115),Z4995⟩,⟨⟨Z1031,(R (R Z7086 u35 35) u99 99),Z1031,Z1031⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3417,Z5165⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z7394 u55 55) u61 61),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2327,Z3756,Z5378⟩⟩⟩,⟨⟨⟨⟨Z158,Z5482,Z158,Z158⟩,⟨Z1338,Z7498,Z1338,Z1338⟩,(R u112 Z2388 112),Z3849⟩,⟨⟨Z472,(R (R Z6134 u35 35) u99 99),Z472,Z472⟩,⟨(R u32 Z1533 32),Z7720,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2774,Z4876⟩,⟨⟨(R Z774 u77 77),Z6815,(R Z774 u77 77),(R Z774 u77 77)⟩,Z1859,(R (R Z3179 u54 54) u61 61),Z5053⟩,⟨⟨Z1128,(R (R Z7166 u54 54) u61 61),Z1128,Z1128⟩,Z2164,Z3493,Z5201⟩⟩,⟨⟨⟨Z247,Z5571,Z247,Z247⟩,⟨Z1357,(R (R Z7574 u21 21) u55 55),Z1357,Z1357⟩,(R u112 Z2435 112),Z3881⟩,⟨⟨Z519,(R (R (R Z6582 u35 35) u54 54) u99 99),Z519,Z519⟩,⟨(R u32 Z1579 32),(R (R (R Z7781 u35 35) u61 61) u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2864 u54 54) u55 55),Z4915⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6895,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R Z1973 u101 101),Z3249,Z5082⟩,⟨⟨Z1177,(R Z7235 u21 21),Z1177,Z1177⟩,Z2219,Z3579,Z5271⟩⟩,⟨⟨⟨Z300,Z5695,Z300,Z300⟩,⟨Z1400,(R Z7614 u55 55),Z1400,Z1400⟩,(R u112 Z2474 112),Z4751⟩,⟨⟨Z590,Z6741,Z590,Z590⟩,⟨(R u32 Z1638 32),(R (R Z7823 u54 54) u55 55),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R (R Z2994 u114 114) u121 121),Z4946⟩,⟨⟨Z1005,(R (R Z7007 u35 35) u99 99),Z1005,Z1005⟩,(R u112 Z2064 112),Z3328,Z5133⟩,⟨⟨(R u32 Z1219 32),(R Z7340 u21 21),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2274 112),Z3701,Z5334⟩⟩,⟨⟨⟨Z385,Z5827,Z385,Z385⟩,⟨(R u96 Z1450 96),(R (R (R (R Z7659 u21 21) u35 35) u61 61) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u115 (R u113 Z2614 113) 115),Z4791⟩,⟨⟨Z676,Z6769,Z676,Z676⟩,(R u96 Z1657 96),Z3080,Z5001⟩,⟨⟨Z1039,(R Z7103 u55 55),Z1039,Z1039⟩,Z2122,Z3433,Z5172⟩,⟨⟨Z1281,(R (R (R Z7414 u35 35) u77 77) u99 99),Z1281,Z1281⟩,(R (R Z2347 u77 77) u101 101),Z3761,Z5393⟩⟩⟩,⟨⟨⟨⟨Z185,Z5508,Z185,Z185⟩,⟨Z1342,(R (R Z7522 u35 35) u99 99),Z1342,Z1342⟩,(R u48 Z2406 48),Z3856⟩,⟨⟨Z488,(R (R Z6258 u35 35) u99 99),Z488,Z488⟩,⟨(R u96 Z1547 96),(R (R (R Z7737 u35 35) u55 55) u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2781 u114 114) u117 117),Z4887⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6824 u21 21) u54 54),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z1869 u99 99),Z3190,Z5061⟩,⟨⟨Z1133,(R (R Z7206 u35 35) u99 99),Z1133,Z1133⟩,Z2168,Z3500,Z5220⟩⟩,⟨⟨⟨Z276,Z5583,Z276,Z276⟩,⟨Z1371,(R Z7584 u55 55),Z1371,Z1371⟩,(R u48 Z2456 48),Z3885⟩,⟨⟨Z531,(R (R Z6590 u35 35) u99 99),Z531,Z531⟩,⟨(R u96 Z1599 96),(R (R Z7785 u35 35) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2869,Z4921⟩,⟨⟨Z941,(R (R Z6950 u35 35) u99 99),Z941,Z941⟩,(R (R Z2002 u35 35) u55 55),Z3253,Z5096⟩,⟨⟨Z1187,(R (R Z7258 u35 35) u99 99),Z1187,Z1187⟩,(R Z2239 u99 99),Z3616,Z5291⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5764,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1408,(R (R Z7638 u21 21) u54 54),Z1408,Z1408⟩,(R u112 Z2478 112),Z4760⟩,⟨⟨Z606,Z6746,Z606,Z606⟩,(R u96 Z1643 96),Z2999,Z4960⟩,⟨⟨Z1017,(R (R Z7044 u35 35) u99 99),Z1017,Z1017⟩,(R u112 Z2071 112),Z3372,Z5149⟩,⟨⟨(R u96 Z1236 96),(R (R Z7363 u35 35) u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2281 112),Z3708,Z5356⟩⟩,⟨⟨⟨Z401,Z5841,Z401,Z401⟩,⟨(R u96 Z1457 96),(R (R Z7673 u21 21) u54 54),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2647,Z4816⟩,⟨⟨(R Z718 u77 77),(R Z6780 u77 77),(R Z718 u77 77),(R Z718 u77 77)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3100,Z5019⟩,⟨⟨Z1076,Z7118,Z1076,Z1076⟩,(R (R Z2135 u97 97) u121 121),Z3445,Z5177⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R (R Z7452 u61 61) u77 77),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u48 Z2360 48),Z3794,Z5399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5407,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1315,(R (R (R Z7459 u35 35) u77 77) u99 99),Z1315,Z1315⟩,(R u112 Z2375 112),Z3827⟩,⟨⟨(R u65 Z440 65),Z5852,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1501,(R (R Z7698 u35 35) u99 99),Z1501,Z1501⟩,(R u115 Z2662 115),Z4842⟩,⟨⟨Z724,Z6799,Z724,Z724⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3141,Z5036⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R (R Z7139 u35 35) u99 99),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,Z2145,Z3458,Z5188⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5549,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1350,(R (R (R Z7535 u35 35) u55 55) u99 99),Z1350,Z1350⟩,(R u48 Z2411 48),Z3874⟩,⟨⟨(R Z506 u66 66),(R (R Z6416 u35 35) u99 99),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1558 96),(R (R Z7762 u54 54) u61 61),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u115 Z2818 115),Z4903⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6850 u35 35) u99 99),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1962,Z3210,Z5069⟩,⟨⟨Z1140,Z7221,Z1140,Z1140⟩,Z2178,Z3555,Z5248⟩⟩,⟨⟨⟨Z289,Z5683,Z289,Z289⟩,⟨Z1385,(R (R Z7598 u35 35) u99 99),Z1385,Z1385⟩,(R u48 Z2463 48),Z4739⟩,⟨⟨(R Z560 u67 67),Z6715,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1604 96),(R (R (R (R Z7790 u35 35) u54 54) u61 61) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2946,Z4931⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R (R Z6973 u21 21) u35 35) u99 99),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R u48 Z2038 48),(R u48 (R u32 Z3280 32) 48),Z5113⟩,⟨⟨Z1199,(R (R Z7263 u35 35) u99 99),Z1199,Z1199⟩,(R u48 Z2247 48),Z3641,Z5302⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5775,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),(R Z7649 u21 21),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2484 112),Z4767⟩,⟨⟨Z622,(R (R Z6755 u35 35) u99 99),Z622,Z622⟩,(R u96 Z1648 96),(R u115 Z3033 115),Z4977⟩,⟨⟨Z1028,(R Z7076 u77 77),Z1028,Z1028⟩,Z2084,Z3397,Z5156⟩,⟨⟨(R u96 Z1245 96),(R (R Z7368 u35 35) u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u37 Z2310 37),Z3716,Z5374⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5425,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1335,Z7491,Z1335,Z1335⟩,(R u112 Z2385 112),Z3842⟩,⟨⟨(R u65 Z452 65),(R (R Z5994 u35 35) u99 99),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,(R (R Z7702 u35 35) u99 99),Z1510,Z1510⟩,Z2673,Z4862⟩,⟨⟨(R Z771 u77 77),Z6812,(R Z771 u77 77),(R Z771 u77 77)⟩,(R Z1843 u35 35),(R (R Z3156 u117 117) u121 121),Z5046⟩,⟨⟨Z1125,(R (R Z7143 u35 35) u99 99),Z1125,Z1125⟩,Z2160,Z3467,Z5196⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5566,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1354,(R Z7567 u21 21),Z1354,Z1354⟩,(R u112 Z2431 112),Z3878⟩,⟨⟨(R Z511 u66 66),(R (R Z6498 u35 35) u99 99),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1572,(R (R (R Z7778 u35 35) u55 55) u99 99),Z1572,Z1572⟩,(R u115 Z2831 115),Z4911⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z6855 u35 35) u61 61) u99 99),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1969,(R (R Z3235 u55 55) u61 61),Z5078⟩,⟨⟨Z1148,(R (R (R Z7229 u21 21) u35 35) u99 99),Z1148,Z1148⟩,Z2189,Z3561,Z5256⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5689,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1394,(R (R Z7602 u35 35) u99 99),Z1394,Z1394⟩,(R u48 Z2471 48),Z4745⟩,⟨⟨Z565,Z6737,Z565,Z565⟩,⟨(R u96 Z1608 96),(R (R Z7794 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2988,Z4938⟩,⟨⟨Z995,(R (R Z7003 u35 35) u99 99),Z995,Z995⟩,(R u48 Z2050 48),(R u112 (R u96 Z3309 96) 112),Z5128⟩,⟨⟨(R u32 Z1210 32),(R (R Z7311 u35 35) u99 99),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2260 48),Z3680,Z5328⟩⟩,⟨⟨⟨Z378,Z5817,Z378,Z378⟩,⟨(R u96 Z1444 96),(R (R (R (R Z7656 u21 21) u35 35) u55 55) u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u115 (R u113 Z2603 113) 115),Z4778⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6764 u77 77),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u96 Z1652 96),(R Z3048 u121 121),Z4996⟩,⟨⟨Z1034,(R Z7091 u55 55),Z1034,Z1034⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3418,Z5166⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7398 u77 77),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2333,Z3758,Z5380⟩⟩⟩,⟨⟨⟨⟨Z159,Z5486,Z159,Z159⟩,⟨Z1339,(R (R (R Z7503 u21 21) u35 35) u99 99),Z1339,Z1339⟩,(R u112 Z2389 112),Z3852⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z6136 u35 35) u99 99),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),(R (R Z7734 u35 35) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2775,Z4881⟩,⟨⟨Z775,Z6816,Z775,Z775⟩,Z1860,(R (R Z3182 u54 54) u61 61),Z5056⟩,⟨⟨Z1129,(R (R Z7179 u35 35) u99 99),Z1129,Z1129⟩,Z2165,Z3495,Z5202⟩⟩,⟨⟨⟨Z261,Z5575,Z261,Z261⟩,⟨Z1358,(R Z7575 u21 21),Z1358,Z1358⟩,(R u112 Z2436 112),Z3882⟩,⟨⟨Z522,(R (R (R Z6584 u35 35) u54 54) u99 99),Z522,Z522⟩,⟨(R u32 Z1580 32),(R (R (R Z7782 u35 35) u54 54) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2865 u55 55),Z4917⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6905 u21 21),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R Z1974 u101 101),Z3250,Z5085⟩,⟨⟨Z1178,(R (R Z7239 u35 35) u99 99),Z1178,Z1178⟩,Z2228,Z3613,Z5273⟩⟩,⟨⟨⟨Z308,Z5703,Z308,Z308⟩,⟨Z1401,(R Z7627 u55 55),Z1401,Z1401⟩,(R u112 Z2475 112),Z4752⟩,⟨⟨Z591,Z6742,Z591,Z591⟩,⟨(R u32 Z1639 32),(R (R Z7826 u54 54) u61 61),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R (R Z2996 u114 114) u121 121),Z4948⟩,⟨⟨Z1014,Z7039,Z1014,Z1014⟩,(R u112 Z2065 112),Z3335,Z5134⟩,⟨⟨(R u32 Z1221 32),(R (R Z7344 u35 35) u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2275 112),Z3704,Z5338⟩⟩,⟨⟨⟨Z386,Z5833,Z386,Z386⟩,⟨(R u96 Z1451 96),(R (R Z7668 u21 21) u54 54),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u115 (R u113 Z2616 113) 115),Z4793⟩,⟨⟨Z688,(R (R Z6770 u35 35) u99 99),Z688,Z688⟩,(R u96 Z1658 96),Z3081,Z5014⟩,⟨⟨Z1040,(R (R (R Z7109 u21 21) u35 35) u99 99),Z1040,Z1040⟩,(R (R Z2130 u97 97) u121 121),Z3434,Z5173⟩,⟨⟨Z1283,(R (R Z7419 u55 55) u77 77),Z1283,Z1283⟩,(R u48 Z2349 48),Z3762,Z5395⟩⟩⟩,⟨⟨⟨⟨Z186,Z5522,Z186,Z186⟩,⟨Z1343,Z7525,Z1343,Z1343⟩,(R u48 Z2407 48),Z3861⟩,⟨⟨Z491,(R (R Z6260 u35 35) u99 99),Z491,Z491⟩,⟨(R u96 Z1548 96),(R (R Z7738 u35 35) u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z2782 u114 114) u117 117),Z4888⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6826 u21 21),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u53 (R u37 Z1879 37) 53),Z3193,Z5063⟩,⟨⟨Z1134,Z7209,Z1134,Z1134⟩,Z2169,Z3510,Z5225⟩⟩,⟨⟨⟨Z281,Z5586,Z281,Z281⟩,⟨Z1374,Z7585,Z1374,Z1374⟩,(R u48 Z2457 48),Z3886⟩,⟨⟨(R u3 Z532 3),(R (R Z6594 u35 35) u99 99),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1600 96),(R (R (R Z7786 u35 35) u61 61) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2870,Z4923⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6960,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2013,Z3260,Z5107⟩,⟨⟨Z1188,(R (R Z7259 u35 35) u99 99),Z1188,Z1188⟩,(R Z2240 u99 99),Z3619,Z5292⟩⟩,⟨⟨⟨Z320,Z5766,Z320,Z320⟩,⟨Z1410,(R Z7640 u21 21),Z1410,Z1410⟩,(R u112 Z2479 112),Z4761⟩,⟨⟨Z612,Z6748,Z612,Z612⟩,(R u96 Z1644 96),Z3018,Z4971⟩,⟨⟨Z1018,Z7047,Z1018,Z1018⟩,(R u112 Z2073 112),Z3378,Z5150⟩,⟨⟨(R u96 Z1238 96),(R (R Z7364 u35 35) u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2285 112),Z3710,Z5357⟩⟩,⟨⟨⟨Z403,Z5842,Z403,Z403⟩,⟨(R u96 Z1458 96),(R Z7675 u21 21),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2648,Z4819⟩,⟨⟨(R Z719 u77 77),(R Z6787 u77 77),(R Z719 u77 77),(R Z719 u77 77)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3101,Z5030⟩,⟨⟨Z1082,(R (R Z7119 u35 35) u99 99),Z1082,Z1082⟩,Z2136,Z3447,Z5179⟩,⟨⟨(R (R Z1304 u81 81) u121 121),(R (R (R Z7455 u35 35) u77 77) u99 99),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u48 Z2361 48),Z3797,Z5401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5413,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1316,(R (R (R (R Z7460 u35 35) u61 61) u77 77) u99 99),Z1316,Z1316⟩,(R u112 Z2376 112),Z3829⟩,⟨⟨(R u65 Z441 65),Z5858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,(R (R Z7699 u35 35) u99 99),Z1503,Z1503⟩,(R u115 Z2663 115),Z4847⟩,⟨⟨Z735,Z6804,Z735,Z735⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3147,Z5041⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R (R Z7140 u35 35) u54 54) u99 99),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,Z2146,Z3460,Z5189⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5559,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1351,(R (R Z7536 u35 35) u99 99),Z1351,Z1351⟩,(R u112 Z2428 112),Z3875⟩,⟨⟨(R Z507 u66 66),(R (R (R Z6458 u21 21) u35 35) u99 99),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1559 96),(R Z7768 u61 61),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u115 Z2819 115),Z4904⟩,⟨⟨Z883,(R (R (R Z6851 u35 35) u54 54) u99 99),Z883,Z883⟩,Z1963,Z3211,Z5071⟩,⟨⟨Z1141,(R Z7223 u55 55),Z1141,Z1141⟩,Z2180,Z3557,Z5250⟩⟩,⟨⟨⟨Z293,Z5685,Z293,Z293⟩,⟨Z1388,(R (R Z7599 u35 35) u99 99),Z1388,Z1388⟩,(R u48 Z2465 48),Z4741⟩,⟨⟨(R Z562 u67 67),Z6725,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1605 96),(R (R (R Z7791 u35 35) u55 55) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2968 u50 50) u57 57),Z4933⟩,⟨⟨Z989,(R (R Z6983 u35 35) u99 99),Z989,Z989⟩,(R u48 Z2039 48),(R u48 (R u32 Z3284 32) 48),Z5114⟩,⟨⟨Z1201,(R (R (R Z7264 u35 35) u61 61) u99 99),Z1201,Z1201⟩,(R u48 Z2249 48),Z3658,Z5308⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5777,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1430 32),(R (R (R Z7653 u21 21) u35 35) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2485 112),Z4768⟩,⟨⟨Z628,Z6758,Z628,Z628⟩,(R u96 Z1649 96),(R u115 Z3034 115),Z4992⟩,⟨⟨Z1029,Z7082,Z1029,Z1029⟩,(R (R Z2105 u9 9) u33 33),Z3399,Z5158⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7369 u35 35) u61 61) u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u37 Z2313 37),Z3719,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5429,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1336,(R (R Z7492 u35 35) u99 99),Z1336,Z1336⟩,(R u112 Z2386 112),Z3847⟩,⟨⟨(R Z455 u77 77),(R Z6088 u55 55),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1513 u77 77),(R (R Z7703 u35 35) u99 99),(R Z1513 u77 77),(R Z1513 u77 77)⟩,Z2674,Z4864⟩,⟨⟨(R Z772 u77 77),(R Z6813 u54 54),(R Z772 u77 77),(R Z772 u77 77)⟩,Z1857,(R (R Z3157 u117 117) u121 121),Z5049⟩,⟨⟨Z1126,(R (R (R Z7144 u35 35) u61 61) u99 99),Z1126,Z1126⟩,Z2161,Z3488,Z5198⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5568,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R (R (R Z7569 u21 21) u35 35) u99 99),Z1355,Z1355⟩,(R u112 Z2433 112),Z3879⟩,⟨⟨Z512,(R (R Z6500 u35 35) u99 99),Z512,Z512⟩,⟨(R u32 Z1577 32),(R (R Z7779 u35 35) u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2837 u117 117),Z4913⟩,⟨⟨Z920,(R (R Z6874 u54 54) u55 55),Z920,Z920⟩,Z1970,(R Z3236 u55 55),Z5080⟩,⟨⟨(R Z1173 u55 55),(R Z7231 u21 21),(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2205,Z3572,Z5257⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5691,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1398,(R (R Z7603 u35 35) u99 99),Z1398,Z1398⟩,(R u112 Z2472 112),Z4747⟩,⟨⟨Z567,Z6738,Z567,Z567⟩,⟨(R u32 Z1630 32),(R (R (R Z7795 u35 35) u61 61) u99 99),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2991,Z4940⟩,⟨⟨Z997,(R (R (R Z7004 u35 35) u54 54) u99 99),Z997,Z997⟩,(R u112 Z2058 112),(R u112 (R u96 Z3310 96) 112),Z5131⟩,⟨⟨(R u32 Z1215 32),(R (R Z7323 u35 35) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2261 48),Z3697,Z5330⟩⟩,⟨⟨⟨Z379,Z5819,Z379,Z379⟩,⟨(R u96 Z1445 96),(R (R (R Z7657 u21 21) u35 35) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u115 (R u113 Z2605 113) 115),Z4785⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6765,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u96 Z1653 96),Z3052,Z4998⟩,⟨⟨Z1037,(R Z7095 u21 21),Z1037,Z1037⟩,Z2110,Z3420,Z5168⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z7402 u35 35) u77 77) u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R (R Z2343 u77 77) u101 101),Z3759,Z5390⟩⟩⟩,⟨⟨⟨⟨Z160,Z5488,Z160,Z160⟩,⟨Z1340,(R (R Z7508 u21 21) u55 55),Z1340,Z1340⟩,(R u112 Z2390 112),Z3854⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6198 u35 35) u99 99),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),(R (R Z7735 u35 35) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2776,Z4883⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6820 u21 21) u35 35) u99 99),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1863,(R Z3184 u54 54),Z5059⟩,⟨⟨Z1130,(R (R (R Z7193 u35 35) u77 77) u99 99),Z1130,Z1130⟩,Z2166,Z3496,Z5204⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5576,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1359,(R (R Z7579 u35 35) u99 99),Z1359,Z1359⟩,(R u112 Z2437 112),Z3883⟩,⟨⟨(R u3 Z529 3),(R (R (R Z6586 u35 35) u55 55) u99 99),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1581 32),(R (R (R Z7783 u35 35) u55 55) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2866 u54 54),Z4919⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6923 u35 35) u99 99),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R Z1975 u101 101),Z3251,Z5086⟩,⟨⟨Z1185,Z7242,Z1185,Z1185⟩,Z2231,Z3614,Z5275⟩⟩,⟨⟨⟨Z309,Z5704,Z309,Z309⟩,⟨Z1402,(R (R Z7629 u55 55) u61 61),Z1402,Z1402⟩,(R u112 Z2476 112),Z4754⟩,⟨⟨Z593,(R Z6743 u54 54),Z593,Z593⟩,⟨(R u32 Z1640 32),(R (R (R Z7845 u54 54) u55 55) u61 61),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R (R Z2997 u114 114) u121 121),Z4950⟩,⟨⟨Z1015,Z7040,Z1015,Z1015⟩,(R u112 Z2067 112),Z3337,Z5136⟩,⟨⟨(R u96 Z1229 96),(R (R Z7353 u35 35) u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2279 112),Z3706,Z5339⟩⟩,⟨⟨⟨Z392,Z5837,Z392,Z392⟩,⟨(R u96 Z1452 96),(R Z7670 u21 21),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u115 (R Z2626 u99 99) 115),Z4795⟩,⟨⟨Z697,Z6773,Z697,Z697⟩,Z1712,Z3092,Z5015⟩,⟨⟨Z1041,(R (R Z7114 u21 21) u55 55),Z1041,Z1041⟩,(R (R Z2133 u97 97) u121 121),Z3439,Z5174⟩,⟨⟨Z1286,(R (R (R (R Z7425 u21 21) u35 35) u77 77) u99 99),Z1286,Z1286⟩,(R u48 Z2351 48),Z3763,Z5396⟩⟩⟩,⟨⟨⟨⟨Z187,Z5525,Z187,Z187⟩,⟨Z1347,(R (R Z7532 u35 35) u99 99),Z1347,Z1347⟩,(R u48 Z2408 48),Z3866⟩,⟨⟨Z497,(R (R (R Z6314 u35 35) u77 77) u99 99),Z497,Z497⟩,⟨(R u96 Z1549 96),(R (R (R Z7740 u35 35) u61 61) u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z2783 u114 114) u117 117),Z4892⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6830 u35 35) u99 99),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u37 (R (R Z1893 u5 5) u33 33) 37),Z3206,Z5065⟩,⟨⟨Z1137,(R Z7215 u21 21),Z1137,Z1137⟩,Z2170,Z3515,Z5228⟩⟩,⟨⟨⟨Z282,Z5666,Z282,Z282⟩,⟨Z1375,Z7586,Z1375,Z1375⟩,(R u48 Z2460 48),Z4733⟩,⟨⟨Z545,(R (R Z6596 u35 35) u99 99),Z545,Z545⟩,⟨(R u96 Z1601 96),(R (R (R (R Z7787 u35 35) u54 54) u55 55) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2879,Z4927⟩,⟨⟨(R u115 Z969 115),(R (R Z6962 u35 35) u99 99),(R u115 Z969 115),(R u115 Z969 115)⟩,(R (R Z2025 u99 99) u101 101),Z3261,Z5108⟩,⟨⟨Z1189,(R (R (R Z7260 u35 35) u54 54) u99 99),Z1189,Z1189⟩,(R Z2241 u99 99),Z3620,Z5294⟩⟩,⟨⟨⟨Z328,Z5768,Z328,Z328⟩,⟨Z1411,(R (R (R Z7643 u21 21) u35 35) u99 99),Z1411,Z1411⟩,(R u112 Z2480 112),Z4762⟩,⟨⟨Z614,Z6750,Z614,Z614⟩,(R u96 Z1645 96),(R (R Z3023 u51 51) u57 57),Z4972⟩,⟨⟨Z1019,(R Z7049 u55 55),Z1019,Z1019⟩,(R u112 Z2074 112),Z3380,Z5151⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7365 u35 35) u54 54) u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2286 112),Z3712,Z5359⟩⟩,⟨⟨⟨Z404,Z5843,Z404,Z404⟩,⟨Z1466,(R (R Z7679 u21 21) u54 54),Z1466,Z1466⟩,(R (R Z2651 u50 50) u51 51),Z4822⟩,⟨⟨(R Z720 u77 77),Z6793,(R Z720 u77 77),(R Z720 u77 77)⟩,Z1749,Z3103,Z5032⟩,⟨⟨(R Z1089 u81 81),(R (R Z7128 u35 35) u99 99),(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z2140,Z3452,Z5180⟩,⟨⟨(R (R Z1305 u81 81) u121 121),(R (R (R (R Z7456 u35 35) u54 54) u77 77) u99 99),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u48 Z2362 48),Z3799,Z5402⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18149 ok18149)
