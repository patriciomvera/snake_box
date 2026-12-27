import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s26312 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 9297996768450533867548) (lf 1171593) (lf 1171593)) (node (lf 64324987412501) (lf 15973564577) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 9002812826777043746830) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955257345633878072) (lf 9076743931454231822374) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46732801155093) (lf 8855337967672552390696) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840795) (lf 111059801374728) (lf 3959840795) (lf 3959840795)) (node (lf 138003676356811) (lf 137450899259412) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522841) (lf 1108013065238921320) (lf 3522841) (lf 3522841))) (node (node (lf 52228882915351) (lf 738678858970333196) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548465) (lf 1071984263790657544) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 945866982489210902) (lf 1810593) (lf 1810593)) (lf 5756068777307456864272)) (node (node (lf 8560081976655523119240) (lf 747686059164614682) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 112713566560397) (lf 1125997772773146636) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161131920359472) (lf 7748380198661611896868) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 6420178589958019465240))) (node (node (node (lf 13490266249) (lf 9298275991627431346204) (lf 13490266249) (lf 13490266249)) (node (lf 1098981675319574692) (lf 1108000967859552338) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106587159) (lf 8560235084195285319694) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144052860663513274) (lf 1126007670928080946) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 12282224791) (lf 8043618184630142189620) (lf 12282224791) (lf 12282224791)) (node (lf 8389107771) (lf 8559982879317617229832) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 1098993765584617492) (lf 6241820701) (lf 6241820701)) (node (lf 3506497) (lf 1126035160866668626) (lf 3506497) (lf 3506497))) (node (node (lf 270361) (lf 725162012908371982) (lf 270361) (lf 270361)) (node (lf 116561924391109) (lf 8559928838321111941132) (lf 116561924391109) (lf 116561924391109)) (node (lf 16443547845) (lf 9076897045045469675542) (lf 16443547845) (lf 16443547845)) (lf 7822122127965194256400)) (node (node (lf 103915460010125) (lf 1044925284308811812) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491851) (lf 1071984264059093004) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846315699) (lf 1071964474460110884) (lf 16846315699) (lf 16846315699)) (lf 9150539907251877609496))) (node (node (node (lf 112161729937549) (lf 8043600158137004769310) (lf 112161729937549) (lf 112161729937549)) (node (lf 105015642841239) (lf 1108019659557224564) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 1098960780235292692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720445434923302974) (lf 1108016362163191858) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 32437673631771) (lf 9371927876426256826426) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 7748380183268449107976) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 7748326147769501958166) (lf 8523604059) (lf 8523604059)) (lf 3490139)) (node (node (lf 125356406571173) (lf 88520752545812) (lf 125356406571173) (lf 125356406571173)) (node (lf 7047028745) (lf 1071939184081682444) (lf 7047028745) (lf 7047028745)) (node (lf 136904835670185) (lf 9002758790178584969242) (lf 136904835670185) (lf 136904835670185)) (lf 7379472327789397770256)) (node (node (lf 3288719377) (lf 1098969579348983846) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 1098956382188765198) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 9003056033251550101540) (lf 139104933028021) (lf 139104933028021)) (lf 6862945485923151052828))) (node (node (node (lf 927837191354318991) (lf 8043699237328807100446) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 639585915219591176) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 137449959620628) (lf 14564368585) (lf 14564368585)) (node (lf 2105585) (lf 1071984267817189444) (lf 2105585) (lf 2105585))) (node (node (lf 51129237069845) (lf 747686057956655112) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 8560172030501967134728) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 8560036930209727168534) (lf 17114587295) (lf 17114587295)) (lf 3424633)) (node (node (lf 57727112241161) (lf 747686058896179222) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860593524939) (lf 9076536751577721241612) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554573095116) (lf 1098989370088521754) (lf 138554573095116) (lf 138554573095116)) (lf 7527172381168909221904)) (node (node (lf 32439284441139) (lf 1157540566109143108) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 6567779558648170446862) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775538391) (lf 909834888008990758) (lf 136905775538391) (lf 136905775538391)) (lf 6862999529118679597084)))) (node (node (node (node (lf 1368207) (lf 8043681221830785957916) (lf 1368207) (lf 1368207)) (node (lf 64324987297813) (lf 134153975636084) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785989) (lf 7748515294555805351950) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302812360920) (lf 1126027461332369446) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46182978224149) (lf 9150548923247225389096) (lf 46182978224149) (lf 46182978224149)) (node (lf 138001528610995) (lf 1107960283042840584) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003407855771) (lf 130855037599764) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490077) (lf 16779165898) (lf 3490077) (lf 3490077))) (node (node (lf 34636696838159) (lf 1157532865769537548) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515681) (lf 1099009160089862152) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 1107996569074843670) (lf 2105553) (lf 2105553)) (lf 7822104113566684741648)) (node (node (lf 3959808045) (lf 801725404724740122) (lf 3959808045) (lf 3959808045)) (node (lf 14027432133) (lf 9076680866765797359628) (lf 14027432133) (lf 14027432133)) (node (lf 16175194289) (lf 9076545771971115532324) (lf 16175194289) (lf 16175194289)) (lf 7379454317788934766616))) (node (node (node (lf 24740957921293) (lf 6862963501421172195358) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 141303217979496) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839151127) (lf 9003056021156922195982) (lf 5839151127) (lf 5839151127)) (node (lf 2072701) (lf 1098989371699134514) (lf 2072701) (lf 2072701))) (node (node (lf 963870386419859607) (lf 9371900851529957670964) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094009373) (lf 1125984578364981256) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 1099005860212703252) (lf 14832853205) (lf 14832853205)) (node (lf 3490121) (lf 1126034062831419496) (lf 3490121) (lf 3490121))) (node (node (lf 1319065) (lf 738668412871671822) (lf 1319065) (lf 1319065)) (node (lf 5839118409) (lf 693631310173995020) (lf 5839118409) (lf 5839118409)) (node (lf 66528037642313) (lf 909817295017377818) (lf 66528037642313) (lf 66528037642313)) (lf 9371648630159615164432)) (node (node (lf 846773498580074636) (lf 1107975679092113444) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999913480378728590) (lf 1108016359613054988) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727597867093) (lf 945866983428735012) (lf 68727597867093) (lf 68727597867093)) (lf 6641539521041959993372))) (node (node (node (lf 25840603766799) (lf 7822257243650597011486) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418967) (lf 141304023400566) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401685) (lf 882790193923571732) (lf 5973401685) (lf 5973401685)) (node (lf 140204578824383) (lf 1126035158719184946) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 31887850700827) (lf 9150666042126304673878) (lf 31887850700827) (lf 31887850700827)) (node (lf 8523341879) (lf 9076545756577952743432) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 6125057705276382412822) (lf 6376054815) (lf 6376054815)) (lf 3473761)) (node (node (lf 3087335463) (lf 141298384551956) (lf 3087335463) (lf 3087335463)) (node (lf 114912455598217) (lf 7231817308207136849932) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020815994978472) (lf 7748434236359582302234) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 7895981161854204739600)) (node (node (lf 7583703057) (lf 111062621102130) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 6567716508253387145230) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 1108016361223667748) (lf 139104664330421) (lf 139104664330421)) (lf 7379472334386467536924))) (node (node (node (lf 26939175837705) (lf 9150566932148176764958) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639157) (lf 7231763262812585050120) (lf 12416639157) (lf 12416639157)) (node (lf 9150562459341049888920) (lf 945847186716147732) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3547567) (lf 1099009164116394052) (lf 3547567) (lf 3547567))) (node (node (lf 51129237020685) (lf 1157532865501102088) (lf 51129237020685) (lf 51129237020685)) (node (lf 499769) (lf 1126007668109508616) (lf 499769) (lf 499769)) (node (lf 761945) (lf 7231925400095752077334) (lf 761945) (lf 761945)) (lf 3375485)) (node (node (lf 97318121824421) (lf 882787998994300950) (lf 97318121824421) (lf 97318121824421)) (node (lf 14631420107) (lf 909818393589497868) (lf 14631420107) (lf 14631420107)) (node (lf 138553767592108) (lf 1071972170370531354) (lf 138553767592108) (lf 138553767592108)) (lf 8043681215233716191248)) (node (node (lf 102816619602099) (lf 1098986072023400516) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055538430163) (lf 8560027918612425900046) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905775308983) (lf 9002893904764476096550) (lf 136905775308983) (lf 136905775308983)) (lf 9297969746852769595420)))) (node (node (node (node (lf 40133852274697) (lf 8043735265026314502172) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702859460787) (lf 16778870817) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406084) (lf 9076680867865308987406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854496202495295672) (lf 1126034058402234406) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 47830836387863) (lf 7527172396562072010796) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004373065261234) (lf 7748308125674411048968) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029675162) (lf 115462277578772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506477) (lf 1071984268756713554) (lf 3506477) (lf 3506477))) (node (node (lf 105014032031895) (lf 141303217225740) (lf 105014032031895) (lf 105014032031895)) (node (lf 9445588753034933305504) (lf 1126034056388968456) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1982692) (lf 9002956946363166375958) (lf 1982692) (lf 1982692)) (lf 6346382602065745772560)) (node (node (lf 3892690988) (lf 1157540563290570778) (lf 3892690988) (lf 3892690988)) (node (lf 13758931085) (lf 1098989369148997644) (lf 13758931085) (lf 13758931085)) (node (lf 16577896691) (lf 7748434241857140441124) (lf 16577896691) (lf 16577896691)) (lf 6862999526919656341528))) (node (node (node (lf 24191134990349) (lf 7379481342685233922078) (lf 24191134990349) (lf 24191134990349)) (node (lf 65424633258007) (lf 137454523580449) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415315) (lf 137454926544910) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025498824769596) (lf 1071972171981144114) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 84626873552489231146975240) (lf 9298276005921082507318) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685107373) (lf 7748371176069194350600) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 16779165716) (lf 14832804045) (lf 14832804045)) (node (lf 3539277) (lf 137455464202358) (lf 3539277) (lf 3539277))) (node (node (lf 28590255439909) (lf 111060204134414) (lf 28590255439909) (lf 28590255439909)) (node (lf 704590) (lf 1044912086343385100) (lf 704590) (lf 704590)) (node (lf 65978214719560) (lf 9076536759274302636058) (lf 65978214719560) (lf 65978214719560)) (lf 7526983229984559317008)) (node (node (lf 3154436111) (lf 882796797234806822) (lf 3154436111) (lf 3154436111)) (node (lf 5436465169) (lf 675618010907705358) (lf 5436465169) (lf 5436465169)) (node (lf 68177774944340) (lf 1107996570014367780) (lf 68177774944340) (lf 68177774944340)) (lf 7600770212876601507868))) (node (node (node (lf 25290780835855) (lf 9150422816960100646942) (lf 25290780835855) (lf 25290780835855)) (node (lf 9076653869361651925158) (lf 6567671468958578475016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 747687700647411732) (lf 8120901717) (lf 8120901717)) (node (lf 9445881518900173848766) (lf 1098989372907094084) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 102265185861787) (lf 134151224172660) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325111) (lf 7748434226463977652232) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 8560027923010472411158) (lf 14967070927) (lf 14967070927)) (lf 3375473)) (node (node (lf 12282306727) (lf 17248632852) (lf 12282306727) (lf 12282306727)) (node (lf 128107668906121) (lf 9002704739286475030540) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175112365) (lf 8560172040397571784730) (lf 16175112365) (lf 16175112365)) (lf 7527055287578597376016)) (node (node (lf 11879686313) (lf 141303217537074) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 6567734522651896659982) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298262528114529304756) (lf 1126035157779660836) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 9297933718055750565916))) (node (node (node (lf 82209907429036952849055752) (lf 7379481348182792060968) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 9002650693891923230728) (lf 12416622761) (lf 12416622761)) (node (lf 1558297154291458074) (lf 137450093854740) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3457297) (lf 1126035159927144516) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230797) (lf 1157552656710696968) (lf 121506572230797) (lf 121506572230797)) (node (lf 1056817) (lf 1098989368880562184) (lf 1056817) (lf 1056817)) (node (lf 106390194915959185433296928) (lf 1125997773444235286) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473789)) (node (node (lf 128104447402121) (lf 1157552657650221078) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495245659191222340) (lf 1125991175703281676) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 140203773255855) (lf 9076843004048964386842) (lf 140203773255855) (lf 140203773255855)) (lf 9371864802941729341456)) (node (node (lf 1089973376620331187) (lf 137452108128324) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 64327403610195) (lf 7231871352502177021966) (lf 64327403610195) (lf 64327403610195)) (node (lf 1144050661371822262) (lf 1044946175365283878) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7379535384781250838556)))) (node (node (node (node (lf 39584029343753) (lf 8855419025868775440412) (lf 39584029343753) (lf 39584029343753)) (node (lf 846777897163571364) (lf 1044950573076250706) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1098999269653364932) (lf 130855440859150) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139105067032763) (lf 8560172053591711318066) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47282624069655) (lf 8043618181331607306286) (lf 47282624069655) (lf 47282624069655)) (node (lf 1126004372998078618) (lf 6125012661583527231496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369947) (lf 135253487173652) (lf 8389369947) (lf 8389369947)) (node (lf 3375425) (lf 1108016364310675538) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627843072142) (lf 1107962482805096460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5637767237) (lf 6051171644292049518604) (lf 5637767237) (lf 5637767237)) (node (lf 15638241445) (lf 9076843001849941131286) (lf 15638241445) (lf 15638241445)) (lf 6862891436130552741904)) (node (node (lf 4094009357) (lf 137449759260698) (lf 4094009357) (lf 4094009357)) (node (lf 6375989263) (lf 1071972169431007244) (lf 6375989263) (lf 6375989263)) (node (lf 16846348531) (lf 1125997774383759396) (lf 16846348531) (lf 16846348531)) (lf 8043618169236979400728))) (node (node (node (lf 112711552868493) (lf 8043591150937750011934) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957927) (lf 141303620681844) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631447) (lf 882787994900283412) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549821) (lf 9003056040948131495986) (lf 16980549821) (lf 16980549821))) (node (node (lf 119309428007063) (lf 8043735281518988918842) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685058205) (lf 9076536749378697986056) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 6051225692985136201750) (lf 14832738461) (lf 14832738461)) (lf 3424597)) (node (node (lf 99517413531813) (lf 130852689395726) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028805) (lf 6051207673089068548108) (lf 7047028805) (lf 7047028805)) (node (lf 128108474212521) (lf 909818394529021978) (lf 128108474212521) (lf 128108474212521)) (lf 7527028265980833103888)) (node (node (lf 131403384938639) (lf 141300801519654) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 111060204027918) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 9002956954059747770404) (lf 139104664576213) (lf 139104664576213)) (lf 8855148809891132719132))) (node (node (node (lf 10671497359) (lf 7896107270340352737310) (lf 10671497359) (lf 10671497359)) (node (lf 9076653868811560468630) (lf 1071933686255026184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 1044925280483049492) (lf 14564384981) (lf 14564384981)) (node (lf 1056881) (lf 1071972173189103684) (lf 1056881) (lf 1056881))) (node (node (lf 119859250970779) (lf 88519813005320) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819292335) (lf 9076599799773481287688) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1125990076862726166) (lf 17114587351) (lf 17114587351)) (lf 3482023)) (node (node (lf 31338833174565) (lf 135250735710228) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874296242312) (lf 7748371178268217606156) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16980418765) (lf 1126007669317468186) (lf 16980418765) (lf 16980418765)) (lf 7527091316375616405520)) (node (node (lf 16174686377) (lf 111063829061700) (lf 16174686377) (lf 16174686377)) (node (lf 6040502355) (lf 8559982882616152113166) (lf 6040502355) (lf 6040502355)) (node (lf 69277286588502) (lf 8560090982201348735014) (lf 69277286588502) (lf 69277286588502)) (lf 7600842270470639566876))) (node (node (node (lf 7674638256168252850312) (lf 7527172394363048755240) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 738665108095533064) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 1044932977064558612) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408153) (lf 1108000970611015762) (lf 3408153) (lf 3408153))) (node (node (lf 990895282853224588) (lf 137449759113224) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 1071972169162571784) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 1071964473520586774) (lf 1826977) (lf 1826977)) (lf 3383707)) (node (node (lf 128104447385737) (lf 1107974029086474262) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432139) (lf 8560090967907697573900) (lf 14027432139) (lf 14027432139)) (node (lf 1144046262788145326) (lf 1126035157108572186) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 6862891440528599253016)) (node (node (lf 1482805) (lf 127556905664545) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 909824990793580558) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 137452510822438) (lf 2039929) (lf 2039929)) (lf 7896044218846057807900))))) (node (node (node (node (node (lf 1237129) (lf 9371783744745506291740) (lf 1237129) (lf 1237129)) (node (lf 64325255864357) (lf 17248927946) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 9076599803072016171022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775554793) (lf 1126015366704283686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46732801187861) (lf 9150485872852442087464) (lf 46732801187861) (lf 46732801187861)) (node (lf 11584834534455804051482) (lf 945830694041583624) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245001371) (lf 111063828299796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 137454524383336) (lf 3391773) (lf 3391773))) (node (node (lf 34636696870927) (lf 1157515273583230988) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 9003056017858387312648) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 1044946174291542038) (lf 1777873) (lf 1777873)) (lf 6346364587667236257808)) (node (node (lf 8560118005452542083208) (lf 747682209196195866) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832738507) (lf 7748515293456293724172) (lf 14832738507) (lf 14832738507)) (node (lf 13577380161131920359472) (lf 8560036937906308562980) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 6862900447727854010392))) (node (node (node (lf 110512261177481) (lf 6862945487022662680606) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675520925860) (lf 137453047652434) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7986683991) (lf 9002956941965119864846) (lf 7986683991) (lf 7986683991)) (node (lf 1144052860663316666) (lf 945866984368259122) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14429708439) (lf 7822320306140008218676) (lf 14429708439) (lf 14429708439)) (node (lf 4094074925) (lf 1071941382836535304) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 1108000964973576212) (lf 8389369933) (lf 8389369933)) (node (lf 3522881) (lf 1099009166532313192) (lf 3522881) (lf 3522881))) (node (node (lf 270353) (lf 725164211931660302) (lf 270353) (lf 270353)) (node (lf 125358017413317) (lf 9002650696090946486284) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443547813) (lf 1126034057328492566) (lf 16443547813) (lf 16443547813)) (lf 7895909104260166680592)) (node (node (lf 12684992677) (lf 1044925282161328164) (lf 12684992677) (lf 12684992677)) (node (lf 122609439694991) (lf 9003056020057410568204) (lf 122609439694991) (lf 122609439694991)) (node (lf 16309182643) (lf 9002893903664964468772) (lf 16309182643) (lf 16309182643)) (lf 9298113859841822457880))) (node (node (node (lf 112161730035853) (lf 7379535385880762466334) (lf 112161730035853) (lf 112161730035853)) (node (lf 135802505322675) (lf 137455328985121) (lf 135802505322675) (lf 135802505322675)) (node (lf 1108004270019068054) (lf 1107967979624251412) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14093889002893308837950) (lf 137454926839858) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 50029859676187) (lf 7896161336625625464904) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 8560036922513145774088) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 8559982887014198624278) (lf 6376087583) (lf 6376087583)) (lf 3375457)) (node (node (lf 1368103) (lf 88521021014036) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 9002686724887965515788) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621449416) (lf 9076545766473557393434) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 7527046280379342618640)) (node (node (lf 3288703017) (lf 1107976778603741222) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 1107963581577723918) (lf 14027448465) (lf 14027448465)) (node (lf 136905641205941) (lf 9076843009546522525732) (lf 136905641205941) (lf 136905641205941)) (lf 7379454319987958022172))) (node (node (node (lf 1187857) (lf 8043735266125826129950) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 5534662808028219293704) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 801731996492808212) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 9003056050843736145988) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025421) (lf 1157516372826439688) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 1071964472581062664) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 9002758787979561713686) (lf 778333) (lf 778333)) (lf 3449251)) (node (node (lf 26940786647049) (lf 801729254424723478) (lf 26940786647049) (lf 26940786647049)) (node (lf 119860593524939) (lf 1125990076191637516) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554573095084) (lf 1107996569343279130) (lf 138554573095084) (lf 138554573095084)) (lf 7600959357463881646096)) (node (node (lf 3624304691) (lf 1044942876494856260) (lf 3624304691) (lf 3624304691)) (node (lf 1089990970954121427) (lf 7231862345302922264590) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775538359) (lf 7748515307749944885286) (lf 136905775538359) (lf 136905775538359)) (lf 7822230220953321111580)))) (node (node (node (node (lf 1368215) (lf 7600977378459460927516) (lf 1368215) (lf 1368215)) (node (lf 101716973740197) (lf 141303620386932) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 8560172033800502018062) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302812360888) (lf 1099009162103128102) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46182978256917) (lf 7527055302971760164908) (lf 46182978256917) (lf 46182978256917)) (node (lf 138001528610971) (lf 137448080441352) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407790235) (lf 1098986069003108372) (lf 138003407790235) (lf 138003407790235)) (node (lf 3440927) (lf 1108019662308687988) (lf 3440927) (lf 3440927))) (node (node (lf 52228882882575) (lf 111061480079372) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105529) (lf 1108016359344619528) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 137452510691350) (lf 1712289) (lf 1712289)) (lf 7895891089861657165840)) (node (node (lf 385069) (lf 882794047985975322) (lf 385069) (lf 385069)) (node (lf 114912724033677) (lf 1126007668377944076) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145169) (lf 1125991177313894436) (lf 16175145169) (lf 16175145169)) (lf 7822176175558769311768))) (node (node (node (lf 42333143965709) (lf 7527046288075924013086) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680279) (lf 1099005863232700520) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426781003799) (lf 9076842997451894620174) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711438235534524508) (lf 1107996570953891890) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 1253401) (lf 8043618185729653817398) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 6567779555349635563528) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 1108013059601661972) (lf 14832853197) (lf 14832853197)) (node (lf 3391821) (lf 1126035162343063656) (lf 3391821) (lf 3391821))) (node (node (lf 1319057) (lf 747686058359308302) (lf 1319057) (lf 1319057)) (node (lf 5772001352) (lf 747674506507747340) (lf 5772001352) (lf 5772001352)) (node (lf 66528037642281) (lf 7748371185964799000602) (lf 66528037642281) (lf 66528037642281)) (lf 6346391609265000529936)) (node (node (lf 1433647) (lf 137449960644644) (lf 1433647) (lf 1433647)) (node (lf 1071978771065200782) (lf 137454926528524) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 68727597867061) (lf 1044946175231066148) (lf 68727597867061) (lf 68727597867061)) (lf 6862900449926877265948))) (node (node (node (lf 43432789811215) (lf 7896044219945569435678) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322663) (lf 5239505895649074839560) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 111061009383444) (lf 5973401673) (lf 5973401673)) (node (lf 140204310388959) (lf 945866985576218692) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 49480036745243) (lf 88519813898248) (lf 49480036745243) (lf 49480036745243)) (node (lf 4228243487) (lf 1125991175434846216) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 6567779563046216957974) (lf 8523604047) (lf 8523604047)) (lf 3490145)) (node (node (lf 3624206375) (lf 97867339808788) (lf 3624206375) (lf 3624206375)) (node (lf 128107668906181) (lf 909811796519632908) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052578913616040) (lf 9002812833374113513498) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 9150359758868735950864)) (node (node (lf 11879702701) (lf 141300801617970) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 7748308128972945932302) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618513076) (lf 137454926725156) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 7600833263271384809500))) (node (node (node (lf 44533509398537) (lf 9298140884738121613342) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639145) (lf 909805199181332488) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 1044926379994693652) (lf 1794139) (lf 1794139)) (node (lf 3375377) (lf 137454926987332) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280076) (lf 111061480046600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 945866981549686792) (lf 499761) (lf 499761)) (node (lf 761937) (lf 909824991330451478) (lf 761937) (lf 761937)) (lf 3391869)) (node (node (lf 101716168335525) (lf 111061480161302) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 7748380185467472363532) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 9002956948562189631514) (lf 140203907735759) (lf 140203907735759)) (lf 7600977371862391160848)) (node (node (lf 133602945179827) (lf 1157559257807093828) (lf 133602945179827) (lf 133602945179827)) (node (lf 133055538446547) (lf 1071946880797409294) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204310421719) (lf 9076680881059448520742) (lf 140204310421719) (lf 140204310421719)) (lf 6863008536317934354460)))) (node (node (node (node (lf 40134926016521) (lf 9150539909450900865052) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702322573477) (lf 16778870945) (lf 134702322573477) (lf 134702322573477)) (node (lf 990910679573217476) (lf 1126007668512161806) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204713140467) (lf 1126035157913878566) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 47832447000599) (lf 7600977387255553949740) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150620029082) (lf 8559964864919107715080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 127556905664532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457327) (lf 9003056058540317540434) (lf 3457327) (lf 3457327))) (node (node (lf 122606218076311) (lf 1098966829160628236) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 1126035155900612616) (lf 1613893) (lf 1613893)) (node (lf 1908965) (lf 1126015365630541846) (lf 1908965) (lf 1908965)) (lf 6420169578360718196752)) (node (node (lf 1417261) (lf 1044923634571608090) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1107996568403755020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846332147) (lf 8560090981101837107236) (lf 16846332147) (lf 16846332147)) (lf 7822230218754297856024))) (node (node (node (lf 41783321034765) (lf 8043564129339985739806) (lf 41783321034765) (lf 41783321034765)) (node (lf 65425170161703) (lf 137454524047464) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748119) (lf 9076897040647423164430) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599029) (lf 9002956961756329164850) (lf 16980599029) (lf 16980599029))) (node (node (lf 84628054252200188107210772) (lf 8043681238323460374586) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 8560027915313891016712) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 1108019656671526932) (lf 16980353237) (lf 16980353237)) (node (lf 3359055) (lf 1126035163148370036) (lf 3359055) (lf 3359055))) (node (node (lf 2953117733) (lf 111061480095758) (lf 2953117733) (lf 2953117733)) (node (lf 1646665) (lf 1098955282677137420) (lf 1646665) (lf 1646665)) (node (lf 61579698176040) (lf 1125990077131161626) (lf 61579698176040) (lf 61579698176040)) (lf 7895918111459421437968)) (node (node (lf 4228243471) (lf 111061814788129) (lf 4228243471) (lf 4228243471)) (node (lf 5436448841) (lf 738668406630416398) (lf 5436448841) (lf 5436448841)) (node (lf 65978550091828) (lf 137452510806052) (lf 65978550091828) (lf 65978550091828)) (lf 7822131141761518780444))) (node (node (node (lf 42882966880271) (lf 9297996769550045495326) (lf 42882966880271) (lf 42882966880271)) (node (lf 9076653869361651925142) (lf 7231754255613330292744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 882795691481792532) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 1107996572161851460) (lf 1056895) (lf 1056895))) (node (node (lf 119857371906203) (lf 16778535041) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325103) (lf 8560090965708674318344) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 1071946881334280214) (lf 17114587355) (lf 17114587355)) (lf 3408241)) (node (node (lf 100067236446375) (lf 115459526115348) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044953874766045380) (lf 9076491715581447454732) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16980517069) (lf 1071964473789022234) (lf 16980517069) (lf 16980517069)) (lf 7895990169053459496976)) (node (node (lf 11879686289) (lf 1157560356110778418) (lf 11879686289) (lf 11879686289)) (node (lf 49483795300435) (lf 7231817309306648477710) (lf 49483795300435) (lf 49483795300435)) (node (lf 9298276040562678857908) (lf 7231925408891845099558) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 9371720694350722990108))) (node (node (node (lf 79724190736521) (lf 7379508369780556333096) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622745) (lf 9076437670186895654920) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 882803388063301652) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 1044950575827714130) (lf 3490065) (lf 3490065))) (node (node (lf 121508719730843) (lf 130852689346568) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788214909369626001440) (lf 1107996568135319560) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 909834886935248918) (lf 1827037) (lf 1827037)) (lf 3506557)) (node (node (lf 97318121808009) (lf 130852689461270) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495245659191222284) (lf 7231925394598193938444) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139654084813006) (lf 1126027460527063066) (lf 139654084813006) (lf 139654084813006)) (lf 7896134284241535614992)) (node (node (lf 133053122248883) (lf 141304022990916) (lf 133053122248883) (lf 133053122248883)) (node (lf 51132995625029) (lf 909818393723715598) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117028513516011702) (lf 130855441055782) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7527109337371195686940)))) (node (node (node (node (lf 39585103085577) (lf 9150566931048665137180) (lf 39585103085577) (lf 39585103085577)) (node (lf 9002857885867424759972) (lf 1157552661676752978) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854716100) (lf 1098989369283215374) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204578660539) (lf 1071964475399634994) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 47282624118807) (lf 7600959373956556062766) (lf 47282624118807) (lf 47282624118807)) (node (lf 4094124085) (lf 7231817306008113594376) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 16778870804) (lf 6241869853) (lf 6241869853)) (node (lf 3408193) (lf 137454927102034) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 137448348983308) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 6567680478356856487948) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007269) (lf 1126027460258627606) (lf 2007269) (lf 2007269)) (lf 7379400270195359711248)) (node (node (lf 11068316686594672459788) (lf 747687708901818404) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1504253957957607438) (lf 9002956940865608237068) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16577880275) (lf 909834887874773028) (lf 16577880275) (lf 16577880275)) (lf 7822320290746845429784))) (node (node (node (lf 112711552966797) (lf 6863008537417445982238) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 141303754899574) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 945838390622994452) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 9076843017243103920178) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878685320454294) (lf 8855419042361449857082) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091061) (lf 1125990075923202056) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 6125012669280108625942) (lf 16980353181) (lf 16980353181)) (lf 3424599)) (node (node (lf 125905692598437) (lf 1098966829294845966) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899512329) (lf 7231799293808627335180) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803273) (lf 7748380193164053757978) (lf 136905372803273) (lf 136905372803273)) (lf 7822176171160722800656)) (node (node (lf 855780697969049742) (lf 945847192018108454) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 945833992576466958) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576181) (lf 9076743930354720194596) (lf 139104664576181) (lf 139104664576181)) (lf 9150296715071022415900))) (node (node (node (lf 13892722831) (lf 8043681222930297585694) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 9002641686692668473352) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 130852889853972) (lf 14564384969) (lf 14564384969)) (node (lf 2105599) (lf 9002956971651933814852) (lf 2105599) (lf 2105599))) (node (node (lf 1286173) (lf 725162012505718792) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 1125997772504711176) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 7231871356900223533078) (lf 14967038111) (lf 14967038111)) (lf 3506545)) (node (node (lf 22542605918217) (lf 16778534932) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766045320) (lf 8560027917512914272268) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16980418733) (lf 945866982757646362) (lf 16980418733) (lf 16980418733)) (lf 7379535378184181071888)) (node (node (lf 16174686353) (lf 111063828799556) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 9002704740385986658318) (lf 120410953392339) (lf 120410953392339)) (node (lf 69277286588470) (lf 9002812839971183280166) (lf 69277286588470) (lf 69277286588470)) (lf 7822203199355556839452))) (node (node (node (lf 7674638256168252833928) (lf 7822320299542938452008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33539064487963) (lf 747672307484491784) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003542139035) (lf 130853829492756) (lf 138003542139035) (lf 138003542139035)) (node (lf 3424537) (lf 137453047988306) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 725157614727577612) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 9002956938666584981512) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 9002893895968383074326) (lf 1810649) (lf 1810649)) (lf 3473791)) (node (node (lf 128105521160329) (lf 137449759227926) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724082829) (lf 1071954577244700684) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017433774) (lf 6567788577942053109796) (lf 139654017433774) (lf 139654017433774)) (lf 7526974227183351070744)) (node (node (lf 31339638579237) (lf 127556906131560) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 7748434229762512535566) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 8560235097389424853030) (lf 66528440393833) (lf 66528440393833)) (lf 8043618171436002656284))))) (node (node (node (node (node (lf 1368201) (lf 7527172387765978988572) (lf 1368201) (lf 1368201)) (node (lf 33538661720085) (lf 134153975529505) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307530437) (lf 1125997772907364366) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554777) (lf 1071984265803923494) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 28589181566997) (lf 9298059825442386935848) (lf 28589181566997) (lf 28589181566997)) (node (lf 138001394393267) (lf 1044909887320129544) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855819) (lf 945863679390810132) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440925) (lf 134156392153204) (lf 3440925) (lf 3440925))) (node (node (lf 52228882915343) (lf 747686058225090572) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 9076842994153359736840) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 130855440924694) (lf 2105561) (lf 2105561)) (lf 6420151563962208682000)) (node (node (lf 8560118009301034123400) (lf 801725399423000602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793849485) (lf 8560172032700990390284) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194345) (lf 1071947981785448484) (lf 16175194345) (lf 16175194345)) (lf 7895918115857467949080))) (node (node (node (lf 900812294652559497) (lf 7379454321087469649950) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1499191) (lf 141304023105618) (lf 1499191) (lf 1499191)) (node (lf 6376054867) (lf 9076743918260092289038) (lf 6376054867) (lf 6376054867)) (node (lf 1135045111048782010) (lf 1044946176170590258) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 118209782210711) (lf 9150539922645040398388) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 9002704737087451774984) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 137453047005204) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1108016365787070568) (lf 3547567) (lf 3547567))) (node (node (lf 1319071) (lf 738668406630522894) (lf 1319071) (lf 1319071)) (node (lf 125358554284229) (lf 9076437672385918910476) (lf 125358554284229) (lf 125358554284229)) (node (lf 15369543845) (lf 6125057707475405668378) (lf 15369543845) (lf 15369543845)) (lf 8043483056850111528976)) (node (node (lf 11611185293) (lf 141303217422372) (lf 11611185293) (lf 11611185293)) (node (lf 131405532717199) (lf 9076842996352382992396) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 9076680879959936892964) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 6198817663272125448220))) (node (node (node (lf 918828892453732493) (lf 7527109338470707314718) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 100617327796375) (lf 137455329091700) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621101206) (lf 137449019981844) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204578889967) (lf 9076897060438632464434) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50031738724379) (lf 8855401035659521736776) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 1071947979906400264) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 9002704744784033169430) (lf 6376054863) (lf 6376054863)) (lf 3408225)) (node (node (lf 30239724216359) (lf 90170758299668) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 1125982379610128396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117024664621449384) (lf 1125991176642805786) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 7600833256674315042832)) (node (node (lf 3288702993) (lf 137450094862374) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 5682272792713718054926) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 1126027461198151716) (lf 136905641074869) (lf 136905641074869)) (lf 8043537106642709839900))) (node (node (node (lf 9346855575561) (lf 8043744273325080887326) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 5682236760618164142088) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 882796790993436692) (lf 14564368537) (lf 14564368537)) (node (lf 3482023) (lf 9076843027138708570180) (lf 3482023) (lf 3482023))) (node (node (lf 51129237069837) (lf 801729253485199368) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 9002893888271801679880) (lf 516153) (lf 516153)) (node (lf 778329) (lf 9076545764274534137878) (lf 778329) (lf 778329)) (lf 3506553)) (node (node (lf 57727112224777) (lf 882787994900373526) (lf 57727112224777) (lf 57727112224777)) (node (lf 13826097355) (lf 6567788564747913576460) (lf 13826097355) (lf 13826097355)) (node (lf 131956697825452) (lf 137452510724122) (lf 131956697825452) (lf 131956697825452)) (lf 7822320286348798918672)) (node (node (lf 3892740147) (lf 1157552660737228868) (lf 3892740147) (lf 3892740147)) (node (lf 119861130461395) (lf 909817294212071438) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672215) (lf 8560172046994641551398) (lf 140204444672215) (lf 140204444672215)) (lf 8043591149838238384156)))) (node (node (node (node (lf 1122313) (lf 8043699236229295472668) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 135253487526006) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771141) (lf 1071964472983715854) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812229816) (lf 137454926741542) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 7895990184446622285868) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 7231799291609604079624) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675210) (lf 1107993268392067092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490079) (lf 137455329689716) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550765582) (lf 945844441829752844) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 137454926495752) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 8560235088593331830806) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 5829873768000938803216)) (node (node (lf 483373) (lf 111061480194074) (lf 483373) (lf 483373)) (node (lf 14832738501) (lf 1044946173620453388) (lf 14832738501) (lf 14832738501)) (node (lf 16175145137) (lf 7231925407792333471780) (lf 16175145137) (lf 16175145137)) (lf 7527046284777389129752))) (node (node (node (lf 42334217707533) (lf 8043555122140730982430) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239992635415) (lf 1157559260223012968) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986667543) (lf 1126027459721756686) (lf 7986667543) (lf 7986667543)) (node (lf 1711438235534524476) (lf 137452510920754) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 13745439023113) (lf 9150548930943806783542) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 7231862342004387381256) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 137454523580436) (lf 16980353243) (lf 16980353243)) (node (lf 3457357) (lf 1108019664724607092) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 801729253887852558) (lf 1351717) (lf 1351717)) (node (lf 639048) (lf 882782497342128140) (lf 639048) (lf 639048)) (node (lf 62129453998121) (lf 8560027925209495666714) (lf 62129453998121) (lf 62129453998121)) (lf 6862900443329807499280)) (node (node (lf 3288719375) (lf 141304022728740) (lf 3288719375) (lf 3288719375)) (node (lf 5436465229) (lf 1126034056657403916) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 130855441039396) (lf 66528305913909) (lf 66528305913909)) (lf 7379409283991684235292))) (node (node (node (lf 43433863553039) (lf 8043618172535514284062) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802505322647) (lf 630578715964833800) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401625) (lf 1098962979258581012) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099733975230) (lf 1044946177378549828) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 49481915793435) (lf 88520082333708) (lf 49481915793435) (lf 49481915793435)) (node (lf 8523341871) (lf 7231925392399170682888) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 909817294748942358) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 3624255527) (lf 107762944606228) (lf 3624255527) (lf 3624255527)) (node (lf 119310502109321) (lf 7748326142271943819276) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980517093) (lf 909834887203684378) (lf 16980517093) (lf 16980517093)) (lf 9371720687753653223440)) (node (node (lf 11879702697) (lf 945853789087875122) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 8559964868217642598414) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618382004) (lf 9076897052742051069988) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7822194192156302082076))) (node (node (node (lf 82209907429036952849072140) (lf 9371927861033094037534) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 7748272096877392019464) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278171) (lf 130853024088084) (lf 51133398278171) (lf 51133398278171)) (node (lf 3408145) (lf 9076897070334237114436) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736230924) (lf 945844441561317384) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 1044946173352017928) (lf 466993) (lf 466993)) (node (lf 1056857) (lf 7748434234160559046678) (lf 1056857) (lf 1056857)) (lf 3416479)) (node (node (lf 92919941079177) (lf 945844442500841494) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 1071947980174835724) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 9076743924857162055706) (lf 140203907735727) (lf 140203907735727)) (lf 7896125277042280857616)) (node (node (lf 133603213615283) (lf 1107993271278157892) (lf 133603213615283) (lf 133603213615283)) (node (lf 1744981) (lf 9076536752677232869390) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 1126007670122774566) (lf 140204310192311) (lf 140204310192311)) (lf 7896026204447548293148)))) (node (node (node (node (lf 40134926082057) (lf 9298113862040845713436) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702591025317) (lf 16778870913) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 945866981952339982) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067229403) (lf 909834888814297138) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 47832447049751) (lf 7822338316140471222316) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 1071939183813246984) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869909) (lf 15973564436) (lf 6241869909) (lf 6241869909)) (node (lf 3359031) (lf 9076843034835289964626) (lf 3359031) (lf 3359031))) (node (node (lf 7010483411371519295630) (lf 1107962482066202636) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5100863557) (lf 639588114242846732) (lf 5100863557) (lf 5100863557)) (node (lf 16443580645) (lf 1071984264730181654) (lf 16443580645) (lf 16443580645)) (lf 6641530507245635469328)) (node (node (lf 4094009381) (lf 1098966830100152346) (lf 4094009381) (lf 4094009381)) (node (lf 1695823) (lf 137452510609420) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 9002812838871671652388) (lf 16443662547) (lf 16443662547)) (lf 9150395792063801491480))) (node (node (node (lf 41784394776589) (lf 6862999530218191224862) (lf 41784394776589) (lf 41784394776589)) (node (lf 65424633159703) (lf 137454523785320) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1126034056791621646) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599005) (lf 1126015367509590066) (lf 16980599005) (lf 16980599005))) (node (node (lf 84628054252200188107210760) (lf 8043699252721969889338) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 1071946880394756104) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 137455328985108) (lf 14832803997) (lf 14832803997)) (lf 3457359)) (node (node (lf 3489988645) (lf 111060204920846) (lf 3489988645) (lf 3489988645)) (node (lf 5436416069) (lf 1107962482066096140) (lf 5436416069) (lf 5436416069)) (node (lf 65977744687144) (lf 6567788572444494970906) (lf 65977744687144) (lf 65977744687144)) (lf 8043492064049366286352)) (node (node (lf 11142112670088899641358) (lf 111061815795750) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965261) (lf 801718802353127438) (lf 7583965261) (lf 7583965261)) (node (lf 68177573347380) (lf 8560235096289913225252) (lf 68177573347380) (lf 68177573347380)) (lf 7895918118056491204636))) (node (node (node (lf 42884040622095) (lf 9371783745845017919518) (lf 42884040622095) (lf 42884040622095)) (node (lf 9076626847213796245654) (lf 7748263089678137262088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 111061680554004) (lf 5973286937) (lf 5973286937)) (node (lf 1056893) (lf 137452511068228) (lf 1056893) (lf 1056893))) (node (node (lf 981886983952629915) (lf 725156514947497992) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 1071954576976265224) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 9002749780780306956310) (lf 14967070879) (lf 14967070879)) (lf 3441009)) (node (node (lf 1384489) (lf 127554154201108) (lf 1384489) (lf 1384489)) (node (lf 972891882211803272) (lf 7231862344203410636812) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16980517037) (lf 9002893898167406329882) (lf 16980517037) (lf 16980517037)) (lf 7822230214356251344912)) (node (node (lf 16174686381) (lf 137450900168754) (lf 16174686381) (lf 16174686381)) (node (lf 5772050515) (lf 909811796653850638) (lf 5772050515) (lf 5772050515)) (node (lf 2023543) (lf 909824992404193318) (lf 2023543) (lf 2023543)) (lf 6862972507520915324956))) (node (node (node (lf 6493974569610265067656) (lf 7822230227550390878248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622837) (lf 1125977981295116296) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 111062620192788) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522833) (lf 130855978221650) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489084556) (lf 1098966828892192776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564861) (lf 137452510576648) (lf 1564861) (lf 1564861)) (node (lf 1827033) (lf 7748515298953851863062) (lf 1827033) (lf 1827033)) (lf 3539325)) (node (node (lf 128104984289445) (lf 141303217307670) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249052440094493409292) (lf 909824990659362828) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139654084812974) (lf 137454926643226) (lf 139654084812974) (lf 139654084812974)) (lf 5829873772398985314328)) (node (node (lf 133053390684339) (lf 115462278226002) (lf 133053390684339) (lf 133053390684339)) (node (lf 64327672045651) (lf 1071947980309053454) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144050661371592886) (lf 1098989370893828134) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7600896313666168111132)))) (node (node (node (node (lf 39585103151113) (lf 9298140883638609985564) (lf 39585103151113) (lf 39585103151113)) (node (lf 1098981675520925874) (lf 141303217799250) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 1107996568537972750) (lf 1761367) (lf 1761367)) (node (lf 138005018534075) (lf 9002893911361545863218) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10671562903) (lf 7822239241346715402292) (lf 10671562903) (lf 10671562903)) (node (lf 4094124077) (lf 909811796251197448) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 1044950569250865172) (lf 6241820749) (lf 6241820749)) (node (lf 3440961) (lf 9076897078030818508882) (lf 3440961) (lf 3440961))) (node (node (lf 270367) (lf 137449759145996) (lf 270367) (lf 270367)) (node (lf 125908377247941) (lf 7231763265011608305676) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876165) (lf 1108016360284143638) (lf 1876165) (lf 1876165)) (lf 7526974222785304559632)) (node (node (lf 97318390243469) (lf 111061681578020) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967755) (lf 9076743917160580661260) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 7748515306650433257508) (lf 16577880243) (lf 16577880243)) (lf 7896125281440327368728))) (node (node (node (lf 94568470151309) (lf 7379517371482252951582) (lf 94568470151309) (lf 94568470151309)) (node (lf 135802102669491) (lf 16779165857) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568621101266) (lf 1044917583901540372) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2089087) (lf 1126027462137675826) (lf 2089087) (lf 2089087))) (node (node (lf 972878685320454280) (lf 9150566947541339553850) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 7231871349203642138632) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 7231817313704694988822) (lf 6376087639) (lf 6376087639)) (lf 3473751)) (node (node (lf 125355869667493) (lf 1107974028549603342) (lf 125355869667493) (lf 125355869667493)) (node (lf 7047159881) (lf 7748308127873434304524) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803241) (lf 8560036932408750424090) (lf 136905372803241) (lf 136905372803241)) (lf 6420241635954756255760)) (node (node (lf 1071961176731410598) (lf 1044926383820439590) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448525) (lf 1044913185855012878) (lf 14027448525) (lf 14027448525)) (node (lf 134706483601589) (lf 1126015366570065956) (lf 134706483601589) (lf 134706483601589)) (lf 9297870667660967264284))) (node (node (node (lf 113810124972175) (lf 7600977379558972555294) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655861) (lf 9076428662987640897544) (lf 3825655861) (lf 3825655861)) (node (lf 16711885015) (lf 1098968476816801812) (lf 16711885015) (lf 16711885015)) (node (lf 2105597) (lf 9076743947946906239044) (lf 2105597) (lf 2105597))) (node (node (lf 15944730714125) (lf 725164211529007112) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 909834885995724808) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 909818394260586518) (lf 17114587343) (lf 17114587343)) (lf 3539313)) (node (node (lf 57727112241189) (lf 725164212468531222) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 1071946880663191564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369609389) (lf 1044946174559977498) (lf 15369609389) (lf 15369609389)) (lf 7896044212248988041232)) (node (node (lf 8855234388183685070992) (lf 141300801765444) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 133605092925651) (lf 1125984578767634446) (lf 133605092925651) (lf 133605092925651)) (node (lf 65978684325942) (lf 9076599816266155704358) (lf 65978684325942) (lf 65978684325942)) (lf 7895990175650529263644))) (node (node (node (lf 29139004497941) (lf 7896107275837910876200) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124059) (lf 801715503818244104) (lf 4094124059) (lf 4094124059)) (node (lf 122610245066955) (lf 1098976173398310932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473689) (lf 130857454616680) (lf 3473689) (lf 3473689))) (node (node (lf 17044242358287) (lf 88520081440780) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105535) (lf 9076743914961557405704) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 9076680872263355498518) (lf 1810641) (lf 1810641)) (lf 3506559)) (node (node (lf 6789194545579406164104) (lf 738678859909857306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849541) (lf 9002812825677532119052) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 7231871364596804927524) (lf 1974385) (lf 1974385)) (lf 7895909108658213191704)) (node (node (lf 29140480991253) (lf 127556905869416) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 8560090969007209201678) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950812216) (lf 1071972171175837734) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8855274910680699322396))))) (node (node (node (node (node (lf 1237135) (lf 7822320292945868685340) (lf 1237135) (lf 1237135)) (node (lf 64325524299813) (lf 134153975898228) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704738771155) (lf 909834886398377998) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775456441) (lf 9003056034351061729318) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46181367611413) (lf 8855401018067335692328) (lf 46181367611413) (lf 46181367611413)) (node (lf 138001394393243) (lf 1098953083653881864) (lf 138001394393243) (lf 138001394393243)) (node (lf 120410684874907) (lf 1044942872669356052) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 135255903780982) (lf 3473693) (lf 3473693))) (node (node (lf 52231030431771) (lf 882794047046451212) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 1126027459319103496) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 1098989369820086294) (lf 1777825) (lf 1777825)) (lf 7526956208386795044880)) (node (node (lf 8560118009301034107016) (lf 801729254693158938) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758980237) (lf 9002893890470824935436) (lf 13758980237) (lf 13758980237)) (node (lf 16175194321) (lf 9002758795676143108132) (lf 16175194321) (lf 16175194321)) (lf 8043492068447412797464))) (node (node (node (lf 1155085) (lf 8043537107742221467678) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 130857454280808) (lf 31339772796951) (lf 31339772796951)) (node (lf 7986667603) (lf 1126015365093670926) (lf 7986667603) (lf 7986667603)) (node (lf 1144052310303523002) (lf 130855441154098) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 14429905047) (lf 9298113875234985246772) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 9076491713382424199176) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 130857453813780) (lf 8389369885) (lf 8389369885)) (node (lf 3424585) (lf 137454927282280) (lf 3424585) (lf 3424585))) (node (node (lf 1319069) (lf 738678859104550926) (lf 1319069) (lf 1319069)) (node (lf 125358554316997) (lf 1125977981563551756) (lf 125358554316997) (lf 125358554316997)) (node (lf 1908841) (lf 7231862351899992031258) (lf 1908841) (lf 1908841)) (lf 9150287701274697891856)) (node (node (lf 12684992653) (lf 1098968479837356068) (lf 12684992653) (lf 12684992653)) (node (lf 1071978771065200842) (lf 1126027459587538956) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007157) (lf 1126007669988556836) (lf 2007157) (lf 2007157)) (lf 6346391615862070296604))) (node (node (node (lf 1171471) (lf 7600896314765679738910) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 137455463571574) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 738675003700232212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204578824415) (lf 1126034059207540786) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 50031738740763) (lf 9150548940839411433544) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 9002758780282980319240) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 9076491721079005593622) (lf 8523604055) (lf 8523604055)) (lf 3440993)) (node (node (lf 29689901285415) (lf 91270269943828) (lf 29689901285415) (lf 29689901285415)) (node (lf 128107132035269) (lf 6567734521552385032204) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992018976014504) (lf 909824991598886938) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 7822194185559232315408)) (node (node (lf 3288670225) (lf 141304022745126) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 6051207674188580175886) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461525) (lf 1099009161968910372) (lf 139104664461525) (lf 139104664461525)) (lf 6862963500321660567580))) (node (node (node (lf 26939175854089) (lf 8855419026968287068190) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 6567680476157833232392) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 111061814788116) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 1126027463345635396) (lf 3514795) (lf 3514795))) (node (node (lf 33537050976269) (lf 882794046778015752) (lf 33537050976269) (lf 33537050976269)) (node (lf 516145) (lf 9076680864566774104072) (lf 516145) (lf 516145)) (node (lf 778321) (lf 1125991176374370326) (lf 778321) (lf 778321)) (lf 3539321)) (node (node (lf 89464347826477860678565896) (lf 882794047717539862) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14631403723) (lf 7231871351402665394188) (lf 14631403723) (lf 14631403723)) (node (lf 138554572898476) (lf 8560235090792355086362) (lf 138554572898476) (lf 138554572898476)) (lf 7896107262643771342864)) (node (node (lf 3892756531) (lf 141303217684548) (lf 3892756531) (lf 3892756531)) (node (lf 133055269994707) (lf 7748371179367729233934) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672183) (lf 1071964474594328614) (lf 140204444672183) (lf 140204444672183)) (lf 9150395794262824747036)))) (node (node (node (node (lf 22541666230281) (lf 8043708243428550230044) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915996995749) (lf 141303754604662) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206597) (lf 9002893891570336563214) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445854497302006923448) (lf 9076897053841562697766) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 30238650343447) (lf 8043618180232095678508) (lf 30238650343447) (lf 30238650343447)) (node (lf 855787295844221082) (lf 909809597227909128) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8191345281055680184474) (lf 137452107366420) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522857) (lf 137455463907446) (lf 3522857) (lf 3522857))) (node (node (lf 87421577519247) (lf 1157540562351046668) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105521) (lf 9076897037348888281096) (lf 2105521) (lf 2105521)) (node (lf 1990885) (lf 1071972170102095894) (lf 1990885) (lf 1990885)) (lf 6198808649475800924176)) (node (node (lf 483375) (lf 945844442769276954) (lf 483375) (lf 483375)) (node (lf 121509793800333) (lf 130855440842764) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464106941382832) (lf 909824992269975588) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 7895981166252251250712))) (node (node (node (lf 42334217805837) (lf 6862972508620426952734) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 1157560359734657128) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 1108016359747272718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711438235534327868) (lf 8560235103986494619698) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 31337759285257) (lf 9150666024534118629430) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107381) (lf 909817293809418248) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 134156391448596) (lf 14832853149) (lf 14832853149)) (node (lf 3490125) (lf 137455329984628) (lf 3490125) (lf 3490125))) (node (node (lf 29140078370853) (lf 882794047180668942) (lf 29140078370853) (lf 29140078370853)) (node (lf 704584) (lf 945832893064839180) (lf 704584) (lf 704584)) (node (lf 66527500509225) (lf 9002749782979330211866) (lf 66527500509225) (lf 66527500509225)) (lf 7379409277394614468624)) (node (node (lf 4228243495) (lf 801732003941990438) (lf 4228243495) (lf 4228243495)) (node (lf 5436465225) (lf 1126035156169048076) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 1098989370759610404) (lf 68727329169461) (lf 68727329169461)) (lf 7526983236581629083676))) (node (node (node (lf 43433863667727) (lf 8855274911780210950174) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 5534653800828964536328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1107970178647539732) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099197104318) (lf 130855441301572) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 49481915809819) (lf 13557309569) (lf 49481915809819) (lf 49481915809819)) (node (lf 8523341855) (lf 909824990390927368) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 7748371183765775745046) (lf 14967070935) (lf 14967070935)) (lf 3539297)) (node (node (lf 100617059377319) (lf 13557309460) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 1071941383104970764) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175112397) (lf 7748515301152875118618) (lf 16175112397) (lf 16175112397)) (lf 7379481334988652527632)) (node (node (lf 16174686383) (lf 1157540564901183538) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 6051225688587089690638) (lf 1728595) (lf 1728595)) (node (lf 9150688575524852891828) (lf 1126034058268016676) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043555121041219354652))) (node (node (node (lf 82209907429036952849072136) (lf 7379472340983537303592) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 8559928836122088685576) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905947) (lf 1098969576328445972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440913) (lf 1126034060415500356) (lf 3440913) (lf 3440913))) (node (node (lf 103914386186381) (lf 1044923633363648520) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056825) (lf 130855440809992) (lf 1056825) (lf 1056825)) (node (lf 1056849) (lf 9002812831175090257942) (lf 1056849) (lf 1056849)) (lf 3441021)) (node (node (lf 128104447402149) (lf 1044923634303172630) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132458639373) (lf 9002758782482003574796) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507191861423) (lf 9003056027753991962650) (lf 132507191861423) (lf 132507191861423)) (lf 9150503874056812068880)) (node (node (lf 102266796671155) (lf 1157560357318737988) (lf 102266796671155) (lf 102266796671155)) (node (lf 48933972369477) (lf 1125990076325855246) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144050661371822294) (lf 945866983562952742) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 8043600157037493141532)))) (node (node (node (node (lf 21991843299337) (lf 8043744272225569259548) (lf 21991843299337) (lf 21991843299337)) (node (lf 134702859460773) (lf 17249026250) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098997070630109380) (lf 1044946173754671118) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139105067229371) (lf 7748515314347014651954) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 47281013456919) (lf 7379517380278345973806) (lf 47281013456919) (lf 47281013456919)) (node (lf 1126003273486450842) (lf 6051225685288554807304) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241869901) (lf 134153975529492) (lf 6241869901) (lf 6241869901)) (node (lf 3391803) (lf 1126027464285159506) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627843104910) (lf 1107974028415385612) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5637734469) (lf 5682236762817187397644) (lf 5637734469) (lf 5637734469)) (node (lf 15638241477) (lf 9003056025554968707094) (lf 15638241477) (lf 15638241477)) (lf 6715317483540607893520)) (node (node (lf 3020201997) (lf 1107974029354909722) (lf 3020201997) (lf 3020201997)) (node (lf 5436465167) (lf 8560235083095773691916) (lf 5436465167) (lf 5436465167)) (node (lf 16443662515) (lf 9076599815166644076580) (lf 16443662515) (lf 16443662515)) (lf 9297969744653746339864))) (node (node (node (lf 41784394874893) (lf 7822230222052832739358) (lf 41784394874893) (lf 41784394874893)) (node (lf 93694038668630720082395158) (lf 141304023285864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068499) (lf 1126035156303265806) (lf 135804653068499) (lf 135804653068499)) (node (lf 16980598973) (lf 1071984266609229874) (lf 16980598973) (lf 16980598973))) (node (node (lf 84628054252200188107194376) (lf 8043708259921224646714) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 9002749773083725561864) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 137455463219220) (lf 16980353229) (lf 16980353229)) (lf 3391829)) (node (node (lf 3490021413) (lf 945844441963970574) (lf 3490021413) (lf 3490021413)) (node (lf 5973286981) (lf 137448348876812) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 7231871359099246788634) (lf 136904835899561) (lf 136904835899561)) (lf 7379454313390888255504)) (node (node (lf 131404458746023) (lf 111061815533606) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448785) (lf 882783596853755918) (lf 5436448785) (lf 5436448785)) (node (lf 136905641320629) (lf 1071972171041620004) (lf 136905641320629) (lf 136905641320629)) (lf 8043492070646436053020))) (node (node (node (lf 42884040736783) (lf 7600959365160463040542) (lf 42884040736783) (lf 42884040736783)) (node (lf 9076653869361651826838) (lf 8559919828922833928200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 945846087204503572) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 8560235113882099269700) (lf 1056889) (lf 1056889))) (node (node (lf 119859250954395) (lf 725157614459142152) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325179) (lf 9002812823478508863496) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 9076536757075279380502) (lf 14967038159) (lf 14967038159)) (lf 3457393)) (node (node (lf 26940786663461) (lf 134151224066068) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249731208) (lf 909817294077853708) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16174915757) (lf 9076680874462378754074) (lf 16174915757) (lf 16174915757)) (lf 7379517363785671557136)) (node (node (lf 11879653521) (lf 141304022843442) (lf 11879653521) (lf 11879653521)) (node (lf 6040485971) (lf 7748326143371455447054) (lf 6040485971) (lf 6040485971)) (node (lf 66528440148023) (lf 7748434242956652068902) (lf 66528440148023) (lf 66528440148023)) (lf 7527055294175667142684))) (node (node (node (lf 7674566190327676371080) (lf 8043618178033072422952) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 675614712372822024) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 945853783786012692) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375385) (lf 1098993771356258386) (lf 3375385) (lf 3375385))) (node (node (lf 990895282853224602) (lf 1107974028146950152) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564857) (lf 8560235080896750436360) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 8560172038198548529174) (lf 2105567) (lf 2105567)) (lf 3359103)) (node (node (lf 128105521160357) (lf 1098966829831716886) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082885) (lf 7748434228663000907788) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436039342) (lf 1126034057596928026) (lf 131957436039342) (lf 131957436039342)) (lf 6346382606463792283672)) (node (node (lf 133053390700723) (lf 141301338685522) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327135158341) (lf 7231925395697705566222) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050111280234678) (lf 1107996570148585510) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 7822257242551085383708)))) (node (node (node (node (lf 11342585993) (lf 9371927859933582409756) (lf 11342585993) (lf 11342585993)) (node (lf 1098979476296319140) (lf 1098993768604794962) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973401683) (lf 137452510625806) (lf 5973401683) (lf 5973401683)) (node (lf 1144052860663513306) (lf 9076680887656518287410) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12282175639) (lf 7822257255745224917044) (lf 12282175639) (lf 12282175639)) (node (lf 4094124061) (lf 7748326140072920563720) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 130855977238548) (lf 8389369941) (lf 8389369941)) (node (lf 3473729) (lf 1126034061355024466) (lf 3473729) (lf 3473729))) (node (node (lf 270365) (lf 88520215658510) (lf 270365) (lf 270365)) (node (lf 1026937276964864197) (lf 7748272099076415275020) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1876133) (lf 137454926610454) (lf 1876133) (lf 1876133)) (lf 7600761199080276983824)) (node (node (lf 11879686309) (lf 141300801503268) (lf 11879686309) (lf 11879686309)) (node (lf 114912858300559) (lf 1126015364959453196) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315731) (lf 8560172045895129923620) (lf 16846315731) (lf 16846315731)) (lf 7896134288639582126104))) (node (node (node (lf 112160656195725) (lf 7896026205547059920926) (lf 112160656195725) (lf 112160656195725)) (node (lf 135802102669479) (lf 17249026286) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917878962176150) (lf 130851950215188) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14093889002893308837950) (lf 1099009162908434482) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1269787) (lf 9298140900131284402234) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 909818393321062408) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 909811797190721558) (lf 6376087631) (lf 6376087631)) (lf 3391835)) (node (node (lf 125356406538405) (lf 137449759162382) (lf 125356406538405) (lf 125356406538405)) (node (lf 5973286921) (lf 8559964867118130970636) (lf 5973286921) (lf 5973286921)) (node (lf 132506789159081) (lf 1071947981114359834) (lf 132506789159081) (lf 132506789159081)) (lf 6715389541134645952528)) (node (node (lf 1071961176731410574) (lf 1157552658723962918) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448521) (lf 130851413327886) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 1071984265669705764) (lf 139104933028053) (lf 139104933028053)) (lf 9371657643955939688476))) (node (node (node (lf 13892837519) (lf 7896125284738862252062) (lf 13892837519) (lf 13892837519)) (node (lf 3825655833) (lf 1125976881783472136) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 1107975676205760532) (lf 14564384921) (lf 14564384921)) (node (lf 2105593) (lf 1126015368717549636) (lf 2105593) (lf 2105593))) (node (node (lf 33537051025429) (lf 738678858701897736) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 7748515291257270468616) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 7748380190965030502422) (lf 14966972575) (lf 14966972575)) (lf 3408249)) (node (node (lf 57727649128487) (lf 738678859641421846) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416455883) (lf 9002749775282748817420) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980222125) (lf 130855440957466) (lf 16980222125) (lf 16980222125)) (lf 8043618164838932889616)) (node (node (lf 1466419) (lf 945863684692525124) (lf 1466419) (lf 1466419)) (node (lf 133605361361107) (lf 6125057700878335901710) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204444672243) (lf 1125997774517977126) (lf 140204444672243) (lf 140204444672243)) (lf 8043564128240474112028))) (node (node (node (lf 46731190542357) (lf 8043681228427855724584) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341787) (lf 882780298318872584) (lf 4228341787) (lf 4228341787)) (node (lf 138003676356819) (lf 1107983372787269652) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490073) (lf 1099005865984163944) (lf 3490073) (lf 3490073))) (node (node (lf 34636696870935) (lf 725162012774154252) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548473) (lf 1126015364691017736) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 1126007669049032726) (lf 2105565) (lf 2105565)) (lf 3539327)) (node (node (lf 8560118009301034123428) (lf 747682203089248282) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980293) (lf 9076599801972504543244) (lf 13758980293) (lf 13758980293)) (node (lf 1657395039200477232) (lf 909818395200110628) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 8043483061248158040088)) (node (node (lf 64324987412517) (lf 141302815080552) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 1071954577378918414) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 9002956955159259398182) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9150422815860589019164))))))
set_option maxRecDepth 524288 in
private def p26312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b862308ef2843709c410d407b825601ea03bc12b00ed01d6095807480f304ac03c40f5824e03d208cc1250231163e330858e817b04a405e40bb825202ea308c65f0c21194632d86508c1f197c307460d8cbe1832305c65f0c15182632f8608822f049408b464f8cb6193a326c65b0c9918ee32e863a83b704ac0ed46a385e613c437086a28d331a6417946a585e61a943514f5380e60102789c10f01b119d633a8f129ea3283c21389f69d6b197c32d850509ee3ad279ac65d0cb63cd27a7c65d0cb6122c2cc861e9e9b08940a64f4b8a32088a75ac59d1d6a17c2524c5fb0bb928ee2438368945f197432d84850c3d22264448a3a943701340278732919323245244887945e109c50d487d8cbe221c43e4a25861e0c140d483870ac123262138a249113109c50e48878cbe221c464888892eb13dc28284450cbe28a44f3833912ea21f644388c70a5621f24baca3b085a25d2443c661110d23162148330910f221c46488c49e9310b419848898a5222223a8c7510ed6013c398476390621d8a4cfc0fd00ad254627f850508360c2c18282230cbe25444ff8a0f13ba267c505820907fe17ec4524f47823e01fc13280b68b8f00440e280291e3d0f362dc85c70a210d66269865083b70f340ed807886af0d5c2818358878b0f14255850c8b0319642c04f458cba09d42e0860c81f3049c07c4f438622082c0d44f41855a18ba788c5171e213cfe28e83229e7b14741934f3b88b6135c1df850c9e73048c01584a501d93cde08f82a9005203b2338c26708ae13c433880b29e6b16643104f338a3a0c92798c381007d3cbe03f84a10d0519ce36686729e5b07241dd806c9e570f6c0694f178b22230628a851090ab129c78b86310de61a263668688903f164428848038a3614423dfc5210a211d363a6881f1006031c3df474d8e9a215406188c09d8b197432d862290db198432e87d38a36158a2c1cec50b051d3606280c110d91ca63e98729005e1d323e9c02b005a1f4a794c52506493c9e131811f08ae01f40594f258242129c03e8f169e1b197c32d82471e191a0e09086828d3b0bcc05a869d0cf71b8c33d4f2388261732790c69d05e53c7e09080b700e21be633d86e30cdd1a5637c86949e3b1b9433fc6cd0cfd3c6e330865b037215d278bc2ad01d90a9e2d582a68ba73c5c2e9834113c93c6627886718cf61b8c36346658cca19c2341c0b70d0603b278bc33b0ba53c56291813e9e27198432f85090a0a0d542a14f11869e0c8a33ac6610cbe05c42a246698cd219d2787c5190cc2197c0b785448d071a0c37686788daf199436b48e986160c1411145d391d20ce447845cd8ba6143c2e64f0d8b3a17c2785c5130a853c26004830f061600040c2468f8cd21a3a783c1c90776160a153c2a70c613c1615684a70c0218c436f86eb8dda1baa781c51b1e0316542884eff8272088a340c6690d0114b62cf852c9dfb168414681f69df70a34068452d8cba196c30f84890a593be6116814c9def001c0dd4ef5841204da3e8c53d0c210aae15582a1053a1f42155c7c705562002779c3c51de503de09380f68d9713c436584029dd33ba4265485790ae123a779c31b06a93bc6230841491370efc2688eed113614341af8eef88c20c9a484c90712120c42776c4a909560c9a34dc69b05e5226e1df83a890af0f941f3859f092520c642b804d009620c242bc8570092226a774cee905e53bae2ce81f48dc319a4367424f829e093a331c6630dc11b2e36286b78dda1ada333c6670d9613c2357c2ab0946066c1ba86910d9a1aba774c6990def1be437b4ee786be123a772c517064926b62d081f69207150430849019206240418849ab935626b41884ee38b32144210dc139056e086a770c6890336199c3484edf8a26144276ec31b06b9252634482f30cce1a824a3c94712920c4276dc6490ae93b662d08510822b049416a81148c8719142fb44cb8ca6132c3214ed78dda1a0a762c2f30dae1b6434f4ec38a461442458c59d0a211ace37c86b28a5b050c330865b061e0bf4458852d0b4215cc2ba839503760e94288851d0a2627744ff89d386720cb2464c6610cbe2322296c8b10cc2197c32d852d0b3215cc2f789cf872a1074198452d8cba196c18282fd0a5a143c762452d9162198432d857305fa197432d83050a5a3b0a457c6610cbe150c2a5c333065914b61ca89cf02860bf418582510cc2197c457848506be14b419683330a96150c517454b86660ce419189ee8a5b08bc330865f02960cc41968155084e0ccc296854b143522be17e865d0cb613fc27b83051dae123a296c6610cbe14b429788ae919314b429788c8939f197432d830505fa274c4e78ed78b3e3b124e9c9d311623b4c76ac6610cb615ca769c3951da3109c1984ec3851e188a458c65d0cb60c1417e88b10c46187c2d0828e916311ac7618ed1116228744f3851b147227461fb83d6916322c44e84ed1916214744e8c5110b422742767c5a11d9b14742884ec98cc219747654ec781ba0332458cec31d8e164c2cc8a1d14723b240a181df05fa0c2c128846b0cbe19740f188b107ad3b2e1bf85609d9308bc51d4ec783be197432d830505fa3b1614786209d8712145014ec182ba052a458c5ad0b5e22c275fc0dd01153af611781e69d7707fc0f24eb98502079a75bc0dd006d3ad62f78249087d) (q (ReplayFast.packedGroup 6 0xed432f865d0cb60c1417e8291051e166430f85ef08d6122420e83d913ed21be27f886f0a5b0ed443c8f0d1d6a14b44dc4879876a272a437c30b0356197c32d89d71e1a16744e3886d9e9a17c22e9c591100513fe1da84ff142e149c2e989f70b3e23a4288851b12a11bee11281f903e5174e1da89dd076a198432e8315062e0dac1fb85610a36282a27fc3b5142e196c32e84ff0c42167c762846b13ee3d441ec44ff8cc2197428e856303260c2c0d5827903210ed6437886d10f2174c43e83b5137e13fa282c6fb0afd0ed6437886d10f2174c43e84ff076a26941ca8339110e0cc227fc5050a120d4c76a84ff067228a227fced50b4e141427f84f7147e2694208843d143a2224461487d8616231c43c886f1e1a21f41da89bf1daa23224dfc3950659232618588c71e1a21f451f48c78cc2196c18782fd037a06ec1d2857290fb0c1417e887c91870fdc461487d9e6a3d3c14745d390de198432e830f060a174c464850f10fa159c0d488e306ce0e5432e865b060a0bf44f989a50c42122c4f0828f1d6a3b444f7487d8ba62324287886f0cba196c4f9861f06be3b544f345d390da21bc43c89e50a0a14241a9830b0cc2197c32d84f7061e0bf447489e713e615cc1d289a50b3206ec4f0843d13de109c2fd887d118e05b42e949a58b3e28ba464c6610cba28942b1486d8cc2197432d89a50a3621b42b08387137e27ac2ca8591147e15cc1ca88c9066127ae32e86610a3615841c3886d061e0c1447481a8937f0c3c1828ec30351269643789eb0cc2196c51c8573072a21e44e98a2c92eb0dac18a4911801206f2478c18b026523a628f8510910b1bac361488183d2050237dc6d70df50ed64f98339146d0c2e18583b514050c2e1da86610cba0c3c182886f10f20c2c442851f11c606a4440856691c70e1c1b2488590f221bc1da86610cba1584440c36b13ce3ea4514487990de198432f865d0a12141418783050a26150c2b185610a8a0d541c3817903510c2e27b8509076a0eac4378f09061521be28e8ec8861714142848353061613dc1da83ab0012001c00085d310de269428f85110a0a14241a989750b3228fa437c3b5061e0c14096888110f20e1c0d48911032e21ba185c4f70a120ed41d586610cba0dac2b0851f0a3a0c2c0048001134a220644088f102ba238a440c15b02ca26fa1dac6610cb615d2185c5050a120d4c330865d06d6159c32f830f060a0e942b0851f0a3606a418583b500e6174c4748883110a21cc2d58a38876b009c282850906a6011c1da80010ba50c2e187830b02ff061c002817e876b198432e8881110a1cdc1da84a31e0e0dcc355866c9fc715c43284fe184de183a7efc4a909253f762cf848907d13f6e199854692e325c44b783109fb310ac04c4fd78dd61a6a7eac42b07a93f4e117814a9fa308d40a54fcf883a3f361f683e69f9712247cf4fc9872a0cc27e3c301060e08727e2c23103cd3f0e15b81cb0621243e487890d062126464c8898f06213b6e0db8eda9f8317ec29a45c98b2617243124fbf82aa05227dec3f718dd3eee117814b02aa3e7409f4fb997ee0cec5334fb7884e0cba7dac21303e508560bb82151e293ece1a78ee49f6308c475c4faf8c4a188416e83589f5b125418c425984de183212ac25905ee09527d5c2811d793ea619c831488470cdc211832e9f4f08d421685dc9f4b05840a54fa387da0c620bdc17b0c1911fe23a847f0a193e8620583e69f3f167c1f54f9d83f2078a7cdc333063d03c6069812701e21432460c59311813e661188f7e9f2f056c0994f9583623e4e11a814c9f231a341794f8f8b423e027c6c1b1029908a611982290d453e2e35a86c69f130fb41934f878a2e3b941918459096214327c2c45d0c193e0e23583d89f03145c2884f7f83fe078a7bec33307da0c927bdc1f904f207c27b8c3331ee20c927bcc339065d0b262ee85d90ca60b247bbc6fd0c813dd61a0832e9ee70c8c199832e813302b404c4f7187da0f52145c28705153dbe10081e29edb14940a04f6b878e01e2145c28b06213da630985109ecf0e3c1934f6585b604627b1c1f903c9021605680849ec307e42e74da386760cba629c3f707f6314a62ecda307f231727afc16502653d760aa81329eb70fec1ea4f59835615f42bb4f5787f20f5201ac065006909161228efc9eab164c3df4f4787ee0f5237ec6670df93d0e35283f109e13d0629283269e5f168414681f49d87164c7614f2d8c7a1762782c57f12071b5c3634855856e3d0a2e3c3b90b8d19c609086708fa3047c42a46ed8caa3c12371c4531e5d1b662298f468d9f19547a042a78cae0a9a366c65f0fa1093e135824e8d93197c48146018cae18022ffc6570bfd03ae08f80ea81db047c076463f8ca618fa320c6530c8117f632b85fc8c5b19543164071824601c2036c12300d902de09080b68167048405940b1824202c205ac121016918c632a86308c571954315462f8caa18ba2bfc6590afd1b0636686c08d531b34354468d8d9a1a3235ac6d90d691ab636c86ac8d271b6434946bb8dc61aea35cc6e30d711a9e37186a68d7f1bb435f46ab8dda1aaa34bc6ed0d2d13c636784f08d8f1b2427846c58d8e13c2361c6c509e11a8636184f085e71a84179469f8d3e0bca037c12300dd043608e810c86b3196c1ac4f0782463cb2779c6591e0d) (ReplayFast.packedGroup 6 0x3c160e483bb1e0941561c38366a0a7049409380d51331414624c8470a09f05e409e504d8a2a180c2a1504b8a2a180c2a2503d824e04940948775089a115c3da840f0f753c1e34086692079221e2668886820f041c1dd81c90d460bcc07080e50ce619fc78380fd0165041e0e4810690d3072422b8267055a412c083c107020a040417986730cfe21a2825c2ad094e0eec0e4845704ce1a8c278810301fe19a478380dd0ce14126092884d024e0b3c163874d0bce22aa823c67f0ce6115481f50418a0e04941328261104e20e42e282768bcb141c18481250dfe1bd431f85d50c1a169c2df9040881f141c27c830905f61794307840f0c1941162f3874ca0870494060812b0e6a0a7c28383091e8a183c12c8f9110d6149c2d386310de21b5c77945e78a0e13e418482fb0bce183c2078258a08318c4435503f80220ee481ec0b701ba01c281dc00d06b540e62e288108d771b1435d842ea06f04ac092872d0392213a81ac125024e214406187fe900304940938800a06704ac092872d07760ec4427856b108d3fd6092812702521de4061878290d33c1c06e80b29037206c06088689f230304253886a8f0f049409381290f0e03043bf4853811e097c7c8810c9003200442941f1848e16740f9859d048e19140f885f10c8609d422e85110b863d2c30842bb8b3a07da0f8c2851fea0aec0f8503184d2095a62ec4271eb5314e041831893c3314c62e44af895e2782091c1970265047e08f8123006102f61398465017940be08f811d031a0322207c8c10c9900ee01d84b883a709d42e2861080f7074c03d440d881a103c14c502d86fe0d9a815c2bf2053072c0d450278b32189a812c367077a0da2811c5930c661892810c63b056a083c0fa501f8782163a80ec59511d1406e10985970ba10d8e1c08362946f0b440a08a371e2927fe1de859f1186167c7cf89ff07d13b962028ee4a0330fe41eb50178e8213441b3478b8256049c01f473b8e7600443c550158c8a15ca809c2131e2940461fc8954922304ac092830d05f62444030443d887a02a2807c427085225e2806c125024e0c0c17d879ea01710a47ad5009866605542a450078a0e04ac285812906a63ff4012500586762372801c12b024e00f2800c8db02b6257a7ffc59b0a213ff6184830d02fd3fee2cb81f29ff304ac0948155001e009446a4ff780fe0c5a7fac5a1050a18827f9c343062d20760d28140899f12a4267881c8df3034425780f889c315142a3846704ea16dc306859d0439111e1338457016a1be40374443888e13d422142db84d607340a78184822f099c2fe411589c20462052c5a3014a07dc08a82d5022e10e47f940a58b460b6c05281171fe713541f541a18346067c14b419d833a068414b4ff1874a0d927f7c42907a901d603a81691fdb074c09e4feb87863fa626883aa9fcf0e1c0d280409fcb149409f4fe386760cb27e1c16f0a3209d409f4f8788ce118c79442dd89ba0b743264f518a4a3d041b3832308c2134425483bf05310f1626783c49e9f164430744b9897203e27a6c4b501f13cee0a0827102793cd622c84449e370f242c74f0f86763862786c13d056e04fa785c16f02793c2619d83149dab13747f14ec9815a0072762c4d109ae0faa75ac339062d28fe2428f9e8f93186c3e443c588b60f1251cc26f1fc218442f18802946f09ac51740a585b6029426d8118945f07441588296945b0ffc18b4a2982de1522512c00511b528764a080dd12b9285e1b583188f3f0a44068478582560494094879f0e16012c3c24a0f8b460f9a505c5630aca0aec501c4b70c75073e1e0856f039e163a4ffc45913ef135c14c49f38c8a17ba2fac2490bea27be30d81f693d716840fa45d7865e175c0a549e78b4207ca4f2c22d029501ce0398f53007e278615e80f693bb09bc12c86110bc63b7a4ebc5e904b11b2621d859b07cd09de13b86c884bb0b0412e869a9397129c4e3c6eb0c5d1f2626c82dd0bda19323a0c37f06c91c6e38d802b005e1d0238dc7c9005a1c6a4dfc1610a6914e629c85109373154428849a5890a0d9a4a8c391064523262c288c705c215ca463c5850aed230e25584b107d122be021803f03a601e2453c5850ac90bf617e8fc291370bf47c340f185fa03c223fc2fd08fd0a2e17e828a878b0bf41e2485585fa3cea286c2fd10a90c4617e889a85330bf4286429785fa0c42110c29705ea0a6210fc22105fe087a3f4c36b072a0d9232fc65f10d51e5e453879700fe1fa2400c0c3100122260aa813e910f0b3c320487d8f6a023c3be486f901a218406088b4905b122406948298f4e20b40628828903b0f6c247467582c20522330c22d03c5197e45f80c11039197633186c48cb70fdc18b452d86d611ac1b04509890e0d9a27bc84b1076024c3c143b587020d92185c5250a42088a182c5d50c7d0bf627b83b5142e0bf418289cb0b42200c47485110a3a2542182c3b509ee283c18581ab14063b5418289b909ff08bc0a644f7876a285c79a865b0a590c3e0ae8148860b0ed428484f7074e3c6c1d442fd85fa0ccc330865f1e150bf6185830f0cea13fc17e83050cc2197428e85630ac20e440d48f0f10dd21e6104813489ff0ed427f89fe8ceb13fc33a83b513fd19d6185830f05fa144c33a886f837a3b541ca88ae89ff13fc1da886f0cb63cd450b465b83be))) (q (q (ReplayFast.packedGroup 6 0xc2409581250236049c17d8129109a1e643af80df0336086c177881b0cae115c071851b204641ac3a682cf099a041c45d85bb0a4e01b445b81cf1132174c28881c10092165c34f88530d261fac0da814304a101b608d9053024a2134095875f02521e64177881b0cae115c10d80df024e038c28d902320d61d341678107117613340cd83b1009601b40e2888f0aaa197c25386670de618c2036c69f0d461994072806c81c704a43cc82ef1036115c32b821b01be04ac3af8125109a414c08d81270606140407188bb10d207241dd8107117e0b3c08180ff05960b1c31d874d088e22643f58613001a003c0088877116614e416d40e3824a213482984f9024e142c18682fb01c60b3c165874d113215b42c785c78c9e19440e9c5991dbd038e094879905de206c22b86570436066c06f812b0ebe046c093850b061a16ec293858f03a61a9407186f5111e00a448980450aa6197c253863083a704a43cc82ef1036115c32b819b01be04ac3af8125109a414c08d8127038a0704447889903a6155c2b6865f116a1d342538631076e133444245bb8cae1bb430088bf0dce155435281c5111d0bbe10d819b01be04ac3af81290f32414c28383090236412417788d10c22149c2c188bb0d9a14ec43b8025001e23d2177d0532092086c0cd80df02561d7c0948799024a213408d81270a36408c835874d0ca60bbc45d81c9020e1a9427484530dea22e431885bf117d0bbe28d902320bd086e0cd80df02561d7c0948799024a2134829811b024e0bbc12f826704c21fac40d88a10bce1d34266821b0b82171432f88b9094e114c03f86310fa21bcc014802b0cce223c43783bb0aae22ea10dc1290f32099c40d825f0fd6141c4ee419b82521e6428385a70336097c13387eb13ba206a0cdc3030a02169c0cd88bf0c7604a43cc8507043601fc45c841b082a13b628e82a58b3e144210dc12b0ebe0a9444781c501be04a43cc90530236086c27684e908ae3cdc40d868920920bca10dc3030a02169c0cd88bf0c7604ac3af82a5111e00a40e281290f32414c2838125024e142c2e388b3043613ac25284a11e3e21bc45c800d001e0c6c43b835d0822167c29c421b82561d7c0948799054a223c2e388b3005207142d380df024a2134829850702363cdc34186850d12003c33d8877016609dc07f881b0cae0bca0cdc21b103616a445c85ab114204a43cc82670b7604ac3af82a5111e00a40e285a701be414c283830906061404111841b025a0c6c0cd88b3208e1a4210dc5a702561d7c152888f038a086c45d865501be04a43cc90530a0e0c2408d861120921b3429d88771166099482382f28b77169c095875f054a223c0e2821b117600a409487990a0e0c2409388b5008a16ec40d86110d9a14ec7fc88768b7704ac3af83b7054a223c01481c50b4e141c18483030a0216ac2d488a11172088c20d812d06261aba152c5a702561d7c28383090606074c32f80e3038e072443b88bb0d9a206c2d58eff1141038e0e9865f094e04ac3af821b1176155c45a83b70056038c095875f03a6197c10d88bb0aae22d401580df02521e642838309060614043438f391e4a01fc450821d117210542d189b88437129c32a80df02561d7c0948799024a213482985070612046c09388690776206c30890490a4e3bcc36d86dd0dae19cc352906704be21dc3f582770bce22cc3a68455099a1b1a0e9c0df02561d7c0948799060614042aa855f0c76156c45d88b5005612940e9868701da086c03e88a084370c241818ed90439074e095875f0776038e356837281bf414c095875f02521e6418483030a020c3417482eb0552038c15280df055a223c45088bf0aaa22ec0e9800d001e00442dd88771166169c09c821b0c76061c2d0853883a704ac3af83bb02521e6428380711e3e19cc22984570db622e440d85810a4e074a2ddc88f114204ac3af81290f320c24186800d001e004443b88b30272061c09885390b76269a837c631076e22122c1c1c90776160a836c12702561c943fd9053038a07243e785551031252e09481270efe165c2dc85bb10221f94040894aa0d713e417d881f0c99240e1dd89031de541a61db802b0d571b0c355837291f3049482990230f5218ac0618ff50b7e212403f895a8c57414c3d48ff52046169c0928127117a1d3431585bf0b821fdc41387e08c57049409387ab059e130c400849911f218aa3d4d0230b4e414c0928127018a031c45e874d09820b143d487bd054218b447cc6e910cf1bdc32047a9824a04a409387750b7e17043d987a9104f02044ad4819824a049c40c80c110cd1da682985070612183c3c3812b025214f429d8025104e23e400780150ed1209e09281270f8a0304413505f903e417a833c00f04ca01c407186a4a0bf141c184860f02561d7c09487990a7a14ec43b8025001e23e245ec4f905f6417a40dd053103622f232fd053024a049c32f48ab858a18fa41dc50706120c0c280807f00fa087420a889e90370494093881a8fd7414c0928127115620ec06187eaa0cb18943138f698ab23da2829d065024a049c06a905320462654833902d1315419e8338a1706cd419e1ff8942a0c3144c8305065824a049c06a898ca0c715843098572a0c3161476f905d0c26158282fc5d30c9941762c28574a0b7167476f5059874a0da282bc1c90afd) (ReplayFast.packedGroup 6 0x18ac306406d80ce141c184812700da1ffc31586cc80db019c82985070612049409380c70f761ea43664067a0a6141c184812b024e01b43fd872501be07140e381c90f9e1f1440c855100ce206c366853d01c3207c307406780da037c82981270ff604ac39281c91032019c836865f038a1f3c2ab880d09460edc2a881c70f8a07043ef82ed05e204943db81290efe046c17d845701c202d4046808f02021fbc333824f0de60a9c10d87e481c301b406f906d0cbe049c0958725038a1f3c82987fb039220642ab880d09460bac4e3867880d303f40828f190169019e093812b0e4a071c3e281c10fbe07143e781290efe0c24285830d001a00440348067101214fc0c381850b1e06940dc88fa81bf0494093806d0f6e04a43bf812b0e4a1fec829830906060c3407180df008e03f4024804b0fbe203c0df819b05d20a7413d829b0f9e1f94070881b08ae06d405a800d001e00443e288090272061c111894b0a7106d6093806d01be011c09287b702561c9402487df0096203c0df87fb20a61d3408282c310ce19da0cdc125024e414c03680e301be011c3db812b0e4a01243ef804b101e06fc3a68653020a03f43fd82c302521dfc2838309023606d4130881b03361a6479086f70cf618fc05a85d508a618342df881084c3115c133869c837f0c3417d8571037d06d6093806d024a1edc095872501be414c08280e30ff60b0c094877f0612046c186800d001e00443e28809036a206c32b82670d321bdc130864105961d3206fc12700da1fec829827d0252049c036877f01c604ac39280df001e1f140088809036a206c13386570ff604943db800d05860c2408d830d05e61a6434686f704c20b1c165c6130a7223a40c342c7824e01b43fd81250f6e0b0c094877f20a60c2408d82fb0e9a409c31384cd0b420434429808d04a61fba130c12700da1fec09287b70586414c18185010c76146c835874d099a19020dac129024e01b43bf850704ee408c2e085bf0fca209c40840df81c6037c093806d0ff604943db82c302561c942838309023601bc33981b504c2206c306819b1e8a408c3f288d305360bca130c127025601b439280df00de19cc07187fb024a1edc16181290efe0c2408d82fb0cae099c22382f3011a023c14e829b0fde1f3c3f282530ab6086e0f58510836b049c095806d0e4a037c037866b0dee19cc3fd81250f6e0b0c094877f20a617540da881b088e023c04881010fde205c31f85ed0e9906d6071812700da1fec09287b70586046c0cd81b505e60a7414d87cf0fca156c07085df0a2106d6093806d0ff6414c09286590ca6234c40c874d0c261534288419b8252049c036877f04be09843f787e50bce0382071c0df024e01b43fd9053024a1edc161812b0e4a197c07184e30946127c437881103361d3431181b5058e01bc335821b0dee0c12163c129024e1dfc09587250022202418a829f863627c210dc12700da1fec32f82a10caa04943db82c302521dfc2838309023619b433986eb05e618b413385a70c1a206a0dac125024e01b43db812b0e4a13e428580470096203c1d5806d024e04943db812b0e4a012c40780490fbe414c0cd874d01be1fec2b788870a0a20620cdc127024a414c32f80e3094621bc03687b702561c9427c82fb036a203c0cd80490fbe15c476a864f0b3241920cdc06d024e197c071849f1022049482984a310de138c3fd82a10caa037c3db82c302521dfc09587250236066a0dac12700da197c071849f1022049482984a310de138c3fd82a10caa037c3db82c302521dfc09587250236012c0cdc8530fde179c40d82670d3e1994037800d00221b8440440e38cbe049c03687fb0542195406f81250f6e0b0c094877f20a6141c184811b0c5e1ba437986f50dee1a9412f826704c21fbc40d87e50bce1d34266863f0cce175422990390c19037e093806d0ff604943db82c302521dfc095872520a6141c08d84ef09d60edc1dd886f1032155c2a9865f055618bc37a86a504ca097c13387c50fde206c29e8a3880db414c03680e3033609fc06f419b82560494829806d01821cd409386590caa206443585530aaa2184022802b1199038e095812520a601b4060873509f2049c17d81c503820724414883310321554071856d020f193c32880e58b321892071c12b024a414c03680c10e6a072440c8127038a20a42ab8861005615547c8865f0aa21e1c18483030c461b3c48e86f3034a1a2479282810a2220e44ea85970445037e092905300da030414f87870236049c06f84e509d21134229845708aa2194431881b10b6103c820874d0d4a179206fc12520a601b40608787024e037c12f826704c2210440d88390bce1d34070865f1f22188c36786f30dd21bdc07184c710ca17a43b490431031038e095812520a601b406087350236199c1dd863f103217543b440e18a0e0c0c2808f450b82409c31d40df82560494829806d01821cd414f87870a0e046c093850b0d3e1a9434d82f30d5a1b5c37a8ed70cfe411c42d80df01c61a8c7c884a501c2128443780b710c6154c006831b10320d74293858281c7414c036829f09c615fc40c80e302560494829806d01821cd43c381270aaa154c414886100523cdc7fb837481c718bc32f40df82560494829806d01821cd414f8127076e0eec43788190aa6272c32f406da0a6)) (q (ReplayFast.packedGroup 6 0x126424b849508da20043fb863b00de003c07f87c080df414c03380e30162030c09384970fe612543fb812b0e3201c43fe83bb039201b47fa826708ae01bc07e80b50cfa1b5c2bf40ff824e1fcc0958719002203fc3f883150a720c6c2cf89de80df04ac093871907760724283850100de19cc36d8ef30a52106c18d87f081ff04ac09387190a0e142c00680111dba1fc2071c12b024e019c82980b101861c6403887fd098601b47fa84570cae038a06fc06720a601b47fa826706120c34006818505b6050c3f5808f03ca08da038c12700ce414c05880c3098601b47fa84570cae046c0cd80ff0f82037c27886c70cce19a435686f3036a1f1c03881010fe506d60cd812706120c0c2aa8801054e3bfc3f040718256049c38c85070a160714016807106ea003400883130fe214fc1ae41018336049c2ab8553055618bc40040df80ce414c05880c3024e03fc3e0812b0e3201b47fa82670cae04941db83b107721fcc3fa87f10aae14fc3e380df038a1d3416780e481ff414c033806d1fea099c22b86570186049c095871902363fd4261819b02020edc3f985531002155c155800f038e039431780ff0dde19ec05a419b824e126424b88010aa61fca080c00f038e01a603484f10cd201ba072c12b024e1c6408d84eb076e1fcc2ab85530556200435286f50c5d02c6036905300ce3fd413385070256049409385010e5a1eac0588823001e03940cd83b70776211442785570aa620a431182a900522474371839108362122072c1250162208c095872d00da019c82984f905f604041db83bb2066211442786510c9e154c07241019fea0494095872d001e071c09387ab0936099c22b865702360c0c2808f070dea1b7427884bf0d9e211c400863b0c2604044278edf01bd04062958ef281630494095872d20a6049c285830d016240dc0e281c1105220bc2ab8845076e066c080856d0b1d02c60338125024e1eac24d812b0e5a01b48298ff504ce115c32b811b01621d3426081671086040c0cd83b707760ec4422884f108e155c2a981cf1052200441782a90c5e0b347eb419ba0a6019c09281270e9a13043d5849b00da3fd422b86570a0e13e4184811b0606140417d81290cce1bcc36788010c76409c31385a10b3e20ec338808d04a6110427b4103824a04ac396811b0a4e14fc081416780220ee4070cf0709e102c60338125024e1eac24d812b0e5a01b48298ff504ce115c32b811b0162038429381010207240c427410189f20bec2c285c681c3049409387ab02561cb4283811b0a160c34071884f0b1e40cc27886690d023c1c81f80e081c7046c78240b1824a414c0338ff500da139c25f88470162037c4278125024e1eac095872d04ce115c283850b20ae1b6c36e90471e0e038681d884281bf142c186856b0b1d02c609284bd1096139c27c82fb0a4e02c42c0884f0b0a19442f58ede8163149c09284bf108e049c3d5849b1fea099c22b84f90606140417d86d30daa1bac33186cf0bfe20042ea863b1ed23b54830865080db019c8298507061204ac092811b024e04a403680c309360314396878310a2037c07082770c221b3442185270162213c81b84550cb23bcc36d90470cce097c26090450fd50386033905300da030c09280c510a2126c09385a70a36408c83588f90e9a200426082ad0c621ba437b80e105ce1902070c5a700da414c03380c50186049442888f910020ab424d86310de21b5c37486f7024e146c811906b0e9a130406f812b0e5a141c18480e105ca18fc2ea860f0a4e14f40588581109d03862d3806d20a6019c06280c3024a214447c8801055a126c31886f301be146c09281290f0604ac39685070612411c421854101c1037e033905300da030c09280c510a204a43c1812b0e5a126c411800f01be169c81188f910020ab431886ef0cf61b6442485c5106a01f44ad40dfa0a6019c03680c50252049406188510a0e0c2430686111dbe178c2f0859909ee02a44bd40b187760ee4427853b108501b603390530a0e0c24095812701c618ac308806d01be3fd438c80b102020eec1dc87fd0a761fc2080c12b024e1c643e0800f038e040403740b18256049c38c87c1001e071c13281250f560c2428386110a4e046c181804701fa012c08187f503361ff432c8ef30b061b6c36e867f0d1e02c40b3812d040a088c3f0419b89f2142c082c5850755040609581270e321f0400781c7024a1eac26183090a0e1844293811b0a0204a433786730cd21a9c36d85810ffa14ec01287f1119611541a284f10626125420d87f681bf0c2428380670c56184429380df0baa414c0958125024e04a4063870d0eea04043d2800f020a1ee429d8585004a23ca082c1250252049c8298067018e1dd4095870d001e071c132811b0cb20eec77986d10db61b7437b86730d1e01c40b38105207a22ac3a641058cfe099433380b7092e125475f812f006d01b6829806701c60c24283862b0c22149c0368277033604ac092811b024e3fd438c87ab0ffa1fc4261865907763bcc22a80110db61aa433381050689066e184850700ce18ac308852720a604ac092811b024e04a4063870d0eea1ee43d6865907763bcc22a80110db61b5c354834502021b1c082c4971f5904060339053024a049c26084bd0e9a103c3da40e3824a049c81a80c70f75037e03385070612) (ReplayFast.packedGroup 6 0x59409a44e5867628b2271c33b0cb5131e19d84c387f20c5a260c3fb07ad12c61fc8ff2894f0d040b28ec889470fe475a449f88520cba24dc03d1ed6010a24cc2750c2111562b381db00810e1615781b485e7116420d42e7848e054a166c385059a0bcc60d82e705e7143c1f683e7083a0bca171c15d17790b361718385070e2694166438585860e12226c15d02690d76287835c870b144c1c28fef062e0ce419d8bcd000629ba1bdc2491df90b1e1bd82c6888f0ccc18b44418c320ad431d44198502079220bc369204a27da207c4f309ea106a201c50f0ae6153430f43bd8a26143c27a864b0bee28e42f743bb88c60f9a136c26d01750ee61f383b907d50b7e16f811887630ec45e081fd18010ee6254841a876f10c414c43b183fe08245da43859d6a30821bac135062e14bc2d9437386320a9c1eb435d8c8a17c21a5c24703e50d1625484b106cd0c6e0ae8fd085870b0c14e8c2285870fdc16143058a2630a2179cfc911c50bc619883951f060da2171c51305c50bbe19c8fb685db0574478830e85d707fc33042e9883213ec20b42e787fe2ee2172c1350b5a14d2171ceb5182d0b6e112841d03910b661408eba859b144c75a8c2c85970cec18b42c7870a0a62162c49100cd0b0e1ff8bba857b0e544e942ad872a238a155c48520a90a9e235836b06cd0a861b5829f86660c5214ec3f707f22f0203ac00500e909f62d1902084f7148c51b425d8536097213bc5990be909867a8836481ff0ef407f424f8b2a3e8211bc37f202d086e291901a8307168c1f5418183060c1c0c0420586963b9208bc457022d073e28c8f0a839b146451441c98b32190a0e3c59913e5071625386ce80df147c037406b85ae01aa01dc2bd0075070628f881c822b0b8c08a41bf88ba275a0dcc51d12a106d62d181f68337149419141678b4607d2083c5d70a69040e2cb8fb4820316142a240ff89fa140c1df83230642148420a40e5893a0dca071c42d065d03862ce824903e5037e256863a818b072c0dd40b1856a185c31d406f834a04f2036c1cd05b2053c0dd406b8c36134c32740698a0e142c1ad406789f2049409382fb20a6019c03480c5018e01bc3a6806b09c6139c25f87b100da1ef4150862f0de21b5c083812702560494386856b20ae1ee2036c125024e414c037874d00ce01a406380c500d6139c271806d02521dd4133812b0e1a195c08d80b10c263da428887af0ab620a401683730d6209fc06f40b18606140445e863a80d7414c034827f024a049c829806d00ce01a40628129018e1dd422b812b0e1a195c05886dd01c220a414e81c500d613ac24c84970f7a1ebc2a9857f0f7101ae37a81250236049c278862f00d61ef2070c12702560494386811b01c213c41db83bb0f5e155c3dc40e1824a049c07040b180da414c0338069018a04940948127018e1dd4133812b0e1a195c08d80df105202c4070c499092e1ef42af87ae8163414c093812500ce01a4063811b00da195c062812b0e1a04a43ba826701be20a422b80b10f7a155478287b881bf0a740e286a4816301b4829806700d203140928129024e031c3ba826708ae04ac386865702360a8431786a50de607240e286670f7220a41db85570f5d01be036905300ce01a406281250252049c063877504ce115c095870d0cae046c26082c500de1ef424c82a10c5e1bcc37a86670d4a0edc1dd81c50f5e1ee42ab882880df01a41628067098201b482980c5024a04a409380c70eea099c095870d0cae046c03784970f5e154c2af87b91052072414e86a50dfe1902037d05300ce01a406280c700d60b14260806d024a04a4093877508ae195c08d8f7680d7049c09581250e1a0edc1dd87af0aa61ee2034c06d0cae019c829812b024a046c0938ff508ae099c03785a70a36408c03480c309361cb4835874d098201ac00883b902ce02c433382eb038a1bcc31888290aaa2002035c067024a049c829806f0a36408c03480c320d61d34260812b0e5a126c0368ff508ae195c08d906900ce414c03480c3024a049c037851b204641ac3a684c102561cb424d85a700da3fd413384570cae211403580b10aae20a415480290d0601f441a86e30a2216f442440b1824a04ac396811b109e40dc1dd80e080e302dc20186b70cf101ae0928845108604ac39684570cae141c285800d001e208c18a810300e20d7436f831b0d6e212403f840280d301bc811905300ce3fd409581270e3201a400887f100d6125c24a87f3062a0a7c3fb406b80ce414c09281270f5604ac38c8ff500d20044007806f0a36408c835874d059e130c2d3806d04ce115c32b811b00d601c437286e70cce1a941db83bb0fe61ff42ab8553055501c613384570cae046c3008f050a6501ae093812b0e32414c0338ff500d200443f8800f0f8204943d5806f0a36408c835874d059e130c03684570cae046c0e481c5038201ac3fe87c70faa1a84333853f0aaa1a543798801054e037a034c125024e414c037851b204641ac3a680670f56130c09587190b4e01b47fa826708ae195c08d807101621ff403482eb038a1f1c2ab85550fe641bc4004069824e046c7fa812b0e3204943d584c301621ff416780e500d102c60e483bb00d101c6093806f2046019c24b84950fe6284c1bf831913e101be095812700ce414c05880c30e323fd4181850101c6)))) (q (q (ReplayFast.packedGroup 6 0x15760958129062a0ccc7ae802489c305940b0899a8827274c477421b802a1c22010c36b00420c5209dc12b024a1cba010c13b00421d3a09dc36b0ec61404285831307260c0c186855d0abe155c09d81a9053e0c4c280850b0726141c18488e90a8618342ce859b0b32173209dc30d060606a4189813b09c2141c2808139203a104c356821b0b9904ee186830303520c4c09d90131d8640742e6c50709f2049409383030a16140417d82910d660344248413b8a0e0c242808139103e40743078f2280430c4c3b18303061a155c2af855d03520dac4188fa30a0e0c2409581290042009409c817902763d3c2e640218a0e0c0c285802106a6138609f84e111d120c63b1836b061a0c0c0d48831053e04ac094802502f20c641ff8fa9145520c6002830902560c0c18682fb0252251c18a8333004a00040aa891f104f06c40a44763834a209a078c0670a0e13e409283030a160bec078474f86720cec477472f90621d8c3a7804f0e5d1d8e09581250ec5209e1b58387104d20be235827900cd03c60788294904f0c4c27c850b05f6209c0028001200e03141d488c7140120a61478066904f3c2447547358a321cd2411c59d03e520760e8818490370b5c14a481982d6082c09f850f03e5205e199854888bf0d0429a41738a4a05cc7f680248177117c05d4385848e0e143cc425988ce0962408c1830fe6116426b844484e709cc3e3445f88be11941f3480f8b3a17c43f2880d88ba1262404cf3d06a504ee09c813b0ba11b0e28c904e8d7f1164259829888e31b0c35f84709003147c09e47ff83a206a23fec52502791fee15c80f88feb0fec75f44a98952134c14c47f38b460fa23ddc3450f7508f6105823d0f8d1fc628f85628fdf09242fb47eb8d9210ec12480e1000602f605e80a88fcb167412385f68fbf06d481881668fab1f446f18de907f631923e8c7d11f7a31a23e8c3ff07f237fa3e7c3950e811f1e2d181f281ef0c0407b427b8b2e084c0f9827b03e91f162ca83e70a420f123e0c59507d11bd628986f48f7b15942b082bf096618ea3ddc459082d1ee61a0832c878b0f1419247b785aa0a421e2c327078a0fa23d6c3f707f232ba3d5c3f918b51ea628a86d88f4b146428846ad8a361ab202fc05f01b1138628784e08f33166c1a541018a2604023bac27901b11a4e349818f1df1173e33387870b9e1dd47f7478788520bc23c1cf9d02811dfe2c988028eeb0fe46494695805a006a2e7c6d10d2a173c7f783f91931173e34a877f1182173c368877516251dfe34a85cf0da210a47f783d907ee11ac587833b0efe0c5234ac5130d291dfe1b5832b0d8f0e541b046959dc6173c78b85eb0eea2c422e7c0050b9e031c3688fef05020fb41fb8e0f03ca384c28a86c68b9f1a5428a85911fde0a041f68f630b9d031e116842907b2031c34947758676127a34ac5eb1fde0fe434a8c6e8ed306ac1ca88c68ebf0fe4659474d87f232d239ac179027d1cb631086290b691c9623583688e330fe41fb8c968def18cc2b446cf884e3f2436746f58b0a150a379c0ab01511b4e19686d302911bbe31486ee8de30fdc1b946ef832615a2363c1f90b261b1a356c5930d591bb60aa814a818f031c04d46eb83f23afa374c179159d1b9e22c85f28dc705542a346e1884e374236fc42707a91b761d288c68db70e9436741d783ae01e236cc5970a211b562c285468d5b18cc35646d382aa3f6a356c5d10b960d1435646d1885608c41ec809b018e3f12367c3690d9b11ac80c46c78c661742360c6150ad11ae61178f8c8d6f12b42b046b386ce019c1c182988d5f024c00e42c587fe39da149c2fb0a020c0c14982c48d5b118c20946a989b2193a34dc2310d351a9e11682311c011a8607e809a819f03f4067469f8bf23d822e7c6030b9d022605681f901111a762cc859d1c591a6e663822d1a8516fe28985be8d3309e40f3469585021a4e11681e68d2306c44cf468f815a0222182c51b06091a360b285508d13122c82a46878a3637fa342c1b1061d1a0e06d808a8d03122c1b3467d8a3637d233cc5131c4909be13786108cef08040f246738a3a147c6cd46718d421acc1cd466f8d5a1b1a336c51d0a26321a335c51b0a26345a334c51b0a26381a0c6c137031a0792333c339093d198e28f866288031ae420045818a361602332c51b0a2632a2331c5131b55197e2898d028cb3144c6ae464b8a26146c73f46438c8a1882320cd610a2a35722f1c51f0bc5156e07e855a8c7f0ffc18c46318c6236e428c8e928c63148c28a8db48c5f146c2898e388c5b065c09b462b8a262e5a281c51b0a0514be28e852e8c2f144c28d8d6e8c272e6c28a8b968c03191431345ff82ba048a2fac1971de917ae1fb8fee8bcf082475f45e599a60e945e345e38a3a2d52295c3f90a55178636086f28b8f0fe41fb8b3289ef147c27b45bf8a3e33422ddcd15074a2f322d9c3f71d69160e10084188b03144c749456f83fe04dc0c68eba8adb06c477c455b885a026a2a9c48b06d115460fe81348a9b056c09a454183fa106229cc339065a1fa47d444eb890a13aa297c51b0a26398a295c3f7195113c6031805484bf05547e940b789e2025c04d868104be02da294c339156514166c981611af5140e28e8e5a85cb059417244f78a3a144c6cf44ef8a3a3682275c2bd06d113a6100808889cf) (q (ReplayFast.packedGroup 6 0x624458830906060c2a0c4c59d0e0a0624288448f825604943ab8897009220f20c4c30906063c5c7a54011861a0bec00581bb091a141c27c812b024a049c2858129087a0624798803f00061d8c1af80a7136224bc47383550f0a06c409d80110ea506262358189091e1d261ec8936891f12347e4819300060d943a0836b0042241c01a88e6831304a428384f9024a10f418682fb001606ec246812b024e06244958905091e0d7c00180a711c20194391c7230e9200bc3b6448f801604ac0928003014e2384247806514361dca0c4c1290a0e13e4092818908791c4e0958125024e1c4c3a8875d111600a43eb475d8092013442e4189861a0bec128800b0376000c053812b1f1a23ec46b848f0f1e1d240c481970eba1f64493478f82521f743c7800f02951f760938189032e00a449387f90fb3147c440448f8256049c3ee875300522232246c25109f2049409385010fb2123c77d848c8fb3001c12885a3061a0bec00581bb1266000c76f87d8828f06c40a348458a3a15a2402c48709161d12128c251100a2734235812502520f6420e80a9000e0894005892d1f1a26ba402c251139212144ea4763a0061d8c3c547619e621846049900287c30c0c17d848510890f7e1178f6e84a30c241ef861107c2000c005870503be049417d81290ec21074054822504a21b241f683171362278c7d288e68ec30f7c1f080030e0a0cba38dc12b024e1c6c4028761005222421f0c611108e04a4092884f01520f8476f484f801618441ef850703be0c2417d80a704a2166c78b83b8909b167c76f484b81260112423c1df10530c0c17d8067051e133e092812701a50f7e0018611099e20a442383df0a0e142c424cf8106b5211e30881df06060bec422c0670d660a3a414c1df0c221b24267833306120bec0058251024a04a40548789883a0cba3c0c90b129e281c2fa899c899f077c092830305f604a43c08789108a02a441484cf1e652116005861103be0c2417d82510fcf166c76647898016184409281290fce10ec054824f00061e22421c37f1e7d1e2611288430a4a1e22421c1df06060c2410e82250b360c347c08185027e1e223f3c781001618440ef8309024a0bec094825101521f9c1ed8f328fcf0c0c17d88288f13078c0f3827900ce12143c481fd12b51e261848303061a0bec4d547818c22077c35946e5868226f2308c61103be211450f850706120c0c2808415043a254c1008781108a184450f869912a5184642281df0a0e0c2409281270606140418682fb0c22002c00186e5082a08743f3827901a21e24421894711b225140ff854c90870c34184817d07f608043ca8875130223740ad897c8f13141c28585250a321e241a9870507f6080445147e78dca000c0058611108a141c28084150cee1e2475d89448f13236417d8303061a0c244a385070a16149428c83530e0a25340c2895507ee058443d46e59086077c77187448d3308043f3467f87b211ac34c80668c23077c3a285070a16184442381d3108518464228843001617540ef81d3138202342838309024e0c0c18681290c2228ac00188f5030a0d040b087c30f12220c22b82670bfa1b9433f8f27043a21ca423c00306b5210e0ef850709f204940948842908b077c28384f9024a04a42e98843908610f2149cee30525210e18482fb00160942420cf8300cd1f9e092812701a21ec613c81e48f2b049409387e3106e03040f24781931e077c093830305f604a414782810f22227c03f87e08e8b4034149c4f905251cbe3f3807f0f291c7e503894f0c7e2762389c12b024a1c7c3978713005e1cac027873c8e2704ac09281270e26013c386472f824a049c016804b00561e9a38fc5cd00561ec22e6c12b024e1d14017871e82a30c24181830d05f6235419d8908815b167405640938f02024c77180930b9a05442cd88e88bbb166447440ad8b361664397409381260024056415189f2049409385010926123406940ad8126002c4b585cd0bba024c00581510a0e13e4222850b07520014475894f107602b43c28099127a24dc1128c5d020624ea41dc429085a28820a8c5cd0bba141c2808093001613e42228a0f02a2106c41cc525106b168c288483391d602b44a7415181261734809821302a21f1a2eec5dd0016024a2eec96b139217340498a0d046210b42ee47d991d61f644fd483182de054a2eec5dd0bf21f7e002832f11d60ccc1a081cd13f51f6628384f90a160d041d4835b02751e0628f85cc83db019c0f688e88e9f17ec4df47058e9e278c1a088e6818b02441984093812617340958125000e03140d58061072a0004475896b0f7227ec4628f490a3227d47ff8a0c818b024c00385cd0326284c0c88279024a049c06887d8812717340c982fb018a26d4499878109261f7c0d8812b024a04a47c68149044a05540548093083a1c1447547df936a06c43ecc98d09f2140417d819104f20a0428f806713923b8c3ef848e8f0324cc4da81b103260494093819104f20342382c32f002a004c38240938256049409480250666000c197896b012602543c047b1824a049c3ec80490f611e7e2d088e8892713e4181850105f6124a397c4f90606140417d8291091a019a359c125024e0c0c17d882d0f3d183e2cf88e889270a5424980668b9b157c18683030f1606a22afc02106060c340d4839113b1) (ReplayFast.packedGroup 6 0x4402488ff00d2065c09c4069802200cc4bb852112be207c09c8193028207b400281cf0a2216f4034832483db004401989770282084c4b184130f0504e6008803312ee148440f8979009223fc01b813912da09447b88fb6827300440198977009223fc4b5859508160fa42438a1c816b0024000801112c200cc4bb812b024a236c05a839500c206ac0a4814d02aa40040b0901312de3c5c20940b5802200cc4bb832d06621ee419d841d12de259c78b824f04a100ce008803311fe0126008812b024e1d8c80184e112cd00ce0088033124201240fc85a706120c0c10e822312821cdc09c80b5099e16bc23583d712d904e600883ed07f60ffc4b689670b463ca4000830a80fb00441b2896a806701f402485a700220c241818223128207b41f683fb07fe25b44b381391e8225741b580dd006507b600885a7061201241818223043a07e405a813912da0f5c23581ec8273004409c44cd8b4623a2167c125024e2014069407d802201240fc85a70a0e140403e83ed082a02d409cc5af12d502d600884cd128101f603e801112d60c2418185a70092088c1bf8f4080fb004403288db1282049c4b383ff00fa0c64015807f805a1f3203ec01112820ffc2d3830900920c0c111812b025204e422380248093169c0088507024a049c280830d05f601f405a82cf1242157c03f88ff083616ac01580650f66289402481bb0fb516ae00885070a02250420d87048abf02d4008807d0632259a2a5c46b099d0b3e008807d12ce0b3c31f8940859f00441b5896b06ca0e944b9410d852a059a05ac01100fa259c1ff894080ff004403e876312cd01f6008812b024e01f447f8f3100fe00fc2af900280fb00442a5896d128201f4033816708d602d44ae810d1d8d02d6092812701a101f6008894100fa0b3c05a407d802216ac4a0807d07da13322d7c487099d16ae008854b12da250418182fb040208244b1895f02ce0b3c2928141052a024c2d4c4852059133675f895c859f0044797897a80ff049c0958f310a4a024c0a0407d802225042a5896d00fa01fc2d3812702ce1f1c50787f3037e0b3c26685ad010616bc41044cd824e04a43cb85a90e5d0b3e18185010c3218ea03fc07d0022152c4b689410252258c10080b5059e01fc0868790859f049c3f0810d8022258c359828112b902d6008871a80fb004403e80b512c61ec40928837024e1f8c008889f018203444ae40b58022250403e81290f26049441b86990e0a152c4b685a70b46059c3e38a0f0fe61f240df88a9114a1334167826708ae0434345867b016a003c43c895f04fb1494288407d8022152c4b689410b4e049c2808129040208244b1895f02ce1f1c50787f3037e09f439e807d0f4216ac3d1473d902616ac40a427d8c3209f234cc6990e6d1c6e13c867712c51a66008854b12da25040958125024e3cc447f869901ba257424380d28d3300444a087050a9625b409281270f661f8c02582010662258c20e8a0e8a9700444a085a70a0e04940938501079e0fec20a86990e0a1cdc1eb846b0a961ecc3f1804b04120cb44af870986663ca22a5c011024e04ac79888ff00523bd44af83691e520e542a547058256049c09487550e4201f438446998a02169c28383cf082a00444a083fb0d32258c38280110e36145c76c897a8e6f00444b5471b861a0bec1848011060625c446d8507024e142c094835b0682201c451807d0f351c16008800112411a6600885010b4e141c1e7841512820fec10087950d322572270cf310125123614081908617141c285830a882700444bc8961045e258a128c011201e20ec4b6418980222574216899682770fb450740c3825604943b3804910b1004600880c30126400c4854011800e0044061809302560c3417d8933133a002c0dd89b50362062400188ea8023002c00180c304a2024c00880670a0e13e409281270606142c280830d05f6034c147849306aa001c80181bb07520e4c09d87050a323b6209dc71b027623ea128c525018609440928011024e034c76c8492818700440338309024a049c181830d05f6001c128800b0006034c14a85a106ce3b7c0c28413202640b4283850b06b60c24186818506d6049409380d305f606ec38280c3091a13844d8816111cd13860108800891b278c4aa863f1455104e283850b0006001c128801100ce0bec1818125024e034c14a85a106d23b7c1ad830900160c340c28395037640b438284130186123427089bc8187049409388250f8621fc39b80c31245104e20988e68e6f04ac0928871104a012439b46e58dca2382246c15b02c22682128c8290023001c128800b091a004424289c50b46121c17d8303090a0a540fb82251f1a24fa008c251001604940948011083a02a4124873d1376109c4e1473d825204941288011083a02a412482250e7a1d44213893c8ea304a4092841d01521d1e1128f8c8e7b3e3449b448f8916288a21ec7cd00561d1a0c4c065032e1cf2008c25100161234094850709f204940088225087a000c18682fb037606241988395091e23ca0c4c25100161234094850709f204940088225087a0c3417d81bb0b3a0cc419783950682123c76f8a2680230c3417d8251001606ec246801104920384001818906620e5449c848f91620d942a7857683131674283850b03120c2e424835483130c3417d81bb091e))) (q (q (ReplayFast.packedGroup 6 0x3e5403088fa81e300dc04980c10b3e01241f680c900c20c2a064c02112b2179c75f89a903f23db2030c033004204ac09280e31e920e5403081ab1f263e0400086e4818301241f68037006620ec1ea89f48093012401b8507002213e422280c1019200cc01b883b00420cbc19983248193167c1f140c1806e141c00884f9088a140442b406786fe008201bc0370042011628e8ee2806f0114458830305f600dc01085250a42011427c83090606140417d849104460432022c0450093147401040459ffe0a4a014c27d00430494093802900ce3bec022804900420c0c28081890f52144c31d85630b0a00a4092812701e2012406985af008a0dac18c87ad091d019e07882cf005301140198067009200841b580110a0e13e40958125025206240a880c104ae11143618291066600940aa8171000207342168fd1133624ac2ae80fd019200a439941cd824626a2060c0670312073478b85070066012400884f90612049409382fb088a0a4419d88f7085a1ea412988e504623f1441f80c10fd907360e6850700660124022836b002213e418c83ed053e1114148833b11ee23d446f8f990bd6239450788ec853f062412bc513053d073603381510312144c12b81cd053f3b7c458859b05250736285850706aa00cc0248309025604943068291039a0cec47088f71f2608d42168f4903561a841ca806111ad095e28380330092004427c8309024a049c17d81291e2e1114148833b11b223dc06e842d019221f446b87ed0012095a0a8c04901e201141c3836b053e054418a429f81e201141c38189008a0124010836b061204ac181830d05f604a43618901062a0ccc0128155000204d447e88fb18a603220c4c04500920dac7d48049008a0dac18c83ed0312404450c41898a0e03c400884f9031211142cd83e9090a28ca0c4ca3f1465019e024804506d6019c7d4899280cf0124078804500ce0dac095812906d211ac1f0818907a616ac0b8829f004916ae019812b025226041978333004a05544f289870a97168c76f4189806610a40c4898f0843166c76f43e1809240141484067808a03c41af8067072a0c0c17d8513052a3b8c0c4833081e3142c28080f100890a46024897500890126022850b0a020124078c6110725012607883950e4a0122078c04908d6019c019830305f603c419888c5083a277c0c1828e81e3152c024c291120e184402489df084203c41f0842b86d2273c0c140f188420a440788906884301244ef848513e10a464f8804913be14042858045004e0e4c03ec485147e10747e48368809300cc1ec83d7085627b44a683fb0ba627a2022c04500fa01142d5892f009210843408291131516ae0228421009200cc7f88911134a0e5446289de8abf0d4c209802b09c300bc3814421808a2762209c12b024e04a41a98777005a1c02148c0c901ba2532064c0c90065032e095812710950116024803306060c3417d80450d02104c0138291084203f409c81a909c2157c147806708d6032c06e80330f0e254a2afc291061a0c0c20980270066108407e81390352147c76c804889c3147c15280488843012402289a500920114340803305f60c0c184830d13220d9c235842907a70bec1818309061a26441e983f912850a460248045134a0d941ca8421126e0cb419d8290884300cc2148420899316643f2824713dd10860228f8306cd104e02480450ec60c24181830d05f60d9c2358485121e406447e407f801e0142022c04500fe0124019850702361404209836d06de233c4c6894f012604e4128841b140e3f741ff89f507aa4064264842108e10a4600088ec82730a4409c4353824e04a41a9877a8827012404982510e3d0d4e09581290f1a00a4383430b8066253c49980dd019303f4064882f01950a460958125024e0a443d780290e610a460958125024e00bc016870c80ff01240498251012601142838501083604ac093894f140e1c7c06e83ff00fe1c82128c51b0ded01160958127012601144854049809227c20f6c42b07b104e60958125024e20ac3d3802b0e55030e09581270ed6224c014880a8093012450940b5824e04a43bb802b0f19012609c8049127e0d940198395133e26642d788c51445012609c8049035624fc51e81b1138a0d941ca80b503da06ac01980110a0e13e428582fb0c9a1114523905d085a28cc1a98339018502d601988e90b46167405a41ed8b3a0b9c76f8ffc82730d941d28a3c819703f4065408188520f62024c50706120c0c28082fb052204e44ea821d08364034128830b024e04a402481ed132a255c06e87f70ef202043f041ed8092104c0f689428827049c4ad80dd07fe1fda185c12713d2262c4a68201009203743f0425180fa1d8c48e41ed87fe080444f41399e061d1205ac83b066101f63c5890680930a044cc4037852a019a019c0370092004401987bf12ed01a61eb832d07da3e6a024c011006625dc2cb85950b261d1201bc011006e0dac03e8395006625dc2e980490b2a094419840498022259c1848303061a0bec76f89d312e100de008804911fe02d4490806912ce04e401a88db0aba004402488ff016a24840348967027200d44b5803312ee257c5128523103e25040f68037004203744ae85af06ce1b344b64139802204e44af8011006625dc4748ec3203a165c3a24139802201240cb88fe80d3) (ReplayFast.packedGroup 6 0xe440d2806f03b21592011c3cb0046075a052c003000e283c05280bc822f12a41fd83ff1c2d02ce22b82670166045a160c3a50aa50976160825c84fb09f421684291c0116ae65d822f198d13e63bf8cb2852f023c7cf428f85a60f8c147409385a6024a149c29309f20a5a2c7c1d50b1d15d625584d11dcd15ae2658ae102ba2af2059cf1d0165157e1248033087601ac125c5a30bed08fe322881a8423092c11f8048841b083410880488abb12247ee8f2f051a172229fc48506c114a61bf851d1dde210a286c59b07d5114e22986ef1de9142e037801f1fcd048611281208a0f0d04071450582f20d3c01445018c661f4a27cc15b02ca31aa26fc4df188233ec1fc8d1089bf137c61d83ff19e913860b2825289bf0fec1fb8c3889b732346518c7f1886173c62744d5850e1882267c1b70af5132e5568d9f02c235f2149ca85052629e210dc2750b82182a009cd7d0672360a007c00f04361d92007c013001e1e6a14fc4af053e2b12257c15b02ba2c02254cc7718fa0fdc639445b88b6117437a44a580f60c8a249c33914590eee0e385d30a220eec0e4448f88161f02065c23701960e7c3a043bb8a26143c0df83bb147111fe2f985f105ae1aa2232c4090095114e1fd82090b6900fe01f84af008101c6229807088a31e6412381f103ee01ac40744178a1e0ede19c83b71ef1104e0aa8fe4824307e47fd411d824204742148096881b29b45318a670b9e299214dc23103c50a0e28f88e3070e06947f383a503b61592139c175027908e611c881880a70194029425d8536078412e8697050509ae233860c816b0b440a0813f04d602d2136c4630dcd02ee05d846504da09ca200c3911e210f8e17a830103750f861f6870887a7137c51d42b381b2034c15984b883d7415447184d1070e210c28e80ff1e7a1184776804a83d307a40f58fae878b0dfc7f8402d805a064208cc0d30232035a1dbc41d07173f3418b435d857a154a18ac32d0fd20c521a9c50f090e0d4c1f5405980b203421a9c50f090e046c1f4432b890a0fa2192c24901c2170c1ae431187ce11cc03d403986ce166c4618038861b19142ba42e185c21932185c4091e790b562b0902b0ac90ad615a804883b3076429f8f1a84c71144131411985aa0462017c3c7005d0c262cd843707d50c0e76f861501bd0bf62c2857285f71d0428e902d00c2210a167c3bf06b50b1e1b2806106cd042e205810a8577144c36a42a388ce0efc025429f9c0a05946c242998a0a056c0b28dd8852f31440b08c588527057453d42918a522ab2145c3411e1d09f6672842719bd098e2d682630bf909ee1408d7884cb056c0a4426193c236746dc83ff18ad095e23c836684a7094c0fe82091c71094e65481ff18f1086664081ff196903ae4a480ea839b16142b041a188921004362419d8ad6187a0c4c4d509b6060a0b8c17115ae082453e417183fe07f454341518b3218020a7c347064504e62ca812b8816049a048c51706460e2c0484127824e0f9a094c3bf07924052008c01104f5049e00883c4824b004435f411b80221eea086c011082d042e00887c48213004425440f180220b1a065c01108190326008819c818b00440d040c3802227fa05ac011145d02b600882608127004417e40918022226a047c01108fd020e008828a80f7004442a406780221432030c0110621012e00882988093004414b40398022166c1b4902507d60e841db403786fe3cf2019c249057500be01c807a80531ff428c819b0aae151a010c19f03b21ff2008c021024e04ac3b08049005200dc0928127009609e40178efb1392004427c8507079e10fc0198429024a049c0948fef0cfe079443e8083129d012e019804908522102024c029006e0494093802f105a27d2017c029142500ae290881e8053019c01b8061005200ac2d78932805700cc49b8429009211ac3a44029805200dc01585af121500ae014890d006610a47c180488053018401b80210022141c27c812b024a049c181830d005216bc340843f005e06a43a083950096024442f87b500561cca025c02103360ccc095812900960244047870a812300cc2148a22811f049c094877d00561e72025c03301220caa017c0330272032c02580c5016900a601980110a0e13e4095811b024e142c18682fb01260ea409c80c30e26042c084804b0376032404780cb088a17540568029005e1d0c388873f075a12942f485ed0e961ca432b84570dfa132a017c5d5019604e401980c9011e04ac08d8127005e1c743ac82a9029e17a42f687390ede1dc413281c30cae3ba2017c5d5061204ac08d8127060600bc38b814f0bd217b4123870f0e4e1ca410c82650386195c26587150dfe0a8c35240cb806604e406480910256049c39140c9825604a41a984e10825018603080011216024c09581290abe20cc01940b586a600b405a40c3824e030c2e6802d00561f2a060c5a31d99018601980370d023fc448883950b5e0cc42148e9a8093133c01bc0490926012401b8a47006600842168060809300dc283801109f211140248a3f0066008441d80618f9e0cc2024c02100920e440654049931a008406083090a0e00dc024840b0c1a0fb4049806101e2245c0648a4081e300cc21687df0f01018601080c100660124205859f006e04340788a41138201847ca893a821b00dc0198905122e)) (q (ReplayFast.packedGroup 6 0x14ce1ca8532869b0d3431540778c8a071c231826e80bb017403b45378df2036208dc59b07d2046c28644ad8a6e12b20c4c1891fbd17560d2861084df17bc13785f68b972b0457b815d156112961b083c1873a172a18fc3c10e8101ee290840b049e01ec18f40df8a3a0d2c81680df0ac90d8e28e87bc821b10241b1810d0cde00fc1e18364821b1014204810d03050d8e2438353030612941b1431186420c9c1df8310873f0e7c2ea40df857e037a35fc00b1a011ace80f87408d5f002417d44f589e613d420a46a988e60d9a34cc36506ce0e7423946838d06035a337c40508e5119622c8464871f012c337838f0a2e0d6a1c7c409071d19be2048f668ccb09d47c2462b8692012a2b5c46b0d8d11d61c483491e7d08162cf840908ea0fa20a7c51d040a023c1c4814e811f167c025808f08720faa265c56b099618ac0b28de48cab07dc15781f28a6719d47ac853288e711f4239437987060de4025464f8a9e4052317c3f90631138627081708c57056c265453382c214ca139c2730091178e0fe862c8baf06c433a416982d205ac0244217842e0122065c37f0a5240b41938eed019610521d3cd2307ee344a1a2c49f1efa3fba188c50f0bae0e9c1a2831107d1175e2878ec4868b0d14230804a8afb20342f844c9883a3de224cc3ed1fe5115e072864f0bc6143c4748f79083a2d5c0728a3f16c50dd628788e901ca178c32783390d86039428d850f11d22d7a0ecc3f71fa903961ba80e503b218ac2c0845707ee144c7f7865488af144c34c41d986ea115c0ec82d70932091c28e8b8889330b5c28781f3000a07e4273866e83b303941ba851b03b2115c07283750cca143c2d98b77173a091c0f9800503f2117e2738a5488af0dd422b86bf0bf61144002866e88af03941ba851b03b217ec19c865b08a2001452a41d986722e6c005849f168503961ba86650a1e115c28d80e50b022df419c8fa9062e0dac1f683e903b2059400286b283b3143c09a81330a6607e40c9857d03ea07642b340e588ae019c22f8513174a246448a80e488bf144c22b837508be126432a413b862e107409d44998672002c2fd853502ca0014527445f8a26115c1ba845f085a00146d18a5688bf115c2168f7888af019c1ba86bf0a3a2e242898b850bf61abc228c16508bd019e1ba806705ae00143cc81f90a2614745c284e714a50b5e332851d16e5019e1ba800505ae1994033862f1fe62942033c3750f320e140fc806708a207c428981351742059452c44518a1e0dd412381f70a36206c2898456822b0e141ed87e50992206a033c3750f320e140338f4d048e143c13680090a36002c28984570932045479585f285af0fb4033c50f07ce10dc21883e90a360dd4096851308a2175c1238799070a07dc22b80df05ae1aa411f835308ee012c2c38223060e019c2b3836b1f522e322ebc6651701114628783e90a3619941958b750a1e11421bac3750bae147428d8b6716de124c595437586ea3b042eb437586ea175a303c6070445175e2eb8513174e01f45c645d78a2614745c285810c560fdc1658a570bae2e147ab8b308d8b09d411145d78852000c59f4375844a19942eb8b650a3614745b78b6716e2143c0f981f90d8a2dac1ba83ed06562da2362c3f706e9175e362822502ba05240d5850f06723de419685350a6610741ca85f90bae15f42f9857717511b16112851d02ba19942878b7303e607e409a466f8a3a294a332c6c50cde1afc0ff86650a3a1b342268b668d9b19bc35f86c50cca14742e086af800a294a337c6cd0a36199436286d505da2dbc00580051686296c7bc833902ca1aba072c339065a0cbc7d48317098a0eb4072849d089219ba36ac6cd0cca146c5d68b9106ba3ae45a846cd8d8a07fc33284930d9a04d40ae8b2a8d9b1b14332849303fe04d40b2800514991b16332850f11d2146c2f18b5f06721b0e287832f0cb60c5c7e78b588d7f146c28e8b868d67146c52d469b8b42189234cc51d17091a5e1a988b08cd72e9c5c6866b06623e541ca8b3f0e822e146d1800314ad1a2e21382f08cd710742138a3f172d19a67a385808ccb193c2b785808cab002c59f46518776191480a84310806161c047464f8a1e144c4748b5a8c5f144c5bc43fd87fa0cdc18b46178caa195c2d845818136192a012c0ab0049026e34586690ca2193c297850f00020c1400181b10cd63be4317814d044a07dc13c86650cf616041a9842b0136185a345c651000a193a33fc15b104d19ee1fc83728ca314bc18ac33b0629193e28d85131605178628780e1049217a215ac2d3056907162f081c4878f0f1c03b45d18a3617442b483ed142d184628988a68c1b0e1c7f84601872a1c9204dc46b019d013e04d8331009e05322fecbe91766128c5f145ed999e34ac0678be68bd319140e48ee3095a17c22e6d0250b9a0d9a2eac3a3009517361c1804a8b970e84025438f871e0c822e4c22f1efd170e0ae855088e711cc02545c183fe139a2dec5cb0ba2118c7f041078682058408345af8c9e166432845ad88c204222d5c4d70751136658f819717cd12b62e1880c814b02943e341178b4e045a220c4410b550a7e096829e8177168c05d4457848e203a220c08d0d350f2e2ce87ee817b149405e432b8b3e0caa1a5c51d1d95099e2ce834a83b312b422041d78be613642f840bd8372) (ReplayFast.packedGroup 6 0x59e049804f1ac604e46948d631a7205cc6ae8167063632fa0b3c00302cd05ce0b3804f1ac6024c7d983ed0dbd059e6b1812b02ce05cc6b04189884e3dd20b9cc4b18ba013a0b3cd39002204546a341398dbe0f847db412b9a722a74694815b189621e46b086cd0126040e29086d8812734e40278d4d012602ec0818c4b0256358480584308257013c1fc812b0a4605e430184470a9104ae2518d5c8207013c6a68d29025635841fb8eb51aba040c20e81390852059c65f859d0492208c32a86070be504e609c8d47045a10c20b3cf7f1a8d04ae027859102ce351c62581fd07f2078c75a82250255059e2d3804f1896059c1128249197e128c2148d5d0c82180c10f4167809e312c1fc85911d6a04ae6ae8603025504e66b0804f07ee167411288230caa088c13a812b8be610741ea4115845e078c0fc825f1e2902d605a8d628213109c7a341039e8e013a05dcd631a9a02d60278c4b07f21b7a052c4e31539024e6a68a9d01260b2a04cc1f90a99024e02783f91895024619d8fb68113165c401404f809e024c04485250df102266a680891aba0ce4625812b145a3582044cd5b01260d1c027c0910272358c04c8cbf085a0224118804f0121026600180918112358c54e80911a72002c65f8231085a0262048c0891ac608bc05280911ab6093c0df40a59ac635340528a9d0676059a052ca9d1ac6022469c822f0212353454e80a508423582052c0891ac634e412f80911ab616541f384070126146405280b506aa0f242a240b5812614642a440a58b8a3c52044c0930122356c6a385a3141e060c0448011014a040c11e81890496090c05d81150a4a101405a820f009205cc1a485ad04dd04566258d47012602946ae80111ac2124c6a641038112358c09c8103197e10b40528d5d1a8e08d41ee4103800602266ad80911a8e283c0c18a9d0206092c08a82251a720224084cfa51ab902266a381031ab602440c48cbf153a312c04985191ab6024450783ed011202d2081c0911ab6351c0c180931ac602946ae81031ac2042469c8a9d1aba0d040b3c00b01c632fa084ca9d06821d3a081c5a30a46084c08181670b7a0b4430c8639052902963738d468127103c6ad80a50b36024428683e707da024c6ae8eb51a9a093c202826f08ea042209cc0051a71024e6ad80a50b36024c62581391ab602440528f171ac2166c1f38313077209b41128f6e881f2a742078d5d1a5205943158138881f029454e8d5b0b3602441f383ed0596024a09cc0a51a5202446ad8d47141e060c08a8d390496089409c8ec11ab904e66ad80a50b36024c6ad80911a8e04e450781830626103c4268fde8497060c50781b50496134c03586451fbd04e66ad80a51a8e024450783ed049e353478b81388313060c507855f04921fac0e48188822b091c08a81b48537082434740a5814a001421b8d631a522a742fb8d6103fe0a6c65f800b014917de6ad8c4b03fa145432c4437814a34a436184371ac2351c2fb8d4d18960824377865989ce35722fbcd5b0122351c50783ed059510de6ad80911a8e093c6a680051ab6024450783ed05962a72052cd291a72358c0528003197e08d4216804e8863000c65f41399d6a3572052ca9d02b6052c0488d5b044a08d41178cbf014a351a048c091086e358409c8d4d086219bc6a344379ab604e436a44318182356a1c7c4510d3e139a095cf031ab5026604c8c4a81273e046a64091825600140488225012604ac20e8a9d071e3dd46ae438f9a8e356c0058cbf0462358c1a3c59b0f49024611280931a8e04ac69486c71ac207fc37b8d29044a024c6a386591a9a04ac6ad80050bee358c21884371896178c5a58091068e0e3a2fbc12b044a024c2fb8d468d8f1b1c32cc6ed044a024c6a3812b0a4e17dc6b186590df33ffc6ad45f78462073e0058cbe812704ac20e8d5b0f8e06d42fb8239012635740028f751539024e4188093039d17de6ad87c703f204ac69481391a9a1bdc6ad87c70b46001428b8a9d0bee049a37bcd5d09ce1b0e0028a9c827304ac20e80051b462a72095c12b0d86351c09c81bf8cde358209cc6f71a9a34e40df8d5d0d86351c37c8d290a4a04e46ad46f982ba18aa37bc1bf0ddb13246ae46c3825606fc6ae8d39083a356c1ee8d63087632fc7ba8a9d009f00040278bd487bb3b04694801114923582095c1bf1aba34e420e8d5b07ba351c7bc8d4d1072356c0958d63037e34e41ee8d47083a35747bc8d4d0ccb1474458412b883a06fc6ae8d5b1a720f746a38f791a9a34a40958d61063617ec65f845100062a72095cd5b0b46148409541bf9a7206fc6a686f91a8e19946ad859b1f0119963618d610dee3dfc69486650dda3f92332c6c30dee145c20e8665043d1be60df86ef1a991bde6ad83dd1a8e1bbe6ad86e58b463e020dfc1bf0a32356c7ff86c31ac2357c2108a9d0e6a05e4332810088430cec372831687bb08bc1168d63087632fa10fc32f2012052a0dfc1bf1ac610846ad41bf9a72356c37381bf07ba3b7a0dfcd291a8e08bc3618d6103fe04d40aa85271896087c1ff889d062e19640df88168dcf152c6ad46e587fe312a36ac10b1a99145628a8f008d9b15446a346c79a9a042c6ad46c38a2a3c046ad466f9ede312a315c551189517de1f68c4b03f2002c3478cbe816b1f1c05a81668bdf1bd417e85f91e59))))) (q (q (q (ReplayFast.packedGroup 6 0x18c2ff868b0002073a031c1970d16145c771800100c617d475b808706d6056c7f8813103fa3902031c06318fd094e033868b004a17fc7c78001039e065c02385f51d6e0dac1b3836504ae3fc41ca839f1d4a3a8c46283310c0a16ec20e8276839f050c1498cab0496329a012c025039e094c03e8b8284a7019c01281cf04a60a845bb82d91f560b5c5cd8b9d1e2e2e5a129c07d17060c9412982d7172d0c9603e8b2e85af3ea42be8b9884a701f45cc852700fa3fc476c836b0c7e184a0e7c025039e048c5b98fab05ad073e012812304de12945c2412386e61dfc2e3402580ce0c9401281cf032e094c116812284a7385c70d848520b1073e15081970bfe048c11681cf1c5d08b61408638839f23042074025864a050c01281cf045a132c091422d8d16065c7cb8acd05b2021a0e7c0250d16143437880870bfe2c142e98b02810f149c2b5822c804b1a2c0128087091a17fc70c82d904a5021e34580870a4e17d40e782538a5e3b8a043cc7300c70b642e840258d160f3c37880250c5a17fc0fc86ad04a500960cb812302aa174406e83f900620c5c0438063066600922e8c527118232cc2b5c5811dc50c96033807d064a09bc2a0c1970bfe3274748857d1d6d111e0ad84470a9914360ad833b1f2e1a5478444af9182396a192c06704de00043c3868b0a1a1a2c23f86f1094a056c5818b05152612bc19288b08a1b12342ff85a119ee038412485e91cc112362ff8e64845b230458741cf8bea23047364067839e019c2a0822d091a14345908b1b0b862c52286c5ff17fa176c16c802b1851123660585ff163908b62a08067039e15ac116848d0d0a2e5c5bc8485091e0b645d1448d8bfe18b43bf8252845b12345b98b830d7212145c48f8d0a1a08b421d8b3a8ad7150403381cf0ba215ac0d885ff032e0644140851d060a3b8c71d45d1891a2dcc35c82d797120b5c771448d836217fc0cb848d1c3115060338541039e17442528b208ba3174430385ff18421214195848f177a0fb42f38c288c0f17fc60545d18bfe302c28e868b116230aa2a0c0670a8215ae0728ee30d0a19ac5d245418b42150228cc56b07ad0c1636f8f7d1f6d019e0e7826f00ce146428b8ee30abe0c1228ccbf71f560b646088f17181d019e03385171dc606c413782650ba2146452886b914b917460d8826500ce09bc0cb8191050214642af8ad480cf09bc0e785d10c0e2e0c5b986b91712019c7714607839e09bc2e8819703620644140884d1c2d17462e88b730d722e242fbc0e51dc517460d8819703220a04289868b0b7b3b8c70f455f86fe157a2a0c1b11f1a08940cb862d1ef6064226cc4d91f2e29b20e7c1cf0a8216f415085d1086e0b6430385f68ba316642e845bd8a82073c150862b0b7a10dc0d886b90292057474a462b8b4217462e885f7984217fc58f45d183623e341878225172e17dc0f9454183a6073c1378541054216f65fd8fab18491506150826f039e0c4c460840f0a8231dc35c8ca2854328fc195841d07da0cc418c839506d614fa0e7c1cf054216f431585990c7a05742ff85b30ba22c8a31ecbfd16420a0409181970c73079c0a281908c57176c2ff82ef1649176e5fe8fab185516f615081cf0bb6209c7c6815d044a16f40e4841d1e8e181e04d8ee28b7b06c42de81971741176e15081cf104e06c40ae85db084e1ae47a3877f1c71176e71d8ba50502065c0c842a1839e0a840e988c1060a157c1b5831907ee30cc7d58c00860b30bc7d58bfe8543073c76f8599104e0554182855f05420aea182c5db05b20fdc36f8e40839f11fc0ae826f0c0e073c590862d03f203844588bcd0bd60c120e7c6071db2073c072460784de11fc0ae8ed901ca16041fb85e70dbe32aa2fbc1f90c59026e0d8830f0135176e460852701363b8c76c8ead0d7238fa257c4af08fd174609a81f90266064c31985d08b7b06441408e368b5b016c01f457d86d63fc20e7c197036204dc0e7819080c30e041da83670a2e0184191455f8b0a144c2a4c2d520c114661bf8f10894b057423fc135088f07e40a5822513cd10de71785ff16ed10c67d58e9888431214215440f96ee38cc08b85e718ed10267f883a50c9d0c7618e8407881212921f0c15d09ce1bec0a543dd847607ca1dcca9f00022f5a1a4c5850ac50b762fd81650a690b462fd82c884df168476f425f83fe04da12ec1e11312261412e41ef872a0ccc2f740b1816207ba12cc36b0c21093e199865a849719140a58149044a06ac0e489cf0af5090e7cb8aa2847b167423f81f6839f09e40e7423587ee1dfc697421f8afa0722109c5990ca1073e0fc8eea837f109c1ec417b857605ec37a4167884e059a0b9c8c705ba417205ac193014b0aec1508610812705340a581ab02aa4174080863d0bf2176a027c093009e17746b2404f9aca02d46a6804f1ac6109c7aa8d611eb6312a049c0a51aca01140df8d6102e635746b185fb1a52024c22886c282e7029428b81731a52029404981bf1ac2358c6b28f8f1a8e3e640e740bb8682127a052cd4d017635840278093000a029205dc5d30175083e19982ba837f1dfc6b2416787223dca095c2bb04b20402049c093025614940b381739dc63592095c1731ac234e4694812b1aba057443c8c4a82e7024c290881f02cd04ae0958093009e3ecc1f681731fde32fa0b9c0030255) (q (ReplayFast.packedGroup 6 0x33606680dd0392368429c8dbe81bb369429c8dc2819b03342cc81c91e2e03743788dc6819b369446080c78de2373203bc02500ee364401f80c700022aaa063c025018e36343458d970b323e046c98341093e001c66540c7839e14e46c94077804a031c01f80771b3a0f146db40c7807e01dc34580f7004a03340638001078a2ad41a0849f000e334a063cda1018e369206ecf811b4101de012803f00ee000418a8ab080ef01dc01f80250d1614e4066cdc31b7e031e2048ee280ef00fc012831300ee3fc4460836b04c20c6203bc67b18b500fe012803f00ee031c5f08be7019a2f8c1da83951db23b444628bed17d617845e340cd804a0c4c2fe40c780ee00940638d9100e600946c983151556000c3338cca818f01dc01280c7019a0bec6ce40cd804a1a2c03480dc818f01dc01f8025018e36d42d080bf1f1a175c1128ab103ee000c82a827908d617b2063c5a1004e00940d888271f1a0894178837303ee0fe41f983d104f2064406681c305523b84076407991820b3476c4077807e0184293802500ee031c6c6407385f6363201fc02500f201cc01f8be7004a36d40128d9d10860ccc1bf8827065a05841ca8ab106c211e4240834c807f01cc012803f1b1a009428e80fe807f01cc012803f17c60094345804517d900fe0398079007d03763a38276807f009401f8b5516ba08a41998842807f3e34112868b004a09dc2d089e703f200fc2f48c5f0a3a0dfc06e8f89011500fe01284ef007e0dfc7c442778b4236846d285e913cd01ce03c8073004a36d419c831304a30c5c3bf826080e701e401280731b260ce419784270b66365c2e98d9480e700940398be9124a24a458c8fa906720dbc1b6832d065e13141cd841f1f1501ce0398b5b06722d74114c49f065e2ce42138b61033317847714073836216844138f8d044a07dc4f382790322064c81781c3033201cc2f482511346370c0df8fb7084611bc2368335045109467d482ef0b660dac1288dcc839f1a2c6cb8f170de2365203cc02500f201dc01280f71b1a145c07fcee30d16365a07bc527004a031e27b8ed880ef009403b807984de364203bc26f0a263b8c6cb84271e8e1dfc6ca407398b60fe401fcf8d044a316c37589e6806708342c48500804b00941558025007e00cc05f807303ae183472c407380f201dc27d8315017e01cc063407980f202fc0eb8c8501ee056c43c84ae81ef01e405f81d700022b7a03cc31500f103c61b58f0880f301e47f888c106d6000457d863f150501e657c807709f602fc039c38700e501de03b836506d21204078407787460e7c0788256807f00fc0198025055601dc03c80f7104e057417d8e5681ef14e416c8fab1d26174c74a40799776170c61040778556074c16c8fab11823a7201fc033004a01f403b80f7007e01e45dd8c0918423d540ae8879184501e634881b1072a0c3c1da8e56807f009403e803300ee03dc05f8079179600fc604407983620994413814302ba172c0018d0c807f0e041da80ff00060d9c12b8079007d03de03e81cf01ee14e461082ad0d21073e2238e2f0bae2fea07bc0c7000614e468640c78a722bda03bc025006601dc030807d04de385a03bc077118209bc03e8c7717f638cc34887e90c7d01de03b826f054233b203bc07702b604d40a488c1088e06c41d840a98b160eaa03bc0030a2641542428ed915a100ce0128033018e03dc05f81d700ee1a2c14081e503fa09dc0548539039d09de3068c8883af0e041da85ad06cd03de1e7802503d6075a03cc8af01ee01e20ebc03300ee075c14081431f5607940fe8293039e209c29c8bb684933b8c64641d780ee0a047d582f1083a07940f381fd044a02a417181c9191102a629c824880ef0a0429383cf05b23eac2c081e51dc607e40fe86ad196500ce01280bf00660e041da8367007e016c012803307020d9c240846b1eaa0ed41ca83cf01fe01841d580a91da20cc4196841d0666130419183210a1e026c03b8c328153009401983b5072a23140128033076a0e041b38481079e03fc1d58061072a3b44196833304ee0c8c5da8bc30bc22ec2019c1d7006602a433d80250c1a386c2528e60815300cc0548c87094a31ca054c03303ae050c000829308fe1a2c3788c7f0ba631f2019c78703ae00cc33d868b03a6001c67e403383ae00cc0008a7f02b61a2c644824b015100ce012868b0de202a478b8c41006631f20ebc78703ae0b5c33d832517ee12946054325828606c4413830f0996000c67b42e39cca1a1460842d783ae1a2c05482d7049609dc17142d7977e09de0a181b1104e0c3c1498249800630f20ebc78703a609da019c59901c200cc1248285044609d40eb85f10be6186c21a80f106cd09de13b868b0cf6304467e867f00062b9a13bc5270d1602a4771866d0a4e1bc42c040a9988631fc22380031511021e07d80a880c73b8c736402580c6021c13b802505ae0c942d48b770b862e5a16bc5171dc616a45bb8fab173909de031808700fa2cbc03e802500c6021c7c78b9702ba21e43bf8b9a810f0094034c51d06fe40b43a0846b072a01a2033ced30e81018e012806700c6021c2d48540810f019c0128063010e145c77185a90abe10c4718425383fa04c611781e2810f01f47c7854080c700940338253032e17fc03180871d6e0dac1b38ff108d638dc1408ec6810f) (ReplayFast.packedGroup 6 0x28604d80b5004a051c091815902b602820a3c025016a026c0a3415995da170c540414782b2056c09a81f901da279c112814682b32bb42528ace8247048c0ae8fd30b863262091cc9304a63a0205ac0b500660094426812302b2092c001815d0ada340a0acc1b10d720c3c74040b58066009405a859f036205240ae80e59dbe389205ac09b0066167c01284a51f1a08944f380031a0639f47ca85e91d01026e42680328127180c43640338066009460a80250066024c739815d013639e42528e230143092c0ac409b812639cc0ae84a51fa6388a049c0931c463eac04d8e788127024c04dce750a2603942c286e30495024e73c85a11cea3e040498e4b044a07dc0d8882704f2064403bc155016900ce019802500ee305c2528bf90b862ee203bc07703a6307203bc427126a24c40df8331065e0f54237846d075e113c3384033804a00cc04d8025014201da0acce7d0b863252094caed0006340a050c0ed0246028412541238d0a39f2076c6851c4901de3bf81b100ee0c3c712409b804a00cc04d40e586660cb41978395083a405429d81c681bb38ac71480a598ba31d2050c22d050204bc0f2409b904e3e340aa82250efe026c05085850576072480a81290b55028671382d91d09026e03b8e27014a38aa019c4a50b42026c4138f8d02b2055c1128e7d13ce07dc0fc8289026e064c0ca803313fa27e41128e7f01423a04322821e814306fc76886df046611bc23683971e85026e2d08513104e3e340aa822513ce07dc0fc8289026e064c04d8ee301423e047298e4f014b109c107832e8143029474281091d0d026e280858d041901de7d582d91d1501860018a6a808f09bc739403f84121fd2012c07d00c200940238db5007e2ac43dc8539072a1d046ce403f800200fa023c061004a011c695802500c200fc1608db6808f00fc023802500c2149c7d58dbb1dc618c42c18c56808f00940308d9100ee017c695403f80c200945f381b1007e011c558809b0cea36d204dc02500c2144c77184ff1b75011e01f802500c22f9c0d880031df2333a01fc02500c2364401f81cf1a5500960128689004a122c2a986810186026c160804700c20acc08780a10d262cf2050c5e3193d011e04d8061004a154c340848b0582017c0618e30804b01f404d802500c2011c6a783c51ad1011e01280610136011c18a83b88137026c155809b004a0184050868917ad0286030802501361a2406e80e50142166435c8d6c81bb03740728681039e0e0470b40e585f6353a06ec6891a921684050c5390141026e03080dd0136154c340848b0186039407684d900061a4c5e540ed80c2037404d848b0aa61a0406180ed06fe2e0a076c06101ba026c12880e58916154c34080c3039e0dfc70b40dd80c2026c2a986810916073c1ca80c313a603740728b970bc63272072c5530d02122c06181d3118203940cb85e304be3282072cb9d0b922e6a06ec36b062610dc4608e33022e0c6204dc02500c2037403e809b17ad0376012806100fa2d346a485ff0b42028676f8d66813709445a64079947e14fc219843906f1018605086890142037403c80610386075c693406180f2028406e8bcf01360ed403083951a5a231465c80030bae2a5a04dc0dd00f2349c04d8cb90bd634bc4608d2d0946311a04dc07901ba349c0018315152d01e60508079079e07aa03cc0dd014201e40b0860d1aa501e606e80a100f22f4c0d8882702ba354c6a888e30b0a144c1ca86d280f30374050809b01ca000c5e2869317a201e429c8bd881cb0c54532409b82860c5429c86f11f1a026c072800301da1dfc6b740ed9dc6110476c88c11a95039655088c1154903360728aa08143028406680ed0aa60e541988429008e001c2f240ed81ba028407680691a4d03b606e80a1046a0dca066c069014203b42a983950662107421380cd17c62fb44e981d317d103360508f8d044a0332076c0a101ba2f3c69380a101ba209c0aa82350dbe34c407685d31a5a16cc69740a18246093c09180a101ba08a41e28b4e8453028409180dd032e00041e2824282470284091855309160b043408229072a0acc0878331085233e2114c1230d020dac2a983950916028416082b3021e0c6419883f9085230fa02fc48b0aa60a3402f409981323cba091c0dd02462d2459486cf0bee2d4a091c0dd02c231242ff85f51aa223046aa40e59e2e2a92050c2290d020dfc1148553072a0284198842701ca3b8c0918b88845303740508b171f1a03947718b53045e3b645a340a18452093c11486810aa602841b583950662109c12885ff04ba30ac60586f10ad5097612881d318220c64460829c8453028406e819704a217fc5ec88c104be2f6a0e7c48b04c2154a050c25d0aa60e5424581970662109c21480a1039e08a45e440a1832e17fc2a98395091602841148c0303a62ff2130c0a1039d097606e85ff04ba2f441378bd884bb065c0d888271f1a06440ab822504f218b44d6825c84a3065c0d8814d0322078409b424f86fe1a020e7c5a1051a073c26e8626845306c402b80fb0eea06420e7cefd051a3d9406c40578362015a0e1c0dd02c102862458efd051a028406c41618de20dcc1fc877f189903761e7806901b903fe31a8ef081bb01dc14080251f56079c11280dc81ef0ce412840ed83a6372446082bb049e373206ec2f1083a))) (q (q (ReplayFast.packedGroup 6 0x13c16c85cf0016341a10fc071009e0b64728821f05b23a3210fc2d9050207940fe8e77150e2824502851d037e03367718e8a80e301c478180cc83af0dac4d240cd819a01c40eb856f154a3c241b589a51aed075e0eb82fb1aaa17046ac884d1aa1075e17d8a9a819b01c406681d7043e165405a421f9e120dac4d283cf03433c24165849d06760b6420c8fe3065e291452181fd07320e5c0d041d79e060a0416c81d7043e39bc242884d054a4154731825308ad087e121821e83af0bec0eb40cd9e06111a038c2fb00e203346a78227001633040718d691ada14e46b38f171ad607ee0ff8076819b01c417d80cd001607ec19d80910cb608ac29c80b319863c5c663422b816633120fdc78719790076346834102ca3edc00e40cd95361a2c29c86f1019a2a9a059cf09054e0202038c2fb001601c416c80b305b20c5472d850319ea207c1dd8e5c81672bec54885d307762bf2038c00b05b20a040f281fd00e20c5411580b312d225940df85d319f902ce7d885d309b501c60f281fd03f601c42e78a7680e301c4546401d868214d400e849f016506fe0df8ed11f6e1b7c236846f072e0cfc365407181fa02047f7842908da01c404b444782e21062154c31515f108ae64584471941089e54f833b1a9d058e57a833b1ca903ae7378e5f103e1a2c738408583fa078c09b81350d1e021411582270552058c25080ea8047008c020445188d61a0a1a1c343089b059422044478b9e3102121c2a5090a090c195444588ea18cc204444180ca006a21cc5850a9110de67786f119d110d619c8d1a8863002c685442b85160cb2211c10f01a1087e10f81e481e711ec04180f285bb0ce416e44138c6e1352175c77f0e320baa207c137032e117c5cb4409845a163c1a542938526151a202c33906762bb21f5c36f08e10f466d480251b01046e243811a877301ec1dc43c587f22eca14bc3f7052d0f0e3c485f2877708c42ad43b98e8208dc06f831f0755073e0e78dcb00fa36b21dac7f31e6a060a09dc33b02750ec624383e907d6116422284d714750e8e1a9851086ef1a0424582b2839f073c6d08db706ee334c3d58fee86ef36b40058376873f16fc28843818aa60e547f141cf839e36b202ac06500a9073e1bb83810b52073a1c0c31309de36dc0338dc91dc6372a0e7c07b0e8208dc06f831f00120eaa083c00b19ad01ee1bf81cf00f5004e0098d8f020e0e046d58db3071f03dc6cd43819b560c946cd410780260c4c6bf8dab0ce636cc7718db1020e36a462a8c5d052f1dfc6d741079b660c4c3398ee31b62041c5578159000233347ca8be48207101414b4013820635ec1c78013071e35f41c08d811b16196c3bf8d86871f0e046c0851d1162019c6c443818842362a081c0251b3200941c08dc51b7a0e3c0818da70672130c630438f804a36f46e28dcf071e16cc6d3438f804a373c6de80250a3a22c46e88c5d18c10e0601280c11b8a00941928da686fb0de434c425186fe147423a8251064d0dde6c280251b950d8e1a0836280f701ec3a043638a660cb2163c2c706450c4600082fa821b0e04086831107690d361bc8364859f1d0429482cf10850c9619c813b82760cba190ccaf0efe32c218ec19700690c2e1188fd885d7083464142e383fa3292079c0f301ad0b5e0ff8e068507231c17082fc84ef09dc0fe828285ab376c5b28c630bea35ea166c2d51406158a14dc3ff05350ab61f683168543121c215429d9ffe3a3a149c26b0a8900ce5f9803317c90a0e1008d8684ef31440ff8c6e84d308bc3c1425d93ca09743304265827e20740a0426182623f4c12ec1f90825094e0cb8f5e84a31014354421389e6084a10fc1df043d045e18981168487101418e423586fe0d8a06fc37f01bd032e28e80ca84670ddc193422d86fe211202ec3c300b9073e1be830a825f142c141405f80be073a096c12d025d08a671485911c55088e2cd83ba842711dc10987f2843f07f410c4213896a04620b0c2131ffd04be176812f004a05840e18aec841f1dfc683420d87f61dfc72841e99dc638aa08bc4a9022e0fe4719412f825e00cc000802503861a4c0038a8e825f00cc012826f038604ba0f0c77f1ced075e16c8e6883873e5c0c58264831b109c2148cfc82c30004019412f80022b3a094cee314e502867718af28067009401980a1177203b60fe818c814300cc0d88827029a063409781e10321026e7718ad8813307a431980a08067026c012803301da2fe2019c0250066013c06e8f2f03f20a342d0844d1ce639f476c8ecd0c9639341fb80991d02191439640999e5e07e422681d9013204a2095c155104d026e426809a81bb12242ae8f2f1dfa0a3434d8269014318dc111409b804a00cc027809b182a2fe479781f9183204d40aa85a11f02301c15d83330efe196c60d409b804a026c71185270cf20282036c06d0255028677188c101b9026e0128033009e1d1c77e4077826e01dc09a40619dc62bf2019c0330142018404d8147088e05820cac5fb08a105860ad8161032a0ec42a641958b3e1484205838f17fa15445de4161976e302c3468bf6828f167c05ac33b065e10747e682ca80c3028403080b501361dfc1d8844d179a051c5fe40b58142009404d80b482b3167c28e8475040a049c202808e80c300940508060828f0bac6144123909a305a05ac4a5182d) (ReplayFast.packedGroup 6 0x740638db3003a02cc01c8a3b072a031c0df8da71fc6090a01cc01d0166031c0df80f70b36002c01c8d27076e3b7c6964039839e166c14080391b4e11ac1db80cf073d03de063801d001634cc1408cd91f8a3742059c01d018e36cc00e80f7018e08cc6de80b3020e3c5c11b865b0676090e0028aba846f002c66a410781661a2c08340b3846e3c5c00286f101662ada11bc68b0166001455c4233803a03dc0638dbd046608dc12185b30ba6373a11bcdbd046608dc121c00b19a108de19c86e1065d08ce00280b30cce2aca07bc01d018e06fc6d340c7818e21340df80c7003a03dc119859f046b0edc6d54233803a366a07bc07d018f00740df80f7018e36a400e81bf01ee031c0e981a7839e07346d840c78466031c46081cf000a2ac4784836b0a26161421c86110ac241540d38302818f23040e9868b018d08ce6ce81cf0a263b8c0e68da481ef007407b8dab003a06fc07b838e845736a419c8297062d03de002801d037e03dc2a98395065a0a4418a83411b3d03de00e877f037e08ac07b8db51566138c6e040f781ee08ae0e78d9d1a4e367c556828106823dd40f38fb7083a08940e48da4837f0bec0df801d1b6506fe27681be83af002c66741bf803a06fc17d8db2837f00747aa82fb1b5231546d7900b00163332042c47501090076002801c828f180c08040a58852109c6844085814a021207fc51906590296421852906fe20242398406810b16a403d88430a520dfc2048809096618ec11a83010d6501c623a88430a520dfc204844501fe202200ec085003a01c4052814703ae06fa10cc2e5062d075e0788e2d054a3f7424c8678837f385403e8e20828f2b3c03e8ada814b021400e8147014a075c18a81be83af1dfc71040a580e200740428147014a075c71184e31c51075e00e8071070238d4059800b19e1029670a8e211c2e154c1ca88c50149051e5668acf028e2b443788ad6814b002c6744085810a042c042802b003a02140eb80a505f6388c71584271eea073471241d7814a389c290837f046e1d041d58233063e0d2c2b285b903263e047af81d6814b2b44567806715b10216042801d014a01f47148acf18ea0824273884d1c49021600e8071010a029617d8e2c810b1474771824f01490076042801d00e2042c115877f0b2a0862115c5950745089e1a08e4c8433395405a8af483df0d0473e401d810a07bc00e877f01d739ec72f831515fd00763bf80eb0b4e3a242e9801c81d71dfc2d3851b103e1a2c0758315162507be04281ef1eaa0bec73d41ef8b4e3d540f785d300d2007657a8e8f003a073474141ef9eaa00ac74480671d6107362138ed103de3eda05fc00b1a0902a629c8580810b15bc0548af1140a282403880bf039a002c6838085192d07362f18c9681b32e4c7718b94815301c417d80a9039a07fc243813503c605541128ebb02a6002c13c80d907a60b7a0e6c07d162239bc078c0f10a1102a617d80710152073410c8c13184e138c53a4219981e308c1618372839b1a041b581cd03fe08643788f0914d90866316868916390736340836b14e23c2460740a98ade02a20d0ce6b1716086473340a981520bec7378b1105963a7c1fc80b300163102054c56f00e21a041b582fb0d1202a418e8f09170d02a657d8ae50d163ea42b58b0e80e302a478180a900e206840dfc77f1c5906860548071028e06840df85d3039908661c38610839b388471a80911c9106fe3bf80a883433d540b8c0691c69051e3bf8ada815302a4038817103422b3c70a81471c590686038817101522b3c7148e2309c638520b8c171015201c42768e2c82e302a40388e2d0a3a3b8c052ce29014a388a054c1a100e20bec0b881bf0556086428988e320aa0e1c26880a9034e0c0c0e68e428153144c2b28611015108664718395085506fe1138e470432064c0cb8b7316f606fc12c8f08844f089c09b8133109a1382113c19716fa21340df417182e2065c5289055090a2b6a10cc1371dea08620dfcb7906ea06547ff8b7e834301c417d81a118022fec7dc865b17ed068603882fb0342385c0df8ad08343089c1158243034241542358081001610da0d0c1a11dbe166472384e31c41068614582530cb62dcc0d08e1884a738e470e834316f9090e12184271da23edc1ca83330bde0a2a121ce1f09c63912115ce3f09c6386a113cad7159a3d1c2d9842715a62b6c0e98ad8814b0294715421f855a0caa0ebce3b00ce38ba0dfc117059506861a0844c82e305c409b407180e206842b78bdb0efe2f720d0c071034206fc3bf8c1e837f0b6460d41a180e206840df821f03ae165405a8a74843f075c03d8c1283af1214460848f043e121411381d71e11089e53090550bc6292a10fcc0b176e1a3453441bf834201c43bf81bf184e146c40f821f012230da10fc00b081906fe0df82fb181106fe14081e503fa304c033802b1785068603881a1037e0b645388f0906d6269461a41bf85023aec17d8c0e8343068416c8a7105860b2a0d0c2811d7630d416c8c0f184614740338ee3186501c60d08f03034201c402781bf043e39ec02785cf0861087e3bf81a0837f1dfc73d828103ca07f457a85a7142228540df85d31d1d0686038804f043e0f3c16c822704560b640d08af08457167c05a8af0844f0b6474682d90b3e3b34728421f80e2013c10f82d91cee)) (q (ReplayFast.packedGroup 6 0x1ae6be8d8309d635fa023c01d1b16374435c8d9880731ae46e8401d8b46077c76f8012802b00e400a801d008e01ac0398be7039e2fbc0408be480e701ac0238015003a01cc6ce81cf1b3602046d34073802a01ac023801d00e6075c0e7800b199a020466c4073802a01ac00e8073012e168c0e780a901020232054c5a3039e34cc6e88f490ab60e5411281f70caa206c2678294812f168c06e83a31b6501ce00a806b008e36ec216832f06760014558406b803a00540e781f11b4e00740238015039e01ac04b80a900e5025e2ce8da9011b3b7c11a406b839e07c403586971b7901ae6d4800502762aba023c015003a011c0e781f11b4e02dc0354073848e167432a81f703e2002c40d82950be21f9417b82f9036e1174173843f02fe135c29e857880d707c40058cd8808f005400e80471b4a002c66b81071ba1011e00a868b1b361a2c00e80151b66168476c88031b5e196c19c86628073005400e82fb1d9e36ca00ac015008e307c00e8039008e01ac00a85a3180e0edc091404780d6005400e80390b46011c76f8c13076e30b2023c07d0071005600e8039008e002c00a8799000a02a40fc806b1ffe01cc54784e70cbd01ce0f88e55018e2bd414d8c9a802b007401c801501ba168c1d18e8f0b463b7c1d180c71d0606540028af4802b007401c80470b46005403580731dbe002c67983251a0501ce00585a31dbe020467f83251a35005600e8039008e168c0358073009e3b7c00a842d1d020c94729401581fa1a8411287c7012e0cbc0fc8005026a101400a8adc80e7168c0408073085a3b7c73883b71d5501ce2d180811e063b7c08e8d791aee35cc0ca8005155101ae00e80c10071011e0358047017d01ae00e8039008e10840d04047803a00e4046810d00d603740238e8880d7007401c810d00d6107412381b504f2046402780b30f320e14067846b0fe601cc727823d08161b1208cc247036a1e64002838500fa08f414a827505f20b4c173905b030d04360868119085a3a1a08cc10d1d12043401c8073909a0014039410d811a007401c85a3021a0ec408c841d085a28fc7584119823235d408ec5a30d4208943e381b50caa07e414a813505a605540a94119811a1214195881107da285c1b0410d803a00e421083b91cd502ce12381b504f20014067846b0fe60fb41658aee80d7091c0da818300d61f92023c79900fa121c1098309008e046408687fa8153091c0da81f1070a1e642d183a30a220a5411f81b70fca17c425682e681030a940058485076a20443238402808f060c3f9845904261e64123823d0b8a106a01cc0a9010239ec01c80810152007408e81f11cf100e60b980b3015202042168039003a0cbc19c804682e7020405486be823b02040548e74816702040548e7a8103020401c80a9000a29ac2638bb8810300e4054801d0102002c0598d0b016f05cc45840b3801607c468281731dc502060548081003a00e474781bf1d0d020621380390102002c01c80a9000a368c5474081884e047404086530cae1762040c4270102231424f80b307aa11bc2368397066e0cec07e83f9016d031e0448e8c815300e400e80a903da031c612859d0a723b7c61040c783de0cec07180c683db07b40548039003a07cc11b820d046508de002801d007202a40f681f30112090c82d82368487083429c8e96846f2bf474e829b194508360f8826f01123a5474e8493194507ce106801d007202a40f982338016344a106c005007202a400e81f3041a1ea474f8aff05363292106c0891d3e2bfc0ca8e9683e7002c0f9826f000a2a44686808905ba34420f9c05f085a08344d68279000a07cc067860106610836216805f044a1a8400281f384de2a7c6b38195011235aa0f7c00514d907b60548039000a0aa2054c0a90072007437881ed0016022469141ed885217ac0f681ef0b3a165c3af83d483df05cc28841ed8bd605cc7ea851107f2165c65a40a9815200e400e81bf9db205cc0df800b03e209bc0448d190b6634820dfc42705de19a20b9c6670bd61602059c42907aa07b4197833107e60fbc19a839908e102a601c80b3003a05cc05488b082e705cc0d0c00b1a3d05ce33385eb0d163a943d48eac816700e40598ee301531bc405440b38072007408380b300163472059c42707aa3d1c05941078cce17ac2c08ed881670fe419040398072041c72581070072301c0838039016600742ce8267000a07e456e84e71dbe3932059c10700723954727800b031a33cc729811d07aa07b47688fb7089e12544ed8399072e0ccc16485f90dea08340598e4c820f00e400e8107181205cc72f81f11cb105ce72e8e5f0b42017c6a7800b19ea10b43508225066207cc1ca81f9000a09bc471840e820f0074083803902e607c4123882303f20014316813703262ba427381a082e700e4005878719f1041e01c800b01ef063417840b3867a0b44365403981660bec01c8e7a818f002c5e540b3803a199417d801d1d9a02242d08e8d1d1e317464d4073865e07bc577406d80da05ca01ccecf003b007401c8d8f0072007405980731b320cac1f68eb5109a364a039c01d0072363c00e803900e502ce002801d007206fc6c68aab06763644048865b1b2e36540058f171996199c6c94039807200745f2801d0072002c5e382fb17c602cc5f3807d17dd02ce1e28fee8073) (ReplayFast.packedGroup 6 0x14ac7548a31146a32b418b83d707aa0c641fe8583066a10941f540a180321a4c02a809b8006347a040c08101363a9c2518cb08137045478b8eb08103020408a808706720c5c1fc881f196d021e40f8eaa8103006439a802b03f204540f2827b010e32da030c01900c2020402a8e9a8103329474b84931d3d018608a881f1d4101560bc87351e1a087413a8100805705e40a34019803203ac0158acd00aa018456885a9159d018629283050135015600c8adb0057147c015801901d6018402a877f0b522a04578820102620282030c02b003203ac02a8061027202841278081050207940fc80cb1fca04ac09440819dc62a9a030c26100c101567dd8ee315cd00ae075801915d200ac1308fff162500ae00c80eb15d209845458aff162600ac40f8b10805708041fd84c102ce0794045846b04f2036c06b40198a3e00ac0408055003216a403fc0cb0165006604082a5003201540408ee3018d015600c8081005603ac70e8e1518e616f462e807d1c2d0066015808101d6015400c807f0b5202ce1bf852910860c9c20a84f509fa3bb431a835b06c204141a5407f81d600ac0408055003216a4065401981d600ac0408055003209847718c98803301fc075802b0102015412e8261019a3dbc03180d91dc6307400c82a51eb6054a03fc0eb0056020402a800704ba0984031cee31a110156059815100aa018c0c18201176e1ae4124405580fa154c06a839500fe2cb402a8bb680ff08040f2827900fe3b8c06f415182a2061c6248fab0491061e1608c8882a3054403182010307079409882811dc6355a031cd551f56018a0a8c2c109160354100866103ca09e47898cf881ab01f472d868b00c502ce0598e511906160c0278e510402079413c807f1c96167c7ee84891f96189431a82f280ff080409884c107f611ac274808b01b6035407d8151036201fc41341519822054460640b38d26320c00380b31ffe060a059c00709be33ec0c18cf919ea0f5416d8f6e810303ac04080b3015a3882059ce2d010302cc04080ad1d110206059802b010204be1bf8529011a210c193835b063e1ef2040c0b3010209847c080a91d1d02ce07581871cd602cc1b18e6681673b7c0598c13015204ba059cedf074a416436e82fd0356134c17085df0165061e0758e54830733f467d83df187104be35c8e7080571dfc0c1810b030604bc0158e49060a38d20c1c77f025e03ac710412f8efe04ba056c37f015904be0758187029a060c167812e830f1454075814d03063c5c73880691d41060e72a802b1d1d05fe72f86df1ce103ae28f80ea80ab06c402a40eb82fe0a94075417f82fe03ac71686931ffe342c74786b9000e307a0bfc31501d62b6c7ff814d1625054e7118ee31f7639e2075c0eb02a605fc5688ee315fa05361178ebd031e05320bfc15301d60c4c0bf8aef15020bac18b862f066610141b590190dbe0aec2c281770ac211ac5798175061a0ad40a8417f8cf63b8c3458a8882a703ac19d8153062a324418b83ff03c1054e0a980ea82e70bac18b41538676130c19784270cb63b8c27c414f829e0da2075c153062603aa0b0c3a50505054e18981610cf6054a0b3c4191551058664d81630985054e18a8a8a829f120c141408787f207e480c808b08d6036c04380d6828b0fe40f2827908a2406209dc6931a1d04be40f8e70821b05e415d405b821a238c02d8fe682472224413411d857609ac0804119819204f2086c12f11c63f9c7f59054820f13240e440f39856001c68c40df9cba1ae460440218a4a0e440d2806f1e7615940108184817b02f41c885d4818f388c1828e2a8183031413940bf918e137482e40b7860a3a2a049c3e320520b32043c0d3055e1eda040ce8306c62bd203ac2ff01e5011e102814e808b01d400a40399b0200ce00480148037005400d8bdf00720094019403997de006e0238015003636040438dbc8037006c3bf8039002a362a01cc01b039e005401c80250362011400981a70b2619140494045807200940408039004a006c0d88593039e191402280931b55011601c801b004a00ac6cd8047045500e600d8015008a00e400987a91b3101162e9801b808e005400d83d1016e005400d80451afa361c1fb80bf0dbe362205fcd870b3235f476f85b31b0502de00d8025008a36bc6cd83f7016e1b7c6d840b7804a36bc1fb8ee31d6a198a022c01b008a011c00a83d0810f00946d44045802a021c0228d8900ce35fa022c045003502ae28e8166810f005400d8025010e025e0098f8f1b1d021e00d80250102009418986731dc5006e0238dbd002a362c04b801b039e369c6e786b91ba216cc6e2851301523b7a00dc0471b7a01a46d94019883a089403280b70652006c00c81450156021c02840b7844a019402a8053028a03ec3798016815302a41ca82fd118e177c0d580b39f7e0402054c585065a0ccc36986f50356177c82e4097802a025c009905b1b31025e00a8013008e37440e781cd1b7901ce1d085850a26040415d846705460de435b85cc808f01cc17d8046811b161406f4073808e005403987e71afe020635c8db080e700540238d8f0dca004a035c2bd1475011e0e78015008e01ac11189cf02c101ae023859b1dbe14446c581b1002636cc2b6814d19b2089421d86c9077a09b41be4047808e167c76f806b0362009400984ff1b61)))) (q (q (ReplayFast.packedGroup 6 0xf92079c0f3021a2b2c1888dec821b019c079810d157a093c54c410d80e2019c079810d049e154c1ca88c50006336a086c10d1a6d03ce09081190d16021628d881f1c25019e0428067022e2b2c3bf8ac707ee196c19c86df1586144c0794117822e31c4090c77f02330f3c3e88372822f0fe47f781170006339a08bc3f91fde000c1fc83170d9e0ce467281d319c1019e04281170a361dfc40f8ded00ce384a08bc085022e2af41e7800319b61f547f7411780e2043628e837f1fe20b1a042c071021a045c78180851c2216a46f440858b4e04645658ded011a021208cc5a9090a0aac632905916ce17d4307801a822f378c7018ecd1eaa168408acdff1bae0a0433b8c68821b043470181118efe37fc63487d1062e0ce46fd858304de375a086c07d021a382476f85150b4638446ef8419040231c2086c339062e31c41ff83b70b2a3842082cfb3069e1bd4231817a80e32b14038810d1bcd01c60828df31c1a0dfc7888070821b38340828dfd020e0dcc6f9410787ee0152082cdf300fa3832079cee3159103ae0b78fe511d200a40808fc30b6e09aa072c15d02b62c1a06fc3a109060da206ac011025a00946d540cd9ba6375c6ee82ef1bb103266f4867718c9022e2d4806919bd018e3bf8ce280c30d9c7f4836480b31dfc6fa40558efe382a021c14b0df604d201ec14b024204d2015cedf160d00862c2904d20960ccc0aa832d0ed2052200cc08901190046008805b00321dfc015901d0031004600880190efe326a00fc5d3175d004601e81a50022007c00c877f1d1e174c00c4011807a01bc0a180210022385402180551c46109c1fc832f1d6a0cec3748e2480ab050c01080111c2a00642ca80e5003216541db4043828600f401080111c2a01bc00c85a71c5608a402a8e2307f20164021860302f22b3c19d8fef19d609341e14059802200f40a180211c2a015471184a31c49015600880191c56148c7ff4043842a148c0648119028205d410b403d8022018401e80110032148c02182a50115010e0088e2c807b0064291801100c200f418285d31c5500f60858e2280570064291802a803f006429182688033007c02d851f00220064030803d0056010c63b851f1dc6033463f84271ef2019c63940438022007c02d8061007a147c015804300223b8c71f8e3118ba3902021c011003e016c0308019007a147c01580551dc6010c08b8317067238ec71c8c5d1c5d010e28f8011015a385c70e8c5d0b7900f601e8011003e016c00c804300c231cc28f80cd0672087c640403d803e01f401e801f00b600440308e4280871414042403d8022147c00f805b0032018402a8085007a183c008851f003e016c00c806100aa38f42498e46807b00443078e2080473b8c582401f80c6008c01e81a5002207047e3806f04e2087415c801f093500f60e0801100de09c410e82af057207e40d2803d00860dac02c80d481b3106402740598832016402740d5802231d4714863f1c29008e0318143004301bc0d28021072206e47a98022803f007c01e4081860e3f1c13240638022018471480d51c2a018c00c8c750a3e124c71280811c4d0356031801100c200647148c750a3e141471280d51c4631740f440d5802238a428f815919d63ffc71585fb1f4d018e0088062819b31e402a8c7a805700ac008c79f002102f610583dc816f0a2412089ac8023004406680b7017a32d464783f70a3e22c436f8cb6819b02dc05e80a10a3e1334458867b1cde0fec0bf40cb8a4a04ba05ec011099a02f428f80030002344c61388b103623e4c75040bd899a329426680bd1d3e139457f40bd899a397c05bc0ad014102ce08885368143004464d8e8d014202cc7448a2d09260ccc0b1810d1d0502ce72a80a18022326c0508525016622c405b40b38a4a22c462e8e8e8143133473d4021817a0082045c02b00c200647118e271c2a0bac0408eb51c4900ae030806302e2018400c8e351c86320471084c307f20ce436f8e3d00563922031ce2d00c3147c03080ad01161a4c030801904c2000c031408b80c21a4c05680190006342a030c69300c2022c00c814d1dc6000c67e408b80c2022c05080b30b3e3ffc0a683b7174902ce0a68ee3174a2cd42518b9c8143022c03080190d2602840018b408143020400c408b80c2006404582a501421a4c05980cb067216cc26183208197000c68a40b3800604ea050cfbb01420a040f281f9027e0554413824b00022f0c61284a3185502867dd80a103c6089477180b30196033419c8fa909860dac3408c4e819b35c40a28caa819735b41ae8e94816702cc740833902e502ce73c81071ce502860fc81231f761a4c0fc813f028205540c9811f01420ce47d48f79065a0c5c29a836d06de112426286570cba098a050c24b01e5022e7dd80190d2601840408ee300063472040c77f00a9018603080190d26000c5a2406180c202047dd8fff1ce1020634983cf1f76020404583391f523de4196831706da0dbc22484c5085e1af435a86d70736209c0aa815f027a15fc0c98531023e195c35d408b9ffe3aaa040c019068e3ac480e805480c301845c5806100322e7c59b83f90dbe2eac5d7802b1d6a2e9a030c0611cbe323c7dd8e71103e39bc10083fb09823d6c2da8583011610940e29050805700ac02a406180c2020405080b3067216cc3a683168167) (q (ReplayFast.packedGroup 6 0xb603782ff0a6e034c30e88e880570c1c17b8ef6804f0d04220402586fe114a011c011004900860648dd2803310f444a400384ee0332000c0230022000c012812d155e04b40088000800700640108027000600ac574807b162100ae1288f031cdd000e013801900063c0c757400380460064010802b004e00b41768581008230b45838ea9010e3e540018d1a80833ffc28885150b46391c61a86b91d6500b6015860d1fe24164021836b090e0bb45d38d73032e3adc656402b80220102013c0210032008c0088027005600b4020cdcb00363fc4021836b1f523712016c041005a3e341128045072a238c51d8bab1aea18b416c81f90f8e390a022cf8d00ae0cc404a809a8083169c00881430082144c2888fff0b46010c0228283072a1614289807703fe30140d886d2808b010c2c2851308fa02fc82a80928087144c7ff905908fa0582020c2ed008630b40d88f8d044a01143168137174e064c471838700820e54278404583f207fc3e38e3c80873fc41b5863f195900ae01380210032008c0088b0d1576011428985110b4607ec56d40278b4e008400c80230022009c5868abb15d22a2c04680e510f1009e12880111b4e009c7388fff0236166c2898d591cce0b640ae80431c41009e12880111b4e009c73385130a22168c2e48e20804f00446d3831b00cd008600c802300223a2457a8db30042395428e8c9b1ffe042c746810510f20574741402180423c0c7464021802236cc0108e8302ba0ce420b8fc105390086744807703fe3b7c2d18e2c8033008c00880191d122bd46d98e7b005639540138b95032e17fc741813302aa0aec1998fb70cb63a3c0108e8c804f009c0158e551936284450a83f90c5e0f5c24b83d5062e12f420f83350d5500ae0088db30a3a3b3464d802b172a10040558e831d1e170c34e402b8bc60c1434e8e8e8033008c008801900560006000801a805700ac0268e9b00d239aa026c02b000201341bf851d03d63c44191832706660fb40358c2d0bfe2c9a035c1b1061e03fc74b404d9cbe01344718395118a019e0018cfe809b2e2c2ff8e670a263b7c0e680a91ce100b60008c3080570044015802d1b9500ae015804d0112019c30688e320aa000c235806b07ae1e1c1d3406b872a309c41389d302aa01cc74b4067805601340338089194a01ac1fb831907ae125c7a3865b0c2e112c25e83b300e2246c3554071832e18b4099811f040e080c0ab84710d4609fc0d7819080d72eb42ff85811d5222c40e68eb280cf0224033867b1d3e17d45cf40678112238c82a839508d6406474f820913a601dc74b404d9d3619ec658402b8056390c349809a80570044016802b009a38d41718076809b3b7c02683f900ce07f403b40678a261b7c0548e48809b32043498003188900b66de801b0db63182015c02b1c6a38f4333800319e100ae349802b005a2e9c2e18b36805b17fc2f18cac8057238c0018395086a0cb200cc02300222c3455d8aff00322b6c016802b008b2c1c07285ff104e297c3068a74805b004455d8ae9151607ac2f18a5e8057004455d807703fe2c442e9868b1625006657f8089162200b40158b070b3a0064589810915d100b60088abb15fe17fc2d98a5f03d62ba2011c067006601c40568022800b147c002851102de0aec0808fc308ce09ac1aa85df073a0bf2011c0670a3e0484002802315d200b45888f03103e2bfc58984271ef20734583402d80e2008c033851f000a2ba42d3802d1ffe1bc457f402d80e2016c01180670a3e0484002800914ea297c0228511022e16940168b0702de0432016cae915b6149c19c835700d62aa411082810eb63ea4196804d0059008e03385dd0242147c0028ec3054a008c56f8ae515ce317453f40239d8603cc28f82a5000a048c57b802302122c0a091c51f000a3b0c2ee82a50672048c17780e300162a42091cafd0b662c3a090c067000a2c343bf806700e2001458685dd024216a4421833316163edc57c412180ce001458685dd0a3e2c2c5848ae302420a9457c412183b2002c54a411780ce1e7c08b80051619045e08b879f0a3e01c403388b1047214440448005023a168c0658b0716262bfc1778ae8822f1e7c28f8067116205b428880890b462c4c5888aff18ba2a2a079c7a50b32045a038c067000a019c0388af500662bbc57980f3022f1e940b78593021b04047e1811c81e7183c575851f01e60c1456e40f385de2bb2038c033000a177457a406780e2019c6fc8abf01e604346f78df90b323b346f08059022e0f5202cc3f700b1045e6fc841d03920894322842919ba0f2c6ea8ee30cfa147c7bf8d7e821b37bc6fb84270efe000c6fa8def19ba043408285eb1bc104366f78cdd1bea37dc6f885fb021a375412a844304623e6417788ad1afe37847c38608821b16847668f471bc103ce6fc859f1dbe37c40798de10a3a1dfc23a8fff1bea37dc2fd8103024e0fb41ed84650c8e187c31485b08207167c08183e681e737e4079859f1dbe37c419c838a81e710742cf8edf1ef237c2033c07100ce03cc086811700fa2b0208bc117023234dc1288d3a823301f41278de2822f045c69d859f1dbe13ac69e411780fa154c02f8689072a375c5b589d31bf601cc0bc80390bc631a2086cacb1c0635141288a3b090e037c1a98ded06fa0e544e98e090b0a116c1a8854308c6) (ReplayFast.packedGroup 6 0x960228003002202b40058dec8043017c00d40198a260bf446484d309223ffc32640038016000a007cc090d163042001c07d001e000c00b8019045a00ba00cc0230c66382c6fe8019205a1bc46f34019804618cc7058dfd1a7e11ac00c81eb015a2db46c2803f18d9006601186331c1637f44e88de6801f000c007802b004600e47f8836704ae005c1b2804d0782000400686111d9a0d5c474801b0042144476686110efe005c000800d033200942b3845503b60dd40cb87d501ea0062012c61903ea07dc10d8046801f003c1bf800300721dfc00b8031004a00dc28785590c8500de00b837f000600e43bf8031004a153c1868007051d008601180170efe0082007c387000600e401580370efe000400685a1016e09bc76c8199000e00ec1ab81810a9e0f1c00783690aee15cc24081bb0c360de418381f70c16011e04f80a708d1003e01c8ed90a9e156405b85a10706008c1af83c10c4a187c142857103ba012405c800e8077147c76c803a8057011c3a0804706ca000c01c877f008e0da423c841108c611640e383ed004600aa023c0030072000401183ed002e0034023850f0b32013402b86350782118423186f5059e00ac1b34057845a00ac2b4404d8a1e15d43604047800600e43bf8ecd05d100ae1b58319005500e6242859f00f23e7c1f480c307420e74092819d0acd009e28e8001001a3d5403f400380fa000c0cf81d1039607540c98027205a0d2c30a8ecc804f00cc18380230072011c0138de6808f00cc011830d008a00aa01cc0330046000401c8dfd061a1dfc08e8f5f1bf5000e03e8023002e000c02d905503d600cc235877f008e34ec0888de2808f1f541eb402f804631b46f3867b1bf9000e001802f001600ee7618017015a147c018cee3004900be2d080b7017a0312012c0230faa00ac1b98024805700c46f14025822a34ea010c001062a34dc6e982810041000e0d482b1057e0adc17f82f503260004006807d13d600cc0be8003000e006c24080330326000409b81331ebe0094015851303a60d6431085930526155c2c5806080570004006829e804b00cc011800100b21dfc16b82988007008c0198369205a408c311862509ba16642d78059074a006c0018136802f0094000800d0056011c340802f0916409434480170aa6093c03e80230066001c01d82b301ae044c04e83ab050e1ffc0074047808e00ac00080170066015c06f804d02aa05940ad8e0900b3144c2c282bb0a8a01cc233834c809b011c01281930265011e00b80588057005c02c802b000200940c98f968057005c0198d7f002e00cc00080171bf200ac0268046805700940c9802b0efe37e2015c25f1be900960158017004a00cc033802d9afe03b4633402b802e00040038033003600b4011824f0d021a241b5802b17e20c745b3402d802e001c00d803300d228ec2438395205a017c01640698002017c701831500d237b202fc1c30001015e00b80331c1a000400b81c31b95009602b805f0542022400b8007002a000400d805d00ce380c70880251bda024470980e120b607e42738e08804b14740128c7080cf000400b80070386006a02fc01700ae001c00d805d000200cc6ef815b104e301202ec0010046093c02f80330702374a02bc01700ae3a247138f2f1dfa0dec11d809880af005c02b8059800e006a02bc017008e0164096805680b3005c02380070002016473d805d0c220dac0338f811e123952033c6110a260d2425b85850b3a165c0368a0b016101760008e8300ba16740c48e8e80bb3a0c7668e55011216cc74640598002005c02c8df90b46152c1f08e8280b3001c00a4057802e0004122804d8b4203746f78ecd1bc201647f9804b84de37c2023ce2d1b1e04b40198dd4808b0c5400040178016005a021c2cb0001005e00b80418002010400880ad062a37b2020c011015a147c771802b023200c63458dea80570e040004027820e0dca00bc0270a3e0044000800d1bf200ac00b81a5038201bc0ba8083006203bc06080b70efe0872018c4230935005e01580111bf2009c00b819f0346020c0214017802237e4013802b0a3e04f40ba808302aa05040008c6700860bd431b82b900820d2421180d1008e06f45f980fb1bde005c05780308087147c05980c08083147c03a86370fe215a42c58392805700446fc860f1bde009c000802b1be2378402c8ff2805700040088df90a3e00347668f550b420994040821d030a3c3200bc001171e30640328016804f0044015815502d609c40bb800700822fcc0088df100020704008802716d1010602080ad005605dc0b5801100020e042a9839500021ee46f24041805600040b58011015a0102016c0011fc637b2015c01100de00ac056800b000200b4020cded18e203c433d8e02805b0004006807d0916154c3408377204a0e541c180fb021e044c02e804b0172003c5fa805316d9003e000800d00e61dfc1ab82e90faa003c39d887a805700440058df9002201bc005825b0056001c01680fb17e600c46f780a31f9500c600089b713662da463380651be6014c1ca8051118e062c0d681b31be200d401883ad01d2039c35286b109620dc2016c06f0016001c008851f05fe14dc13c828d005a036c07c84bb09723d342b085690efe3f747a081930faa01042c2800100423fcc6f84041800230645c780650061))) (q (q (ReplayFast.packedGroup 6 0x140078011106a000c68940118002000c00780091a3e001400683cf0112032c26f804319fd003e004800f0022000405684c71cd500460028009001e00040068089019610a47ad83d507f239ba007c00900460014004851f1162000400685110112168c0658e5f067613940718e9c8013001400480a10012001c0104009801600cc004800b8a3e3b640024009800e319c0028001001637bc00484b10095002e0038d7f000633746338001000a152c2538df0801300140038df91d9e3782002c005001e0094027851f001238b4013801b05023f147478fff093e39ea004c0250a3e0a940048029004a004400580f3002a00a400780250a3e031c007800500120362005c00f1cea005c00e40098052003c012801103f200247b6801f001600642ab8edb002e39d2005c60f00490026012851f054a004400e800f004a00a428f80010282007c3248edb036e161c2aa857b072a002431182791fc6002a004c011001e134400483a88053177401240158006003c002804f0002106400a8ceb0516127a00fc51f027e05040d18168803b0074007c0050022007c019802b015a177402d851f0002002415283150006003c07b8003170600a467a402b800202b42ee851f054a0c546a7868b1aad007e00280110066007c00080ad062a356200fc0030002007c056831519fd007e00f80230a3e00040068009180a0a047e28c37103e3ffc0658c35184e138c609401f8002016c28f800d00522e045d583bb003e2ebc0658bad1ffe2e2c2718b9e805303f4000806500a601441ca818b031e00d429680ce8047000405683151cd5006e012801100020ccc19d83411caa3a0c0b78028800b0004002801b004a147c0118e550676009c197849f085a0a7473d40278006342a012c0330021008e00d80050c1e007400880f30002008c19d82268047000c012802319e500960008011093e39cc3dc832f072a10742168e790b32191480a81c90826162410840238006340432d820e803b000c0008e4f1cea0cec24f8d048037001428e801b054a1474008800300023a247ff80331d1e03ac74185071a15006e28e80050006006c73d83451a15006e00280110066147400180011dc6006c73a8e791a0203cc2168f751ce5006e002801b07da3ccc199851d1dc6000c052832e802f147400b401b8a3a3b8c0028003014a0f5200cc011006614740cd833300323b8c00e801b1ce900760cd8f4108c21474000800d1d9a03cc012835a8037147400180a51ee500660018e7b093e342a002c0110d5e004400c8003000200cc18a8cff1cd623a43c38e5f02361654000803311d20c542d2800514760e543dc8f491cc90066001800100fa154c01983950bba0c5400c8cf51e92397200cc003031a0cc2008c0190022010400c80110a3e001c0018001001a006c7068ddf0056339c1408fc51c26207c7ff8e110196380c2718dec80370064008851f000e000c00d801d004e022c66d8ee30045009e28f8ee3005a16a4013402d800e008c69b8fb11bd5008e003800300020cec7848fe3065e0dac1ca853f04f9007600382a51bad006e00c80110a3e001c00e801b1dc61a2c6ee401d8006001c000808b062a336a00dc0190022147c7718003079e0064003827d0036350c2e780271bd5006e003877f0da225fc4c18d4107b20f5424f88c507ea0fc425f83af08e1004600d801d004600ac003800319ce362c0088b710bc631c2015c0071a89008e00380231a4a1dfc2b78d408047001c0018001049e01f42a983811bc60e544628cda803b001c6ef805d1a69006e00080070036377c3bf8ddb003a374c7f18f0909c60e541b5853f1bad007600385a903d60b5200dc0070006006c664828119ce3aec031401b800e006c1408d8b000e3aec7e280851c21006e14080070036073c75d80548037001c00d8f5504ee079200dc0011f8a079c112801b06763f8c2e78f09065e0e541b5841d0a7e0724353401b800e35f46f582d90ba637a200cc0071baa000c0038cdd1bf2000400c851f003637bc2ee8df70616319a00dc007054a37e200cc0070059004600388e3070e0e5428488c51c05002e0018cf31ca63f1470a40078022017c0038dcb004636b2003c05f000e004400d81430d26002c6d98d9920b20e947f880130956416c0a780188017000402f80070d2600440a180231b1e00742d08da91d9a0bac6cd8ff304de0352003c011000633640118ccc8007000c003800b00020cec021802b07f200c43bf8e7a8017002c0018c9b005e319a015c0010676010c19783ed07fe10741f385950b3e3a32003c00b000e000c6f08011005500c618b83f9058900ae00380031caa37840968d9a802f0c1474340078016001a00ac4191c45001e00a8007071a0e2401580170a3a000c6f783051dc637da00bc08f0866040a00ac02b0a3a000c00b8143002204b40278ee3012e077c00a402f825a004462a402b8006326c000802b0022000c6d9815b0a9a07f41048e2d007a3a32003c0071e7900860198df8800f0084003802b8006002c6fc402587920efc831402189da147477180070006002c6f783051bed001e28e85110006005c0278007025a16842cc80158022000c6c78fab1b61001e28e80070f7a000c0008e890b0a0d8c74140078a3a004400083cd0ad2064c7cb8db30007001c17d8025002a01140018ded0042) (ReplayFast.packedGroup 2 0x342d08edf0026001c00080091db237ec28e86870682378c10c80008013002403e800d801600cc00280070002003470185a3016a3b346f6400d801a1e1c004400d801600cc003800319cd002e008800b001e00240028001001a32c404480cb0002323c65a84e3194900462668004801f147c0028ed90a3e)) (q (ReplayFast.packedGroup 1 0x168476f80091db214740078cdb01763792007c0010676001400680091db2146c0058033000e000c2d08edf093e338c2d98ce08013002c019800503be) (ReplayFast.packedGroup 0 0x38003000200140058033001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26312 : (runProg 6 (evenMask 217) (s26312,get4 s26312 0) p26312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h57 h67 h74 h85 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u201 := (R u129 Z3325 129)
  have u202 := (R u201 Z3326 201)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u169 := (R Z3703 u200 200)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3793 u194 194)
  have u186 := (R Z3842 u194 194)
  have u187 := (R Z3852 u196 196)
  have u53 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57) u177 177)
  have u117 := (R u53 Z2681 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s26312 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5146,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1317,(R (R Z6614 u37 37) u55 55),Z1317,Z1317⟩,⟨Z2159,Z7125,Z2159,Z2159⟩,⟨Z3078,Z7616,Z3078,Z3078⟩⟩,⟨⟨Z475,Z5378,Z475,Z475⟩,⟨(R u21 Z1483 21),(R (R Z6756 u37 37) u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2335,(R (R Z7247 u61 61) u74 74),Z2335,Z2335⟩,⟨Z3439,(R Z7806 u37 37),Z3439,Z3439⟩⟩,⟨⟨Z737,Z6046,Z737,Z737⟩,⟨(R u96 Z1649 96),(R Z6870 u55 55),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z7370 u37 37),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4733⟩,⟨⟨Z1038,Z6298,Z1038,Z1038⟩,⟨Z1957,(R Z6991 u61 61),Z1957,Z1957⟩,⟨(R Z2865 u55 55),Z7494,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4923⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5190,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R Z1358 u74 74),Z6646,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2193,Z7152,Z2193,Z2193⟩,⟨(R Z3153 u117 117),(R Z7696 u61 61),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u67 Z555 67),Z5603,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1523 32),Z6787,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),(R Z7275 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3618,(R Z7832 u61 61),Z3618,Z3618⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6106,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6895,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2556 113),Z7395,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4761⟩,⟨⟨Z1138,Z6378,Z1138,Z1138⟩,⟨Z2017,(R Z7023 u55 55),Z2017,Z2017⟩,⟨(R u113 Z2937 113),(R Z7527 u55 55),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z5039⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5253,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1398,Z6702,Z1398,Z1398⟩,⟨Z2238,(R Z7185 u74 74),Z2238,Z2238⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7728 u55 55),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z621,Z5746,Z621,Z621⟩,⟨(R u32 Z1573 32),Z6811,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),Z7300,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3739⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6170 u74 74),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u35 Z1828 35),(R Z6928 u55 55),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2674,Z7420,Z2674,Z2674⟩,Z4803⟩,⟨⟨(R u32 Z1209 32),Z6438,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R Z7050 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,Z7554,Z2985,Z2985⟩,Z5077⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5280,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1425 32),(R Z6731 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),(R (R Z7214 u61 61) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7755 u55 55),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z678,Z5978,Z678,Z678⟩,⟨(R u96 Z1607 96),Z6842,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),Z7326,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3860⟩,⟨⟨Z999,Z6242,Z999,Z999⟩,⟨(R (R Z1918 u97 97) u117 117),Z6957,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7465 u37 37),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z4859⟩,⟨⟨Z1255,Z6544,Z1255,Z1255⟩,⟨Z2121,Z7084,Z2121,Z2121⟩,⟨Z3028,(R Z7589 u37 37),Z3028,Z3028⟩,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5152,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1327,(R Z6619 u37 37),Z1327,Z1327⟩,⟨Z2167,Z7130,Z2167,Z2167⟩,⟨Z3099,(R Z7622 u61 61),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5405,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1505,(R Z6762 u74 74),Z1505,Z1505⟩,⟨Z2340,(R (R Z7253 u55 55) u74 74),Z2340,Z2340⟩,⟨Z3456,(R (R (R Z7814 u37 37) u55 55) u61 61),Z3456,Z3456⟩⟩,⟨⟨Z741,Z6064,Z741,Z741⟩,⟨(R u96 Z1653 96),(R Z6878 u55 55),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R Z7375 u37 37),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4744⟩,⟨⟨(R u21 Z1044 21),Z6307,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u118 Z1962 118),Z6999,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2870 118),Z7499,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z4942⟩⟩,⟨⟨⟨Z261,Z5211,Z261,Z261⟩,⟨Z1369,(R Z6660 u55 55),Z1369,Z1369⟩,⟨(R u35 Z2204 35),Z7160,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3158,(R Z7709 u37 37),Z3158,Z3158⟩⟩,⟨⟨(R Z561 u73 73),Z5637,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1533 32),(R Z6792 u61 61),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2375 112),(R Z7280 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3658,(R Z7841 u61 61),Z3658,Z3658⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6115,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u35 Z1770 35),(R Z6902 u74 74),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2645,(R Z7403 u37 37),Z2645,Z2645⟩,Z4767⟩,⟨⟨(R Z1142 u85 85),Z6394,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2025 u99 99),(R Z7032 u55 55),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2958,(R Z7539 u37 37),Z2958,Z2958⟩,Z5060⟩⟩,⟨⟨⟨Z308,Z5261,Z308,Z308⟩,⟨Z1402,(R Z6712 u61 61),Z1402,Z1402⟩,⟨(R u48 Z2243 48),(R Z7192 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3252,(R Z7732 u61 61),Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5857,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1579 32),Z6816,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),Z7307,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3761⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6184 u74 74),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1857,Z6936,Z1857,Z1857⟩,⟨(R Z2678 u115 115),Z7437,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z4807⟩,⟨⟨(R u32 Z1221 32),(R Z6502 u37 37),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z7057,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,(R Z7562 u55 55),Z2991,Z2991⟩,Z5092⟩⟩,⟨⟨⟨Z365,Z5304,Z365,Z365⟩,⟨(R u96 Z1440 96),Z6738,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2292,(R Z7220 u74 74),Z2292,Z2292⟩,⟨Z3339,(R Z7763 u55 55),Z3339,Z3339⟩⟩,⟨⟨Z689,Z5992,Z689,Z689⟩,⟨(R u32 Z1632 32),(R Z6847 u61 61),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2461 48),Z7343,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3873⟩,⟨⟨Z1016,Z6255,Z1016,Z1016⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6963 u37 37),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7470 u55 55),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z4863⟩,⟨⟨Z1281,Z6558,Z1281,Z1281⟩,⟨(R (R Z2134 u73 73) u97 97),Z7089,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3035,Z7594,Z3035,Z3035⟩,Z5125⟩⟩⟩,⟨⟨⟨⟨Z159,Z5173,Z159,Z159⟩,⟨Z1340,(R (R Z6625 u37 37) u61 61),Z1340,Z1340⟩,⟨Z2183,Z7135,Z2183,Z2183⟩,⟨Z3104,(R Z7631 u61 61),Z3104,Z3104⟩⟩,⟨⟨Z519,Z5464,Z519,Z519⟩,⟨(R Z1514 u85 85),Z6772,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2344,(R (R Z7265 u37 37) u74 74),Z2344,Z2344⟩,⟨Z3533,(R Z7819 u55 55),Z3533,Z3533⟩⟩,⟨⟨Z762,(R Z6088 u55 55),Z762,Z762⟩,⟨(R u96 Z1658 96),(R Z6882 u61 61),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7380,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z4753⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z6324,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨(R u118 Z1969 118),(R Z7013 u37 37),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2921 113),Z7515,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4980⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5225,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1376,(R Z6669 u61 61),Z1376,Z1376⟩,⟨Z2218,(R (R Z7169 u55 55) u61 61),Z2218,Z2218⟩,⟨(R Z3184 u54 54),(R Z7714 u55 55),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z586,Z5705,Z586,Z586⟩,⟨(R u96 Z1547 96),Z6799,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7289 u55 55) u61 61) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3679,(R (R Z7851 u55 55) u61 61),Z3679,Z3679⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z6137 u37 37),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R Z6911 u74 74),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7409,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4775⟩,⟨⟨(R u21 Z1160 21),Z6410,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2039 48),(R Z7037 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7544 u37 37),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5065⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5265,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1408,Z6720,Z1408,Z1408⟩,⟨(R u48 Z2254 48),(R Z7202 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3262,(R Z7745 u37 37),Z3262,Z3262⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5943,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),Z6832,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),Z7314,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3826⟩,⟨⟨(R u67 Z970 67),(R (R Z6204 u37 37) u74 74),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1864,Z6943,Z1864,Z1864⟩,⟨(R u118 Z2773 118),Z7447,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z4817⟩,⟨⟨(R u96 Z1238 96),(R Z6520 u55 55),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,Z7071,Z2084,Z2084⟩,⟨Z2997,(R Z7566 u61 61),Z2997,Z2997⟩,Z5100⟩⟩,⟨⟨⟨Z379,Z5330,Z379,Z379⟩,⟨(R u96 Z1450 96),Z6745,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2319 u37 37) u61 61),(R (R Z7226 u61 61) u74 74),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3395,(R Z7768 u61 61),Z3395,Z3395⟩⟩,⟨⟨Z706,Z6008,Z706,Z706⟩,⟨(R u32 Z1640 32),(R Z6860 u37 37),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2471 48),(R Z7352 u61 61),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3877⟩,⟨⟨Z1025,Z6272,Z1025,Z1025⟩,⟨(R (R Z1945 u37 37) u54 54),(R Z6970 u61 61),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z2833,Z7477,Z2833,Z2833⟩,Z4875⟩,⟨⟨(R Z1302 u81 81),(R Z6566 u61 61),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2139,Z7097,Z2139,Z2139⟩,⟨(R Z3047 u115 115),(R Z7606 u37 37),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5138⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5183,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R Z1354 u74 74),Z6630,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2187 u74 74),(R (R Z7148 u37 37) u55 55),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3141,Z7691,Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5537,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R Z1518 u85 85),Z6780,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2351 48),(R (R Z7270 u37 37) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3614,(R Z7828 u55 55),Z3614,Z3614⟩⟩,⟨⟨Z775,Z6095,Z775,Z775⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6887,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2552 113),Z7386,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4757⟩,⟨⟨(R u21 Z1103 21),(R Z6346 u61 61),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u35 Z1995 35),(R Z7018 u55 55),(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R u113 Z2930 113),(R Z7521 u61 61),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5007⟩⟩,⟨⟨⟨Z289,Z5242,Z289,Z289⟩,⟨Z1388,(R Z6692 u55 55),Z1388,Z1388⟩,⟨Z2228,(R Z7178 u74 74),Z2228,Z2228⟩,⟨(R u118 Z3202 118),Z7720,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z601,Z5733,Z601,Z601⟩,⟨(R u96 Z1557 96),Z6804,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),Z7293,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3710⟩,⟨⟨Z920,(R Z6154 u55 55),Z920,Z920⟩,⟨(R u35 Z1821 35),Z6918,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2670,(R Z7415 u37 37),Z2670,Z2670⟩,Z4790⟩,⟨⟨Z1193,(R Z6420 u37 37),Z1193,Z1193⟩,⟨(R u48 Z2048 48),(R (R Z7045 u37 37) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2978,Z7549,Z2978,Z2978⟩,Z5069⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5271,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1412,(R Z6727 u55 55),Z1412,Z1412⟩,⟨(R u112 Z2269 112),(R Z7209 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7750 u55 55),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z5962 u74 74),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),Z6837,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R Z7319 u61 61),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3830⟩,⟨⟨Z991,(R Z6226 u74 74),Z991,Z991⟩,⟨(R Z1868 u99 99),Z6952,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u118 Z2777 118),(R Z7452 u61 61),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z4840⟩,⟨⟨(R u96 Z1245 96),(R Z6538 u37 37),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7076,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7582,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5107⟩⟩,⟨⟨⟨Z404,Z5373,Z404,Z404⟩,⟨Z1466,(R Z6750 u74 74),Z1466,Z1466⟩,⟨Z2329,(R Z7242 u74 74),Z2329,Z2329⟩,⟨Z3433,(R Z7801 u37 37),Z3433,Z3433⟩⟩,⟨⟨(R Z723 u74 74),(R Z6026 u61 61),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1645 96),(R Z6865 u55 55),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R Z7358 u55 55),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3881⟩,⟨⟨Z1031,Z6286,Z1031,Z1031⟩,⟨(R u118 Z1953 118),Z6986,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2838 u115 115),(R Z7488 u61 61),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4910⟩,⟨⟨Z1307,(R Z6605 u37 37),Z1307,Z1307⟩,⟨Z2145,(R Z7120 u37 37),Z2145,Z2145⟩,⟨Z3052,(R (R Z7611 u37 37) u61 61),Z3052,Z3052⟩,Z5142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5147,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1322,(R (R Z6616 u37 37) u55 55),Z1322,Z1322⟩,⟨Z2162,Z7126,Z2162,Z2162⟩,⟨Z3080,(R Z7617 u61 61),Z3080,Z3080⟩⟩,⟨⟨Z478,Z5379,Z478,Z478⟩,⟨(R Z1489 u61 61),(R Z6757 u74 74),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2336,(R (R Z7249 u37 37) u74 74),Z2336,Z2336⟩,⟨Z3452,(R (R Z7807 u37 37) u61 61),Z3452,Z3452⟩⟩,⟨⟨Z738,Z6048,Z738,Z738⟩,⟨(R u96 Z1650 96),Z6871,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R Z7371 u37 37),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4736⟩,⟨⟨Z1039,Z6299,Z1039,Z1039⟩,⟨(R u118 Z1958 118),Z6994,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2866 u54 54),Z7495,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4926⟩⟩,⟨⟨⟨Z186,Z5197,Z186,Z186⟩,⟨(R Z1359 u74 74),(R Z6650 u61 61),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u35 Z2197 35),Z7155,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R Z3155 u117 117),(R Z7705 u37 37),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u67 Z556 67),Z5610,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1530 32),(R Z6789 u55 55),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2362 48),(R Z7276 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3619,(R Z7837 u55 55),Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6110,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6898,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2557 113),(R Z7396 u61 61),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4762⟩,⟨⟨(R u118 Z1139 118),Z6379,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2018,Z7024,Z2018,Z2018⟩,⟨(R u113 Z2939 113),Z7528,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z5040⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5258,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1399,(R Z6705 u61 61),Z1399,Z1399⟩,⟨(R Z2239 u99 99),(R Z7186 u74 74),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3236 u55 55),(R (R Z7729 u55 55) u61 61),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z622,Z5768,Z622,Z622⟩,⟨(R u32 Z1575 32),Z6812,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),Z7301,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3758⟩,⟨⟨Z936,(R Z6174 u74 74),Z936,Z936⟩,⟨Z1834,Z6929,Z1834,Z1834⟩,⟨(R Z2675 u115 115),Z7421,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z4804⟩,⟨⟨(R u32 Z1212 32),Z6442,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),(R Z7051 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2987,Z7555,Z2987,Z2987⟩,Z5078⟩⟩,⟨⟨⟨Z353,Z5293,Z353,Z353⟩,⟨(R u32 Z1426 32),Z6732,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),(R Z7216 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3333,Z7756,Z3333,Z3333⟩⟩,⟨⟨Z679,Z5980,Z679,Z679⟩,⟨(R u96 Z1608 96),(R Z6844 u55 55),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),Z7329,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3861⟩,⟨⟨Z1001,Z6250,Z1001,Z1001⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6958 u61 61),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z7466 u37 37),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z4860⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6546,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2130 u97 97),Z7085,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3029,Z7590,Z3029,Z3029⟩,Z5120⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5157,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1335,(R Z6620 u37 37),Z1335,Z1335⟩,⟨Z2170,Z7131,Z2170,Z2170⟩,⟨Z3100,(R Z7627 u55 55),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5422,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1508,(R (R Z6763 u61 61) u74 74),Z1508,Z1508⟩,⟨Z2341,(R Z7254 u74 74),Z2341,Z2341⟩,⟨Z3463,(R Z7815 u37 37),Z3463,Z3463⟩⟩,⟨⟨Z742,(R Z6070 u37 37),Z742,Z742⟩,⟨(R u96 Z1654 96),(R Z6879 u55 55),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R (R Z7376 u37 37) u61 61),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4745⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z6310,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z1963,(R Z7000 u61 61),Z1963,Z1963⟩,⟨(R u118 Z2878 118),(R Z7500 u61 61),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z4945⟩⟩,⟨⟨⟨Z262,Z5213,Z262,Z262⟩,⟨Z1372,Z6662,Z1372,Z1372⟩,⟨Z2205,Z7161,Z2205,Z2205⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z7710 u37 37),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z565,Z5658,Z565,Z565⟩,⟨(R u32 Z1534 32),Z6795,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2376 112),(R Z7281 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3672,(R Z7842 u61 61),Z3672,Z3672⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6118,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R Z6904 u74 74),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨Z2646,Z7404,Z2646,Z2646⟩,Z4769⟩,⟨⟨Z1148,(R Z6398 u61 61),Z1148,Z1148⟩,⟨(R Z2028 u99 99),(R (R Z7033 u55 55) u61 61),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2959,(R Z7540 u37 37),Z2959,Z2959⟩,Z5062⟩⟩,⟨⟨⟨Z309,Z5262,Z309,Z309⟩,⟨Z1404,Z6713,Z1404,Z1404⟩,⟨(R u48 Z2247 48),(R (R Z7194 u37 37) u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3254,(R Z7741 u37 37),Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5875,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1580 32),(R Z6817 u61 61),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),Z7309,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3762⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z6190 u74 74),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1858,(R Z6938 u37 37),Z1858,Z1858⟩,⟨Z2680,Z7441,Z2680,Z2680⟩,Z4810⟩,⟨⟨(R u96 Z1229 96),(R Z6504 u37 37),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z7061,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2994,(R (R Z7563 u55 55) u61 61),Z2994,Z2994⟩,Z5094⟩⟩,⟨⟨⟨Z372,Z5305,Z372,Z372⟩,⟨(R u96 Z1444 96),(R Z6740 u37 37),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R Z7221 u74 74),Z2295,Z2295⟩,⟨Z3392,(R (R Z7765 u55 55) u61 61),Z3392,Z3392⟩⟩,⟨⟨Z695,(R Z5998 u37 37),Z695,Z695⟩,⟨(R u32 Z1633 32),(R Z6856 u37 37),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2462 48),(R Z7345 u37 37),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3874⟩,⟨⟨Z1017,(R Z6262 u37 37),Z1017,Z1017⟩,⟨Z1924,Z6964,Z1924,Z1924⟩,⟨Z2821,Z7471,Z2821,Z2821⟩,Z4868⟩,⟨⟨Z1284,Z6560,Z1284,Z1284⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7091 u55 55),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3037,Z7595,Z3037,Z3037⟩,Z5127⟩⟩⟩,⟨⟨⟨⟨Z160,Z5175,Z160,Z160⟩,⟨Z1342,(R (R Z6626 u37 37) u61 61),Z1342,Z1342⟩,⟨(R Z2184 u74 74),(R Z7136 u61 61),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3132,(R Z7632 u61 61),Z3132,Z3132⟩⟩,⟨⟨Z522,Z5473,Z522,Z522⟩,⟨Z1515,Z6773,Z1515,Z1515⟩,⟨Z2345,(R (R Z7266 u37 37) u74 74),Z2345,Z2345⟩,⟨Z3540,Z7820,Z3540,Z3540⟩⟩,⟨⟨Z763,Z6090,Z763,Z763⟩,⟨Z1712,(R Z6883 u61 61),Z1712,Z1712⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7382 u61 61),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z4754⟩,⟨⟨Z1095,Z6326,Z1095,Z1095⟩,⟨Z1972,(R Z7014 u37 37),Z1972,Z1972⟩,⟨(R u113 Z2924 113),Z7516,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4984⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5230,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1378,(R Z6670 u61 61),Z1378,Z1378⟩,⟨Z2219,Z7170,Z2219,Z2219⟩,⟨(R u118 Z3189 118),Z7715,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z588,Z5712,Z588,Z588⟩,⟨(R u96 Z1548 96),Z6800,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2386 112),(R Z7290 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3680,(R Z7852 u61 61),Z3680,Z3680⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6138 u37 37),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1818,(R Z6914 u74 74),Z1818,Z1818⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7410 u61 61),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4778⟩,⟨⟨(R u21 Z1162 21),(R Z6417 u37 37),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2041 48),(R Z7039 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7545 u37 37) u61 61),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5066⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5266,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1409,Z6721,Z1409,Z1409⟩,⟨(R u48 Z2255 48),(R Z7205 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7746 u37 37),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z5951 u61 61),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z6833,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),(R Z7316 u55 55),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3827⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6206 u74 74),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1865 u99 99),Z6944,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u118 Z2774 118),(R Z7449 u55 55),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4820⟩,⟨⟨(R u96 Z1241 96),Z6528,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7072,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2998,Z7578,Z2998,Z2998⟩,Z5101⟩⟩,⟨⟨⟨Z380,Z5342,Z380,Z380⟩,⟨(R u96 Z1451 96),Z6746,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2326,(R Z7238 u74 74),Z2326,Z2326⟩,⟨Z3397,(R Z7797 u37 37),Z3397,Z3397⟩⟩,⟨⟨Z707,(R Z6014 u55 55),Z707,Z707⟩,⟨(R u32 Z1642 32),(R Z6861 u37 37),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),(R Z7354 u37 37),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3878⟩,⟨⟨Z1027,(R Z6278 u55 55),Z1027,Z1027⟩,⟨(R (R Z1948 u37 37) u54 54),Z6982,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7478 u61 61),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4877⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6568 u61 61),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2141,(R Z7099 u37 37),Z2141,Z2141⟩,⟨(R Z3049 u115 115),(R (R Z7608 u37 37) u55 55),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5139⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5184,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1355,Z6632,Z1355,Z1355⟩,⟨(R Z2188 u74 74),(R Z7149 u37 37),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3147,(R Z7693 u55 55),Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5543,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1520 32),Z6783,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z7271 u37 37) u61 61) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3615,(R (R Z7829 u55 55) u61 61),Z3615,Z3615⟩⟩,⟨⟨Z777,(R Z6097 u61 61),Z777,Z777⟩,⟨Z1749,Z6890,Z1749,Z1749⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7387 u61 61),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z4758⟩,⟨⟨(R Z1121 u54 54),Z6350,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z2001 u37 37) u55 55),Z7019,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u113 Z2933 113),(R Z7523 u37 37),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5014⟩⟩,⟨⟨⟨Z293,Z5247,Z293,Z293⟩,⟨Z1389,(R Z6696 u55 55),Z1389,Z1389⟩,⟨Z2231,(R Z7181 u74 74),Z2231,Z2231⟩,⟨Z3207,Z7721,Z3207,Z3207⟩⟩,⟨⟨(R Z614 u74 74),Z5743,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1558 96),(R Z6805 u61 61),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),Z7294,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3719⟩,⟨⟨Z922,Z6158,Z922,Z922⟩,⟨(R u35 Z1822 35),Z6922,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2671,Z7416,Z2671,Z2671⟩,Z4792⟩,⟨⟨(R Z1195 u85 85),Z6422,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2050 48),(R Z7046 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2979,Z7550,Z2979,Z2979⟩,Z5070⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5272,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1413,Z6728,Z1413,Z1413⟩,⟨(R u112 Z2273 112),(R (R Z7211 u55 55) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7751,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z671,Z5966,Z671,Z671⟩,⟨(R u96 Z1604 96),(R Z6838 u61 61),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),Z7322,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3831⟩,⟨⟨Z992,(R (R Z6230 u61 61) u74 74),Z992,Z992⟩,⟨(R Z1869 u99 99),Z6953,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u118 Z2778 118),(R Z7461 u37 37),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z4849⟩,⟨⟨(R u96 Z1247 96),(R Z6539 u37 37),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z7079,Z2110,Z2110⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7585,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5108⟩⟩,⟨⟨⟨Z405,Z5375,Z405,Z405⟩,⟨Z1472,(R Z6751 u74 74),Z1472,Z1472⟩,⟨Z2331,(R (R Z7244 u55 55) u74 74),Z2331,Z2331⟩,⟨Z3434,(R (R Z7802 u37 37) u61 61),Z3434,Z3434⟩⟩,⟨⟨Z724,Z6030,Z724,Z724⟩,⟨(R u96 Z1646 96),Z6866,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),Z7359,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3884⟩,⟨⟨Z1035,(R Z6290 u61 61),Z1035,Z1035⟩,⟨Z1954,(R Z6988 u55 55),Z1954,Z1954⟩,⟨(R (R Z2839 u115 115) u117 117),Z7490,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4912⟩,⟨⟨Z1309,(R Z6606 u37 37),Z1309,Z1309⟩,⟨Z2146,Z7121,Z2146,Z2146⟩,⟨Z3054,Z7612,Z3054,Z3054⟩,Z5143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5148,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1324,(R Z6617 u37 37),Z1324,Z1324⟩,⟨Z2164,(R Z7127 u61 61),Z2164,Z2164⟩,⟨Z3081,(R Z7619 u55 55),Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5380,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1499,(R Z6758 u74 74),Z1499,Z1499⟩,⟨Z2338,(R Z7250 u74 74),Z2338,Z2338⟩,⟨Z3454,(R (R Z7812 u37 37) u55 55),Z3454,Z3454⟩⟩,⟨⟨Z739,Z6050,Z739,Z739⟩,⟨(R u96 Z1651 96),Z6872,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R (R Z7373 u37 37) u55 55),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4737⟩,⟨⟨Z1040,Z6305,Z1040,Z1040⟩,⟨Z1959,Z6995,Z1959,Z1959⟩,⟨(R u118 Z2867 118),(R Z7497 u55 55),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z4931⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5198,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1360,(R Z6652 u61 61),Z1360,Z1360⟩,⟨(R u35 Z2200 35),Z7156,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R Z3156 u117 117),(R Z7706 u37 37),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z557,Z5635,Z557,Z557⟩,⟨(R u32 Z1531 32),Z6790,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2363 48),(R (R Z7277 u61 61) u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3620,(R Z7838 u55 55),Z3620,Z3620⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6113,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6899,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2558 113),Z7398,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4763⟩,⟨⟨(R u118 Z1140 118),(R Z6388 u55 55),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2019,Z7025,Z2019,Z2019⟩,⟨Z2942,Z7529,Z2942,Z2942⟩,Z5057⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5259,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1400,(R Z6707 u61 61),Z1400,Z1400⟩,⟨(R Z2240 u99 99),(R (R Z7187 u61 61) u74 74),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3248,Z7730,Z3248,Z3248⟩⟩,⟨⟨Z628,Z5775,Z628,Z628⟩,⟨(R u32 Z1576 32),(R Z6814 u55 55),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),Z7304,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3759⟩,⟨⟨Z941,(R Z6178 u74 74),Z941,Z941⟩,⟨Z1844,(R Z6931 u61 61),Z1844,Z1844⟩,⟨(R Z2676 u115 115),(R Z7422 u61 61),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z4805⟩,⟨⟨(R u32 Z1215 32),(R Z6446 u61 61),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z7053,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,(R Z7556 u61 61),Z2988,Z2988⟩,Z5083⟩⟩,⟨⟨⟨Z354,Z5298,Z354,Z354⟩,⟨(R u32 Z1430 32),Z6733,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),(R Z7217 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3335,Z7757,Z3335,Z3335⟩⟩,⟨⟨Z680,Z5986,Z680,Z680⟩,⟨(R u32 Z1628 32),Z6845,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),Z7330,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3863⟩,⟨⟨Z1005,Z6253,Z1005,Z1005⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6960,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z7467 u37 37) u61 61),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z4861⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6548,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7087 u37 37),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3031,Z7591,Z3031,Z3031⟩,Z5122⟩⟩⟩,⟨⟨⟨⟨Z141,Z5160,Z141,Z141⟩,⟨Z1337,(R Z6622 u37 37),Z1337,Z1337⟩,⟨Z2176,(R Z7133 u55 55),Z2176,Z2176⟩,⟨Z3101,(R (R Z7629 u55 55) u61 61),Z3101,Z3101⟩⟩,⟨⟨Z512,Z5425,Z512,Z512⟩,⟨Z1511,Z6769,Z1511,Z1511⟩,⟨Z2342,(R Z7255 u74 74),Z2342,Z2342⟩,⟨Z3465,(R (R Z7816 u37 37) u61 61),Z3465,Z3465⟩⟩,⟨⟨Z749,Z6074,Z749,Z749⟩,⟨(R u96 Z1655 96),(R (R Z6880 u55 55) u61 61),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),Z7377,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4751⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),(R Z6318 u37 37),(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R u118 Z1967 118),(R Z7010 u37 37),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2879 118),Z7512,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z4957⟩⟩,⟨⟨⟨Z263,Z5217,Z263,Z263⟩,⟨Z1374,Z6664,Z1374,Z1374⟩,⟨(R u35 Z2209 35),(R Z7162 u61 61),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R (R Z3180 u54 54) u61 61),(R (R Z7711 u37 37) u61 61),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z567,Z5695,Z567,Z567⟩,⟨(R u32 Z1535 32),Z6796,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2377 112),(R (R Z7282 u61 61) u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3675,(R Z7849 u55 55),Z3675,Z3675⟩⟩,⟨⟨Z883,Z6126,Z883,Z883⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R Z6907 u74 74),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨Z2647,Z7405,Z2647,Z2647⟩,Z4773⟩,⟨⟨(R u21 Z1151 21),(R Z6400 u61 61),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2032 48),(R Z7035 u61 61),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,(R (R Z7542 u37 37) u55 55),Z2962,Z2962⟩,Z5063⟩⟩,⟨⟨⟨Z310,Z5263,Z310,Z310⟩,⟨Z1405,(R Z6714 u74 74),Z1405,Z1405⟩,⟨(R u48 Z2249 48),(R Z7199 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3260,(R Z7742 u37 37),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5879,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1581 32),Z6829,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),(R Z7312 u37 37),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3763⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z6194 u74 74),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1859,Z6939,Z1859,Z1859⟩,⟨(R u118 Z2771 118),(R Z7445 u37 37),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z4812⟩,⟨⟨(R u96 Z1232 96),Z6506,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z7062,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2995,Z7564,Z2995,Z2995⟩,Z5095⟩⟩,⟨⟨⟨Z377,Z5306,Z377,Z377⟩,⟨(R u96 Z1445 96),Z6741,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2302,(R (R Z7223 u55 55) u74 74),Z2302,Z2302⟩,⟨Z3393,Z7766,Z3393,Z3393⟩⟩,⟨⟨Z697,Z6002,Z697,Z697⟩,⟨(R u32 Z1636 32),(R Z6857 u37 37),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2466 48),Z7346,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3875⟩,⟨⟨Z1018,Z6266,Z1018,Z1018⟩,⟨Z1937,(R Z6967 u55 55),Z1937,Z1937⟩,⟨Z2822,Z7472,Z2822,Z2822⟩,Z4870⟩,⟨⟨Z1287,Z6562,Z1287,Z1287⟩,⟨Z2136,Z7093,Z2136,Z2136⟩,⟨Z3044,(R Z7596 u61 61),Z3044,Z3044⟩,Z5132⟩⟩⟩,⟨⟨⟨⟨Z161,Z5176,Z161,Z161⟩,⟨Z1348,(R (R Z6627 u37 37) u61 61),Z1348,Z1348⟩,⟨(R Z2185 u74 74),(R Z7145 u37 37),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3137,(R Z7689 u37 37),Z3137,Z3137⟩⟩,⟨⟨Z531,Z5474,Z531,Z531⟩,⟨(R Z1516 u85 85),(R Z6775 u55 55),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2349 48),(R (R (R Z7268 u37 37) u55 55) u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3572,Z7821,Z3572,Z3572⟩⟩,⟨⟨Z771,Z6093,Z771,Z771⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6884 u74 74),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2550 113),(R Z7384 u55 55),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4755⟩,⟨⟨(R u21 Z1100 21),Z6338,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1977,(R (R Z7015 u37 37) u61 61),Z1977,Z1977⟩,⟨(R u113 Z2927 113),Z7519,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4988⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5236,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1380,(R Z6671 u61 61),Z1380,Z1380⟩,⟨Z2225,(R Z7171 u61 61),Z2225,Z2225⟩,⟨(R u118 Z3192 118),(R Z7717 u61 61),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z590,Z5720,Z590,Z590⟩,⟨(R u96 Z1549 96),(R Z6802 u55 55),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2387 112),(R (R Z7291 u61 61) u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3684⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6139 u37 37),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u35 Z1819 35),(R Z6915 u74 74),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7412,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4779⟩,⟨⟨(R Z1173 u55 55),(R Z6418 u37 37),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2044 48),(R Z7042 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7546,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5067⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5267,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1410,Z6724,Z1410,Z1410⟩,⟨(R u48 Z2260 48),(R (R Z7207 u37 37) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7747 u37 37) u61 61),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z668 u69 69),Z5954,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),(R Z6835 u55 55),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),Z7317,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3828⟩,⟨⟨Z989,(R Z6210 u74 74),Z989,Z989⟩,⟨(R Z1866 u99 99),Z6949,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u118 Z2775 118),Z7450,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4831⟩,⟨⟨(R u96 Z1242 96),(R Z6530 u61 61),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7074 u37 37),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2999,(R Z7580 u37 37),Z2999,Z2999⟩,Z5104⟩⟩,⟨⟨⟨Z400,Z5345,Z400,Z400⟩,⟨(R u96 Z1452 96),(R Z6747 u61 61),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2327,(R (R Z7240 u37 37) u74 74),Z2327,Z2327⟩,⟨Z3399,(R (R Z7799 u37 37) u55 55),Z3399,Z3399⟩⟩,⟨⟨(R Z719 u74 74),Z6018,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1643 96),(R (R Z6862 u37 37) u61 61),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2473 112),Z7355,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3879⟩,⟨⟨Z1028,(R Z6280 u55 55),Z1028,Z1028⟩,⟨(R Z1950 u54 54),(R Z6984 u37 37),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7485 u55 55) u61 61),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4904⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6602 u37 37),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2142,(R Z7103 u55 55),Z2142,Z2142⟩,⟨(R Z3050 u115 115),(R Z7609 u37 37),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5140⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5185,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R Z1356 u74 74),(R Z6640 u55 55),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2189,(R Z7150 u37 37),Z2189,Z2189⟩,⟨Z3150,Z7694,Z3150,Z3150⟩⟩,⟨⟨(R u67 Z543 67),Z5591,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1521 32),(R Z6785 u37 37),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2359 48),(R Z7272 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3616,Z7830,Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6098 u61 61),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,Z6891,Z1755,Z1755⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7393 u55 55),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z4759⟩,⟨⟨Z1133,(R Z6370 u37 37),Z1133,Z1133⟩,⟨Z2006,Z7020,Z2006,Z2006⟩,⟨(R u113 Z2934 113),Z7524,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z5023⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5248,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1390,(R (R Z6698 u55 55) u61 61),Z1390,Z1390⟩,⟨(R Z2236 u99 99),(R Z7182 u74 74),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3211,(R Z7722 u61 61),Z3211,Z3211⟩⟩,⟨⟨(R Z617 u74 74),Z5744,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1559 96),Z6808,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),Z7297,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3721⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6162,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u35 Z1826 35),Z6925,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2672,Z7417,Z2672,Z2672⟩,Z4799⟩,⟨⟨(R Z1196 u85 85),Z6426,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2058 112),(R Z7047 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2982,(R Z7551 u61 61),Z2982,Z2982⟩,Z5071⟩⟩,⟨⟨⟨Z335,Z5277,Z335,Z335⟩,⟨(R u32 Z1414 32),Z6729,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2274 112),(R Z7212 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7752,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z676,Z5970,Z676,Z676⟩,⟨(R u96 Z1605 96),(R Z6840 u37 37),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),(R Z7324 u37 37),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3832⟩,⟨⟨Z993,Z6234,Z993,Z993⟩,⟨Z1870,(R Z6955 u55 55),Z1870,Z1870⟩,⟨(R u118 Z2779 118),(R Z7462 u37 37),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z4853⟩,⟨⟨Z1250,(R Z6540 u37 37),Z1250,Z1250⟩,⟨Z2112,(R Z7081 u61 61),Z2112,Z2112⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7586,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5109⟩⟩,⟨⟨⟨Z471,Z5376,Z471,Z471⟩,⟨(R u21 Z1474 21),(R Z6753 u74 74),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2332,(R Z7245 u74 74),Z2332,Z2332⟩,⟨Z3436,(R (R Z7804 u37 37) u55 55),Z3436,Z3436⟩⟩,⟨⟨Z735,(R Z6034 u74 74),Z735,Z735⟩,⟨(R u96 Z1647 96),Z6867,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),Z7360,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3885⟩,⟨⟨Z1036,Z6294,Z1036,Z1036⟩,⟨Z1955,Z6989,Z1955,Z1955⟩,⟨Z2840,Z7491,Z2840,Z2840⟩,Z4915⟩,⟨⟨Z1315,(R Z6607 u37 37),Z1315,Z1315⟩,⟨Z2150,Z7122,Z2150,Z2150⟩,⟨Z3075,(R Z7614 u55 55),Z3075,Z3075⟩,Z5144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5150,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1325,(R Z6618 u37 37),Z1325,Z1325⟩,⟨Z2165,(R Z7129 u37 37),Z2165,Z2165⟩,⟨Z3087,Z7620,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5404,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1502,(R Z6761 u74 74),Z1502,Z1502⟩,⟨Z2339,(R Z7251 u74 74),Z2339,Z2339⟩,⟨Z3455,(R (R Z7813 u37 37) u55 55),Z3455,Z3455⟩⟩,⟨⟨Z740,Z6062,Z740,Z740⟩,⟨(R u96 Z1652 96),(R Z6873 u61 61),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R Z7374 u37 37),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4742⟩,⟨⟨Z1041,Z6306,Z1041,Z1041⟩,⟨(R u118 Z1960 118),Z6998,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2869 118),Z7498,(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z4932⟩⟩,⟨⟨⟨Z247,Z5203,Z247,Z247⟩,⟨Z1363,(R Z6658 u55 55),Z1363,Z1363⟩,⟨(R u35 Z2203 35),(R Z7157 u61 61),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R Z3157 u117 117),(R (R Z7708 u37 37) u55 55),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u67 Z558 67),Z5636,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1532 32),Z6791,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),(R (R Z7279 u55 55) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3654,(R (R Z7839 u55 55) u61 61),Z3654,Z3654⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6114,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6900 u61 61),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2628,Z7401,Z2628,Z2628⟩,Z4765⟩,⟨⟨(R u118 Z1141 118),Z6390,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z2024 u99 99),(R Z7026 u61 61),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2946,(R Z7530 u61 61),Z2946,Z2946⟩,Z5058⟩⟩,⟨⟨⟨Z300,Z5260,Z300,Z300⟩,⟨Z1401,(R Z6710 u61 61),Z1401,Z1401⟩,⟨(R Z2241 u99 99),(R Z7188 u74 74),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3251,(R Z7731 u61 61),Z3251,Z3251⟩⟩,⟨⟨Z634,Z5776,Z634,Z634⟩,⟨(R u32 Z1578 32),Z6815,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),Z7305,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3760⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6182 u74 74),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1856,Z6935,Z1856,Z1856⟩,⟨(R Z2677 u115 115),(R Z7436 u37 37),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z4806⟩,⟨⟨(R u32 Z1218 32),(R Z6448 u61 61),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z7054,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2989,(R Z7561 u55 55),Z2989,Z2989⟩,Z5091⟩⟩,⟨⟨⟨Z359,Z5303,Z359,Z359⟩,⟨(R u32 Z1432 32),Z6737,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R (R Z7219 u37 37) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3337,(R Z7758 u61 61),Z3337,Z3337⟩⟩,⟨⟨Z688,Z5990,Z688,Z688⟩,⟨(R u32 Z1629 32),Z6846,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2458 48),(R Z7331 u61 61),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3864⟩,⟨⟨Z1015,Z6254,Z1015,Z1015⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6961,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7468,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z4862⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6556 u55 55),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7088,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3032,(R Z7593 u55 55),Z3032,Z3032⟩,Z5124⟩⟩⟩,⟨⟨⟨⟨Z158,Z5167,Z158,Z158⟩,⟨Z1338,(R Z6624 u37 37),Z1338,Z1338⟩,⟨Z2179,Z7134,Z2179,Z2179⟩,⟨Z3103,Z7630,Z3103,Z3103⟩⟩,⟨⟨Z518,Z5459,Z518,Z518⟩,⟨(R Z1513 u85 85),(R Z6771 u37 37),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2343,(R (R Z7256 u61 61) u74 74),Z2343,Z2343⟩,⟨Z3515,(R (R Z7817 u37 37) u61 61),Z3515,Z3515⟩⟩,⟨⟨Z761,Z6076,Z761,Z761⟩,⟨(R u96 Z1656 96),Z6881,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2508 113),(R Z7379 u55 55),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4752⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z6322,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z1968,(R (R Z7012 u37 37) u55 55),Z1968,Z1968⟩,⟨Z2891,(R Z7514 u37 37),Z2891,Z2891⟩,Z4960⟩⟩,⟨⟨⟨Z267,Z5224,Z267,Z267⟩,⟨Z1375,Z6668,Z1375,Z1375⟩,⟨Z2212,(R Z7168 u55 55),Z2212,Z2212⟩,⟨(R (R Z3182 u54 54) u61 61),Z7712,(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z579,Z5702,Z579,Z579⟩,⟨(R u96 Z1546 96),(R Z6798 u37 37),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2378 112),(R (R Z7287 u55 55) u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3677,(R (R Z7850 u55 55) u61 61),Z3677,Z3677⟩⟩,⟨⟨Z894,Z6130,Z894,Z894⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R Z6910 u74 74),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨Z2648,Z7408,Z2648,Z2648⟩,Z4774⟩,⟨⟨(R u21 Z1159 21),Z6406,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2035 48),(R Z7036 u61 61),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,(R Z7543 u37 37),Z2965,Z2965⟩,Z5064⟩⟩,⟨⟨⟨Z320,Z5264,Z320,Z320⟩,⟨Z1407,Z6715,Z1407,Z1407⟩,⟨(R u48 Z2253 48),(R Z7200 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3261,(R (R Z7744 u37 37) u55 55),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z5923 u37 37),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1582 32),(R Z6831 u37 37),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z7313,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3764⟩,⟨⟨Z967,(R (R Z6202 u37 37) u74 74),Z967,Z967⟩,⟨Z1860,(R Z6942 u55 55),Z1860,Z1860⟩,⟨(R u118 Z2772 118),Z7446,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z4816⟩,⟨⟨(R u96 Z1236 96),Z6508,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,Z7068,Z2083,Z2083⟩,⟨Z2996,(R Z7565 u61 61),Z2996,Z2996⟩,Z5097⟩⟩,⟨⟨⟨Z378,Z5317,Z378,Z378⟩,⟨(R u96 Z1446 96),Z6742,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2308,(R Z7224 u74 74),Z2308,Z2308⟩,⟨Z3394,(R Z7767 u61 61),Z3394,Z3394⟩⟩,⟨⟨Z705,Z6006,Z705,Z705⟩,⟨(R u32 Z1638 32),(R (R Z6859 u37 37) u55 55),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2468 48),Z7350,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3876⟩,⟨⟨Z1019,Z6270,Z1019,Z1019⟩,⟨Z1942,Z6968,Z1942,Z1942⟩,⟨Z2823,Z7476,Z2823,Z2823⟩,Z4873⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6564,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2138,(R Z7094 u61 61),Z2138,Z2138⟩,⟨(R Z3046 u115 115),(R Z7605 u37 37),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5133⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5178,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1351,(R (R Z6628 u37 37) u61 61),Z1351,Z1351⟩,⟨(R Z2186 u74 74),(R Z7146 u37 37),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3138,Z7690,Z3138,Z3138⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5522,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R Z1517 u85 85),Z6779,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2350 48),(R (R Z7269 u37 37) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3591,(R Z7822 u61 61),Z3591,Z3591⟩⟩,⟨⟨Z774,Z6094,Z774,Z774⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6886,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2551 113),Z7385,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4756⟩,⟨⟨(R u21 Z1101 21),Z6342,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u35 Z1984 35),Z7016,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u113 Z2928 113),Z7520,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4989⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5240,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1381,(R Z6672 u61 61),Z1381,Z1381⟩,⟨Z2227,(R Z7172 u61 61),Z2227,Z2227⟩,⟨(R u118 Z3193 118),(R Z7719 u55 55),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z591,Z5727,Z591,Z591⟩,⟨(R u96 Z1556 96),Z6803,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),(R (R Z7292 u61 61) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3708⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6142,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u35 Z1820 35),(R (R Z6916 u61 61) u74 74),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2669,Z7413,Z2669,Z2669⟩,Z4789⟩,⟨⟨Z1192,(R Z6419 u37 37),Z1192,Z1192⟩,⟨(R u48 Z2045 48),(R Z7043 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2976,(R Z7548 u55 55),Z2976,Z2976⟩,Z5068⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5269,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1411,Z6725,Z1411,Z1411⟩,⟨(R u48 Z2261 48),(R Z7208 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7748,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5958,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z6836,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),Z7318,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3829⟩,⟨⟨Z990,(R Z6222 u74 74),Z990,Z990⟩,⟨(R Z1867 u99 99),(R Z6951 u37 37),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u118 Z2776 118),Z7451,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4839⟩,⟨⟨(R u96 Z1244 96),(R Z6532 u61 61),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7075,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3009,Z7581,Z3009,Z3009⟩,Z5106⟩⟩,⟨⟨⟨Z401,Z5368,Z401,Z401⟩,⟨(R u96 Z1457 96),(R Z6748 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2328,(R Z7241 u74 74),Z2328,Z2328⟩,⟨Z3432,(R Z7800 u37 37),Z3432,Z3432⟩⟩,⟨⟨(R Z720 u74 74),Z6022,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1644 96),Z6863,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),Z7356,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3880⟩,⟨⟨Z1030,Z6282,Z1030,Z1030⟩,⟨Z1951,Z6985,Z1951,Z1951⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7487 u61 61),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4906⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6604 u37 37),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2144,Z7118,Z2144,Z2144⟩,⟨(R Z3051 u115 115),(R Z7610 u37 37),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z5186,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R Z1357 u74 74),Z6642,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u35 Z2191 35),(R (R Z7151 u37 37) u61 61),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R Z3152 u117 117),Z7695,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u67 Z546 67),Z5601,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1522 32),Z6786,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2360 48),(R (R Z7274 u55 55) u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3617,(R Z7831 u61 61),Z3617,Z3617⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6102 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u97 97),Z6894,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7394 u55 55) u61 61),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z4760⟩,⟨⟨(R u118 Z1134 118),(R Z6372 u37 37),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2007,(R Z7021 u61 61),Z2007,Z2007⟩,⟨(R u113 Z2936 113),Z7525,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5030⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5252,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1395,(R (R Z6700 u55 55) u61 61),Z1395,Z1395⟩,⟨(R Z2237 u99 99),(R (R Z7184 u55 55) u74 74),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3234 u61 61),(R Z7727 u55 55),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z618,Z5745,Z618,Z618⟩,⟨(R u96 Z1560 96),(R Z6810 u37 37),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),(R Z7299 u37 37),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3735⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6166 u61 61),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u35 Z1827 35),Z6926,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2673,(R Z7419 u55 55),Z2673,Z2673⟩,Z4801⟩,⟨⟨(R Z1198 u85 85),Z6428,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2061 112),(R (R Z7049 u55 55) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R Z7553 u55 55),Z2984,Z2984⟩,Z5072⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5279,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1419 32),(R Z6730 u61 61),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2275 112),(R Z7213 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7753 u61 61),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z677,Z5974,Z677,Z677⟩,⟨(R u96 Z1606 96),Z6841,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),Z7325,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3859⟩,⟨⟨Z996,Z6238,Z996,Z996⟩,⟨Z1899,Z6956,Z1899,Z1899⟩,⟨(R u118 Z2780 118),(R (R Z7464 u37 37) u55 55),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4854⟩,⟨⟨Z1254,Z6542,Z1254,Z1254⟩,⟨Z2115,Z7082,Z2115,Z2115⟩,⟨Z3026,(R Z7587 u61 61),Z3026,Z3026⟩,Z5110⟩⟩,⟨⟨⟨Z472,Z5377,Z472,Z472⟩,⟨(R u21 Z1480 21),(R Z6754 u74 74),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2333,(R Z7246 u74 74),Z2333,Z2333⟩,⟨Z3437,(R Z7805 u37 37),Z3437,Z3437⟩⟩,⟨⟨Z736,Z6038,Z736,Z736⟩,⟨(R u96 Z1648 96),(R Z6868 u61 61),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R Z7361 u61 61),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3886⟩,⟨⟨Z1037,Z6297,Z1037,Z1037⟩,⟨(R u118 Z1956 118),Z6990,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7493 u37 37),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z4916⟩,⟨⟨Z1316,(R Z6608 u37 37),Z1316,Z1316⟩,⟨Z2156,(R Z7124 u55 55),Z2156,Z2156⟩,⟨Z3077,Z7615,Z3077,Z3077⟩,Z5145⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26312 ok26312)
