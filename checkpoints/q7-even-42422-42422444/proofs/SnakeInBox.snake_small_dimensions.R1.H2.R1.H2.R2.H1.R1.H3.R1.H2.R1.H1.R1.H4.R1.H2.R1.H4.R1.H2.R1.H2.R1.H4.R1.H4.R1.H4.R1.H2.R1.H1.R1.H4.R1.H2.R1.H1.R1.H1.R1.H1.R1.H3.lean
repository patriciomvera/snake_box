import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29677 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 6420151563962208682000) (lf 2113540) (lf 2113540)) (node (lf 26941055131685) (lf 9371846801737359360040) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 10805755926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 882783600209592334) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1216014783430770703) (lf 9150512881256066826256) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1523892) (lf 8043618184630142189620) (lf 1523892) (lf 1523892)) (node (lf 14295916693) (lf 93469293854762) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259417144) (lf 7748524306153106620438) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 101715094462601) (lf 9297870667660967264284) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058205) (lf 9150666037728258162766) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 1319030) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 8781713118765142343716) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 7895990176750040891422) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 141301337702412) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638241445) (lf 1044917583901540364) (lf 15638241445) (lf 15638241445)) (node (lf 3457353) (lf 129755526299716) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368207) (lf 7895909104260166680592) (lf 1368207) (lf 1368207)) (node (lf 8707709976289488486564) (lf 7895990184446622285868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 17248239642) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485231) (lf 9530425358) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 82209907429036952849055752) (lf 6862900447727854010392) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11437512784544570728470) (lf 9298122883533751631926) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 122609976631447) (lf 909835987185123398) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153060608667254972) (lf 738675009203240986) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 102815008792731) (lf 8043591149838238384156) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 10805583884) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 666607519560531976) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 107763280150566) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 7600896314765679738910) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 765700456868823054) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 91267384262668) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 1062960570653573194) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 9371657637358869921808) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221931) (lf 9371873825534146887724) (lf 131403519221931) (lf 131403519221931)) (node (lf 7583965261) (lf 141298250989604) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107241) (lf 7453250299084138692628) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525703317) (lf 8043555118842196099096) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 9371927876426256826426) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 1157554860163170378) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 127553684439066) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280076) (lf 8043699236229295472668) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 882794046778015752) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 91268592222216) (lf 17114587295) (lf 17114587295)) (node (lf 3506473) (lf 882798993372381226) (lf 3506473) (lf 3506473))) (node (node (lf 22542605918217) (lf 8043708244528061857822) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 1157509776561881108) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150634525732254580904) (lf 108859570569228) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408241) (lf 1071984262582747240) (lf 3408241) (lf 3408241)))) (node (node (node (lf 24740957921293) (lf 9371729694952907980816) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 7600977388355065577518) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 1157555957258895398) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 138555109966036) (lf 9933078548) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 10671562903) (lf 9371909843336049639448) (lf 10671562903) (lf 10671562903)) (node (lf 12550758555) (lf 8855365009061525962828) (lf 12550758555) (lf 12550758555)) (node (lf 122610245066907) (lf 1157554862176436328) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 93469494558756) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572614550798350) (lf 7379454321087469649950) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11953868503918762827780) (lf 141296773742604) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1810641) (lf 1062924286769856520) (lf 1810641) (lf 1810641)) (node (lf 3440961) (lf 1062942978467528746) (lf 3440961) (lf 3440961))) (node (node (lf 6789194545579406164104) (lf 7527046293573482151976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128657491853515) (lf 88520619114516) (lf 128657491853515) (lf 128657491853515)) (node (lf 1639371844329504812) (lf 666610818095415310) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 7600743184681767469072) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 7896134297435675148328) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 765700457674129434) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 108861181181966) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 9372080975723843518480) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363464596172608667668) (lf 7896107283534492270646) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8117540287063797563540) (lf 891820489163980868) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712016089) (lf 111060741341206) (lf 16712016089) (lf 16712016089))) (node (node (lf 7969822190145161576596) (lf 6862963500321660567580) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091037) (lf 9372081009808703979598) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 747672307484426248) (lf 16980353243) (lf 16980353243)) (node (lf 3326231) (lf 130852890460196) (lf 3326231) (lf 3326231))) (node (node (lf 1315075283132653572) (lf 9297942726354516951070) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 13893181639) (lf 130852689133580) (lf 13893181639) (lf 13893181639)) (node (lf 1876165) (lf 747687700647411724) (lf 1876165) (lf 1876165)) (node (lf 3244363) (lf 111063962566726) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630375) (lf 6420178585559972954128) (lf 1630375) (lf 1630375)) (node (lf 1062952877965025444) (lf 9371765739143089799212) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122609439694991) (lf 1157518573728776228) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762366017742) (lf 82473304375316) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 936845490254913672) (lf 7895918115857467949080) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12819292311) (lf 9372062982216054931510) (lf 12819292311) (lf 12819292311)) (node (lf 999917878962176150) (lf 1044943976006484038) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140754603065566) (lf 8560054946807259938842) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 119857371906203) (lf 7379535384781250838556) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325167) (lf 141303216980001) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 8781325793804024987656) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 909818392113397798) (lf 3490079) (lf 3490079))) (node (node (lf 161631833538599) (lf 8855274911780210950174) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259986953) (lf 1157536164438687758) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 1044928579017981964) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473761) (lf 13556957258) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740205152083657170948) (lf 9150341744470226436112) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015105904783) (lf 9372080991117006307372) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965201) (lf 1157518573862993958) (lf 7583965201) (lf 7583965201)) (node (lf 132507057856689) (lf 7453367392674450538516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 116558702772373) (lf 7379517368183718068248) (lf 116558702772373) (lf 116558702772373)) (node (lf 16711622837) (lf 7896134315027861192776) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 141300801126474) (lf 14564270233) (lf 14564270233)) (node (lf 3219847) (lf 130852219371546) (lf 3219847) (lf 3219847))) (node (node (lf 990895282853224602) (lf 8043744272225569259548) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 909815644542287880) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 765686711362863112) (lf 761937) (lf 761937)) (node (lf 3309867) (lf 108863060230186) (lf 3309867) (lf 3309867))) (node (node (lf 57727112241161) (lf 8043735266125826129950) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 765700457271476244) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 13556596748) (lf 15906726091) (lf 15906726091)) (node (lf 3506545) (lf 15838658668) (lf 3506545) (lf 3506545)))) (node (node (node (lf 42334217805837) (lf 9371765723749927010320) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 8855364992568851546158) (lf 7583703057) (lf 7583703057)) (node (lf 14631469267) (lf 17248337958) (lf 14631469267) (lf 14631469267)) (node (lf 138553767657652) (lf 7231862349700968775702) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 118209782161559) (lf 6346391615862070296604) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124061) (lf 9150666036628746534988) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 141302814392424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178765) (lf 107763145932836) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 9150341752166807830558) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 141297310679052) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 738668406630367244) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 11409473578) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 8855220874082240544808) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1157515274254319638) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 82472901722126) (lf 139104127639725) (lf 139104127639725)) (lf 3539325)))) (node (node (node (node (lf 2483200005) (lf 9297843639466133225488) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307602444) (lf 8855401018067335692328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 43435743043599) (lf 909815645750247450) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438094895) (lf 945833994992893966) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9346855575561) (lf 6420169582758764707864) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058197) (lf 9371864823832450269238) (lf 12685058197) (lf 12685058197)) (node (lf 65426781003847) (lf 1157552660737228868) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058409375531192) (lf 1044917584841736214) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 32437673631771) (lf 8043555121041219354652) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 9150666042126304673878) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 945830694041518088) (lf 14832803997) (lf 14832803997)) (node (lf 3473689) (lf 7453250308979743342630) (lf 3473689) (lf 3473689))) (node (node (lf 125905692598437) (lf 8043591150937750011934) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023109831) (lf 725160913396727822) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 909817289648668684) (lf 15638257863) (lf 15638257863)) (node (lf 3457357) (lf 1071965570885075014) (lf 3457357) (lf 3457357)))) (node (node (node (lf 22541129293829) (lf 7379409277394614468624) (lf 22541129293829) (lf 22541129293829)) (node (lf 25841409253391) (lf 7600977387255553949740) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781587041621250719886) (lf 909817295487451172) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762097385646) (lf 7231862348601457147924) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46731190542357) (lf 6346436649659320827928) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639543) (lf 8043699252721969889338) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 1071965573770756166) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 107762474844186) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 8043618171436002656284) (lf 1286173) (lf 1286173)) (node (lf 499769) (lf 725157614459142152) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 693629117324804104) (lf 14967070927) (lf 14967070927)) (node (lf 3326245) (lf 1044926380934758438) (lf 3326245) (lf 3326245))) (node (node (lf 127005875314855) (lf 7600959365160463040542) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 1157552657113350158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108474212521) (lf 11408850956) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211625) (lf 1062964968700084306) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13490266249) (lf 7600833256674315042832) (lf 13490266249) (lf 13490266249)) (node (lf 131403384938639) (lf 9150404811357684154414) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 1157533967026012198) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 108861583835156) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 8855401035659521736776) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398278171) (lf 1157552661676752978) (lf 51133398278171) (lf 51133398278171)) (node (lf 3318163) (lf 7453232293481722200100) (lf 3318163) (lf 3318163))) (node (node (lf 52228882915351) (lf 9371927859933582409756) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 1157552656710696968) (lf 2105529) (lf 2105529)) (node (lf 1056849) (lf 7748524298456525225992) (lf 1056849) (lf 1056849)) (node (lf 3424565) (lf 111062083518506) (lf 3424565) (lf 3424565))) (node (node (lf 97318121824421) (lf 8855419026968287068190) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486237360290627659) (lf 1157533965818052628) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15772246187) (lf 15570108428) (lf 15772246187) (lf 15772246187)) (lf 3449251))) (node (node (node (lf 9887797121271134789636) (lf 7600959357463881646096) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16174686383) (lf 8855401021365870575662) (lf 16174686383) (lf 16174686383)) (node (lf 12544200349672429731860) (lf 909820594022334506) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8121147447) (lf 91269531746326) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870386419859607) (lf 7379409283991684235292) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094009373) (lf 9372062994310682837068) (lf 4094009373) (lf 4094009373)) (node (lf 999919527894007962) (lf 1157555961956515948) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 8707773020082839044132) (lf 3211535) (lf 3211535))) (node (node (lf 270367) (lf 7600833264370896437278) (lf 270367) (lf 270367)) (node (lf 1026937276964864197) (lf 91270269943820) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9445732885817342951584) (lf 78073244532748) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293509) (lf 111063828348996) (lf 3293509) (lf 3293509))) (node (node (lf 163831125229611) (lf 7896026211044618059816) (lf 163831125229611) (lf 163831125229611)) (node (lf 59928551661581) (lf 909815645481811990) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 7453223274187839537166) (lf 139104396091597) (lf 139104396091597)) (lf 3441023)))) (node (node (node (node (lf 1237129) (lf 6420169578360718196752) (lf 1237129) (lf 1237129)) (node (lf 130304812884139) (lf 9372062974519473537064) (lf 130304812884139) (lf 130304812884139)) (node (lf 100948774286038799349235726) (lf 1157552657918656538) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 1062927585304739854) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26939175837705) (lf 8043483061248158040088) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482901) (lf 9371900852629469298742) (lf 1482901) (lf 1482901)) (node (lf 65426780905495) (lf 107762945015876) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711438235534327868) (lf 1071939182606008342) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1270046982769180699) (lf 7600842270470639566876) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341855) (lf 9372026973210245202010) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 9126903816) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7305793449980110340134) (lf 3244315) (lf 3244315))) (node (node (lf 1026919682631073957) (lf 9150404802561591132190) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1035945575865450695) (lf 725164211931660302) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15503777959) (lf 882796790993436684) (lf 15503777959) (lf 15503777959)) (node (lf 3391829) (lf 945866980341727306) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134925950981) (lf 8043492064049366286352) (lf 40134925950981) (lf 40134925950981)) (node (lf 34637770711055) (lf 9371864818334892130348) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465225) (lf 1157552658589745188) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946257) (lf 90169885884436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182836931263069331460) (lf 8043537104443686584344) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8120639529) (lf 8043735281518988918842) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 17248600134) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 111061009776666) (lf 1056881) (lf 1056881))) (node (node (lf 33537051025421) (lf 9371783744745506291740) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 725164211529007112) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 8781388844198808289288) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 11141038118) (lf 3309863) (lf 3309863))) (node (node (lf 15503581351) (lf 7896125284738862252062) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 88520216461326) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 1062957271447273484) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244399) (lf 14093828178) (lf 3244399) (lf 3244399)))) (node (node (node (lf 110512261243017) (lf 7600842263873569800208) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715651726) (lf 7896107279136445759534) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855378520966094717072) (lf 1044926383820439590) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980582581) (lf 127553281785876) (lf 16980582581) (lf 16980582581))) (node (node (lf 47832447049751) (lf 7896125281440327368728) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107371) (lf 9372026963314640552008) (lf 12685107371) (lf 12685107371)) (node (lf 121510733439179) (lf 115459526410322) (lf 121510733439179) (lf 121510733439179)) (node (lf 3449251) (lf 7453250307880231714852) (lf 3449251) (lf 3449251))) (node (node (lf 34636696838159) (lf 6346436652957855711262) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 1157555955245629448) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 8707809033486695284744) (lf 1827025) (lf 1827025)) (node (lf 3506491) (lf 8781695107665167712298) (lf 3506491) (lf 3506491))) (node (node (lf 128104447402121) (lf 9150666011339979096094) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410416455883) (lf 1044923634168954900) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 15972810764) (lf 68727060930605) (lf 68727060930605)) (lf 3187075))) (node (node (node (lf 43433863553039) (lf 7896125277042280857616) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879653521) (lf 9298276001523035996206) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785989) (lf 1157552658992398378) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 7748515298953851863062) (lf 8523800663) (lf 8523800663))) (node (node (lf 84628054252200188107210772) (lf 7895918118056491204636) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 9150548944137946316878) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 130852689199214) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 8560235096289913225252) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 6715398556030482104350) (lf 1319071) (lf 1319071)) (node (lf 125358554316997) (lf 141300398063628) (lf 125358554316997) (lf 125358554316997)) (node (lf 15705358564) (lf 882786895388639244) (lf 15705358564) (lf 15705358564)) (node (lf 3227975) (lf 115461874925636) (lf 3227975) (lf 3227975))) (node (node (lf 128654538801323) (lf 8043618178033072422952) (lf 128654538801323) (lf 128654538801323)) (node (lf 130306155323595) (lf 1157554856673509398) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 93468018163726) (lf 130307497500845) (lf 130307497500845)) (lf 5756068777307456864272))))) (node (node (node (node (node (lf 872488965) (lf 6715299469142098378768) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 8855355982071061905448) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769924) (lf 17248206870) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9298240007368015970476) (lf 107761669537806) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745239183) (lf 9371873810140984098832) (lf 11745239183) (lf 11745239183)) (node (lf 1523894) (lf 8855355988668131672116) (lf 1523894) (lf 1523894)) (node (lf 14564368581) (lf 141298653642794) (lf 14564368581) (lf 14564368581)) (node (lf 13872528070710259286072) (lf 891795197510860822) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 119307280507017) (lf 9371657643955939688476) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091061) (lf 9298239990318203011150) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 2105462) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 1062939679932645412) (lf 3277077) (lf 3277077))) (node (node (lf 29140078370853) (lf 8043564129339985739806) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 127554154201100) (lf 179226167328839) (lf 179226167328839)) (node (lf 1941733) (lf 10066509836) (lf 1941733) (lf 1941733)) (node (lf 3490121) (lf 1071964471373447236) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1630351) (lf 8043483056850111528976) (lf 1630351) (lf 1630351)) (node (lf 1062946280693907620) (lf 8855220876281263800364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405532717255) (lf 747687708901818404) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452495) (lf 6051207677487115059220) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114910844559497) (lf 7379409281792660979736) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639143) (lf 9371909859828724056118) (lf 12416639143) (lf 12416639143)) (node (lf 118211661586583) (lf 1157536168196784198) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975227999) (lf 90170288537626) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120409073885339) (lf 7896026204447548293148) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 88520216551438) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 81372987424776) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 891803993603883046) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 7822257243650597011486) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 882794047180668942) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 11140382732) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375457) (lf 129755928952906) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061028098951421956) (lf 7379454313390888255504) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 105015105904807) (lf 8043744281021662281772) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436448785) (lf 11007172644) (lf 5436448785) (lf 5436448785)) (node (lf 132507192074449) (lf 765693308432629780) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136316053) (lf 9371720692151699734552) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622839) (lf 9372026955618059157562) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 1071967772794011722) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 1062934182374506522) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736230924) (lf 9371864809538799108124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 1157532865501102088) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 7453250292487068925960) (lf 778333) (lf 778333)) (node (lf 3162411) (lf 107763548586026) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241189) (lf 8855364983772758523934) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 738678859507204116) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 13288128524) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3441009) (lf 130857453863016) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42333143965709) (lf 7379517363785671557136) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 8855355985369596788782) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 91270270599206) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555109966004) (lf 6272586621870053474326) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 100615985504407) (lf 9372026936926361485336) (lf 100615985504407) (lf 100615985504407)) (node (lf 855787295844155546) (lf 9298086866831360507980) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 1071984265468428392) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 7453367401470543560740) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550765582) (lf 7895963155152276619294) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459208065542299652) (lf 88520618311692) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105565) (lf 1071931486024613896) (lf 2105565) (lf 2105565)) (node (lf 3473729) (lf 129753781469226) (lf 3473729) (lf 3473729))) (node (node (lf 8560118009301034123428) (lf 7379481348182792060968) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128657491869899) (lf 141297177247764) (lf 128657491869899) (lf 128657491869899)) (node (lf 1639378441399271468) (lf 81373390077966) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3441021)))) (node (node (node (node (lf 1409392645) (lf 7895891089861657165840) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 8855364989270316662824) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523106831) (lf 882794047985975322) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574799) (lf 909805197973864462) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892968591) (lf 5829873772398985314328) (lf 13892968591) (lf 13892968591)) (node (lf 12416622757) (lf 8855337975369133785142) (lf 12416622757) (lf 12416622757)) (node (lf 1761367) (lf 1157533969039278148) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 8707809041183276679190) (lf 16712016057) (lf 16712016057))) (node (node (lf 7969822190145161576584) (lf 7379472334386467536924) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 9372026969911710318676) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 765686706262343688) (lf 14832853149) (lf 14832853149)) (node (lf 3375385) (lf 11006820388) (lf 3375385) (lf 3375385))) (node (node (lf 1315079681179164676) (lf 9371729702649489375262) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 127008023060679) (lf 10805493772) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 765702099425329164) (lf 1876133) (lf 1876133)) (node (lf 3293515) (lf 8707809067571555745862) (lf 3293515) (lf 3293515)))) (node (node (node (lf 891803995751956616) (lf 6641539514444890226704) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 1433647) (lf 7527109346167288709164) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 882795697723179044) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017710) (lf 693635714394570772) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 8043492068447412797464) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 9372080996614564446262) (lf 12282290327) (lf 12282290327)) (node (lf 999917878962077846) (lf 1157552660871446598) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140754602934462) (lf 765696606967513114) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 981886983952629915) (lf 7527109337371195686940) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 1319041) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 675614718815289352) (lf 6375989279) (lf 6375989279)) (node (lf 3178789) (lf 111061815083046) (lf 3178789) (lf 3178789))) (node (node (lf 100617059377319) (lf 9150422816960100646942) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 945844441963970574) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 1062942977795899404) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490145) (lf 8707908153360427843666) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13490069641) (lf 6420241635954756255760) (lf 13490069641) (lf 13490069641)) (node (lf 131404458746027) (lf 7379517380278345973806) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448525) (lf 882796797234806822) (lf 14027448525) (lf 14027448525)) (node (lf 132506789224625) (lf 7748515297854340235284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 954862087519273109) (lf 7527091320773662916632) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622825) (lf 8855365006862502707272) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 13557309514) (lf 16711884953) (lf 16711884953)) (node (lf 3227907) (lf 10335731738) (lf 3227907) (lf 3227907))) (node (node (lf 990895282853224596) (lf 8855419025868775440412) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 2105533) (lf 945844441561317384) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 93467615510536) (lf 729169) (lf 729169)) (node (lf 3326251) (lf 8560199070791429079082) (lf 3326251) (lf 3326251))) (node (node (lf 57727112224777) (lf 8043744273325080887326) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 882794047583322132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 1071972167417741324) (lf 15906726059) (lf 15906726059)) (node (lf 3252619) (lf 15972876398) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9887652997286160605188) (lf 7896044212248988041232) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879702701) (lf 9150512897748741242926) (lf 11879702701) (lf 11879702701)) (node (lf 14631485651) (lf 882798996258062378) (lf 14631485651) (lf 14631485651)) (node (lf 1135043460841767092) (lf 7453223278585886048278) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 12282224791) (lf 6420178592157042720796) (lf 12282224791) (lf 12282224791)) (node (lf 8389107771) (lf 9298239989218691383372) (lf 8389107771) (lf 8389107771)) (node (lf 999920078253867162) (lf 15570575464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 7453376408669798318116) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104910) (lf 9371702681051725103134) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840344261) (lf 88521021014028) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777825) (lf 882783596853706764) (lf 1777825) (lf 1777825)) (node (lf 3178821) (lf 891820486278299716) (lf 3178821) (lf 3178821))) (node (node (lf 32438747504683) (lf 9150368779262130241576) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 765700457405693974) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 693632415859687438) (lf 130307900154029) (lf 130307900154029)) (lf 3359103)))) (node (node (node (node (lf 4630683653) (lf 9371630615761105649680) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 9150548923247225389096) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197556239) (lf 945844442769276954) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648379043718479918) (lf 115458251046926) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 44531361898509) (lf 6862891440528599253016) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548469) (lf 7896134305132256542774) (lf 1548469) (lf 1548469)) (node (lf 47834326425623) (lf 1062957275004371012) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 127553416003606) (lf 2072701) (lf 2072701))) (node (node (lf 50029859676187) (lf 9297933718055750565916) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 9372026971011221946454) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 1044909887320064008) (lf 16980353229) (lf 16980353229)) (node (lf 3490073) (lf 8560054953404329705510) (lf 3490073) (lf 3490073))) (node (node (lf 125906229469349) (lf 7379517371482252951582) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430101703) (lf 1157506477624295438) (lf 14430101703) (lf 14430101703)) (node (lf 15638257831) (lf 1062939679260966924) (lf 15638257831) (lf 15638257831)) (node (lf 3490125) (lf 130855172161606) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133315338245) (lf 7526983229984559317008) (lf 40133315338245) (lf 40133315338245)) (node (lf 61026049810471) (lf 8043699245025388494892) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297806) (lf 945846092506480676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372022478413690945710) (lf 7748371182666264117268) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 29138736029701) (lf 6420223625954293252120) (lf 29138736029701) (lf 29138736029701)) (node (lf 3825639449) (lf 9371864826031473524794) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 1157555959406379078) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 7748524308352129875994) (lf 1056895) (lf 1056895))) (node (node (lf 15944730714125) (lf 8855274910680699322396) (lf 15944730714125) (lf 15944730714125)) (node (lf 499761) (lf 1157503178686709768) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 84671522357256) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 127554489745446) (lf 3162407) (lf 3162407))) (node (node (lf 15503532199) (lf 7896107270340352737310) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614661) (lf 1062938032275816462) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 891820483057057804) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244397) (lf 129756465823826) (lf 3244397) (lf 3244397)))) (node (node (node (lf 92919001391241) (lf 7895981161854204739600) (lf 92919001391241) (lf 92919001391241)) (node (lf 7010555477762724118670) (lf 9371765740242601426990) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 909818394999078950) (lf 14027432137) (lf 14027432137)) (node (lf 9445818463007429755056) (lf 111060607123476) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 30238650343447) (lf 9371765728147973521432) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576050203) (lf 9150548940839411433544) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 1157554860700041298) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 7748380198661611896868) (lf 3326211) (lf 3326211))) (node (node (lf 34636696870927) (lf 9372026939125384740892) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 1062938031873163272) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 909801899438981128) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522871) (lf 8560235099588448108586) (lf 3522871) (lf 3522871))) (node (node (lf 92919941079177) (lf 9150566932148176764958) (lf 92919941079177) (lf 92919941079177)) (node (lf 181424653697099) (lf 909815645347594260) (lf 181424653697099) (lf 181424653697099)) (node (lf 1071986469458493610) (lf 129750291808268) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3473785))) (node (node (node (lf 1171471) (lf 7896107262643771342864) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 9150548926545760272430) (lf 11879686313) (lf 11879686313)) (node (lf 12544200349672429617172) (lf 945849391041364010) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 69827109511255) (lf 7231889371298733047830) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 13745439023113) (lf 7526983236581629083676) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 9372081008709192351820) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 141303082827884) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 8781559996377811468324) (lf 3244303) (lf 3244303))) (node (node (lf 270365) (lf 8043555122140730982430) (lf 270365) (lf 270365)) (node (lf 116561924391109) (lf 93469293232140) (lf 116561924391109) (lf 116561924391109)) (node (lf 1892581) (lf 9529573388) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 8560235113882099269700) (lf 3342661) (lf 3342661))) (node (node (lf 102816082665643) (lf 8855256902879259574312) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114947084) (lf 945844442500841494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 90169483231246) (lf 139104396091565) (lf 139104396091565)) (lf 3473791)))) (node (node (node (node (lf 1368201) (lf 6862891436130552741904) (lf 1368201) (lf 1368201)) (node (lf 130304007577765) (lf 9372080988917983051816) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 1071945232335880218) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 129751902421006) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44531361882121) (lf 6198817661073102192664) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148056213) (lf 8043744286519220420662) (lf 12148056213) (lf 12148056213)) (node (lf 119311441748167) (lf 141300398473284) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025498287898684) (lf 130851950936086) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1270064574955225115) (lf 7895990175650529263644) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325111) (lf 9372063014101892137072) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 7748272096877392019464) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 7748515307749944885286) (lf 3277083) (lf 3277083))) (node (node (lf 125355869667493) (lf 9371765731446508404766) (lf 125355869667493) (lf 125355869667493)) (node (lf 1646665) (lf 738678859104550926) (lf 1646665) (lf 1646665)) (node (lf 1071984270166769830) (lf 891803990382395404) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3424597) (lf 115462277578826) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 8855148803294062952464) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049777679) (lf 7896134299634698403884) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965263) (lf 1157554857613033508) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 7231871355800711905300) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10182981046451145187332) (lf 6420241640352802766872) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8120639513) (lf 8855419042361449857082) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 945866983227408458) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 945840592062660634) (lf 2105599) (lf 2105599))) (node (node (lf 51129237069837) (lf 7527172387765978988572) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 738678858701897736) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 738665113598590984) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 7453367404769078444074) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981531660455) (lf 8043699237328807100446) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107132035271) (lf 141296774594574) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063176) (lf 1071964470836232204) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3285391) (lf 8781713156148537688168) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900812294652559497) (lf 7895990169053459496976) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8781505959783715618958) (lf 8855337970971087274030) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1157552658723962918) (lf 1728595) (lf 1728595)) (node (lf 16711852213) (lf 129752305074196) (lf 16711852213) (lf 16711852213))) (node (node (lf 1252047977422454807) (lf 7896134288639582126104) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107355) (lf 9372062992111659581512) (lf 12685107355) (lf 12685107355)) (node (lf 121510733439131) (lf 141301337997394) (lf 121510733439131) (lf 121510733439131)) (node (lf 3482023) (lf 8560054952304818077732) (lf 3482023) (lf 3482023))) (node (node (lf 52228882882575) (lf 6420223629252828135454) (lf 52228882882575) (lf 52228882882575)) (node (lf 1613893) (lf 88519813808136) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 8781596009781667708936) (lf 2105567) (lf 2105567)) (node (lf 3350935) (lf 1044928579958013994) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 9372026940224896368670) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173398221003) (lf 1157552657516003348) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129722466349) (lf 966668) (lf 62129722466349) (lf 62129722466349)) (lf 3219847))) (node (node (node (lf 43433863667727) (lf 9298077826646756917264) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 9372062977818008420398) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 1157554858015686698) (lf 14832804051) (lf 14832804051)) (node (lf 8523800631) (lf 8560172038198548529174) (lf 8523800631) (lf 8523800631))) (node (node (lf 84628054252200188107210760) (lf 8043492070646436053020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 9298122896727891165262) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 141303217045614) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 115459727441956) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 6862972508620426952734) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 108862456250380) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 945837291111350284) (lf 15906709733) (lf 15906709733)) (node (lf 3260743) (lf 1044942873609175108) (lf 3260743) (lf 3260743))) (node (node (lf 128655344107691) (lf 7600959370658021179432) (lf 128655344107691) (lf 128655344107691)) (node (lf 121509793849541) (lf 1157555956185153558) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127393965) (lf 7305793436785970806798) (lf 139104127393965) (lf 139104127393965)) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 1409359877) (lf 6862873421732043227152) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898341) (lf 9298077839840896450600) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472298815690) (lf 738678859909857306) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298226494919463764140) (lf 7453376396575170412558) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13892722831) (lf 8043744265628499492880) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 8043744285419708792884) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 11409825834) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445145505848) (lf 108861718052886) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715094446217) (lf 6862945485923151052828) (lf 101715094446217) (lf 101715094446217)) (node (lf 12684992669) (lf 9372026966613175435342) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 666607512983797768) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 129753378816036) (lf 3211543) (lf 3211543))) (node (node (lf 10773132750418941878276) (lf 8855220868584682405918) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 118211393167559) (lf 141302814277644) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 882790193923571724) (lf 15906676933) (lf 15906676933)) (node (lf 3162443) (lf 130855037943876) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368215) (lf 6198817656675055681552) (lf 1368215) (lf 1368215)) (node (lf 1062952877965025450) (lf 9371729710346070769708) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 113813078204559) (lf 1157516374705487908) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407143362735) (lf 7231799298206673846292) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 936845490254913678) (lf 7526983234382605828120) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416639127) (lf 9150666024534118629430) (lf 12416639127) (lf 12416639127)) (node (lf 999917878962176198) (lf 945864784204152902) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14093889002893308837950) (lf 747682208457998362) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 120409073901723) (lf 8043600157037493141532) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 91270270689318) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 8559964864919107715080) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 108862791794726) (lf 3408159) (lf 3408159))) (node (node (lf 161631296618535) (lf 7896044219945569435678) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535120453641) (lf 891801246435426318) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 882798990016725004) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408225) (lf 1071967769908330570) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205143287027277828) (lf 7822176171160722800656) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 96218744414351) (lf 9150666019036560490540) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965257) (lf 17248321572) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074417) (lf 93468420816916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117110136348821) (lf 7600842268271616311320) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 9298077857433082495048) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 1157555959674814538) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 129752707727386) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 8043708243428550230044) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1548473) (lf 891801246032773128) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 7748398197666958622728) (lf 778321) (lf 778321)) (node (lf 3195179) (lf 7453376411968333201450) (lf 3195179) (lf 3195179))) (node (node (lf 26940786663433) (lf 9150512888952648220702) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 747686058761961492) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052578913616040) (lf 945866977925742604) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457393) (lf 15570223208) (lf 3457393) (lf 3457393)))) (node (node (node (lf 42334217707533) (lf 7896026197850478526480) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 9298077843139431333934) (lf 3288670225) (lf 3288670225)) (node (lf 119861130461395) (lf 141298385207334) (lf 119861130461395) (lf 119861130461395)) (node (lf 138555109834932) (lf 8707556839604143472662) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 12282175639) (lf 9372080980121890029592) (lf 12282175639) (lf 12282175639)) (node (lf 4094124085) (lf 8855392030659290234956) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 1157555961688080488) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 7748515306650433257508) (lf 3211529) (lf 3211529))) (node (node (lf 87421577519247) (lf 8043537107742221467678) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463588810756) (lf 141297176444940) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810593) (lf 130851011411976) (lf 1810593) (lf 1810593)) (node (lf 3506497) (lf 1071950177722286122) (lf 3506497) (lf 3506497))) (node (node (lf 8560118009301034123400) (lf 7600842277067709333544) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 10805739540) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 7748308128972945932302) (lf 132507057873101) (lf 132507057873101)) (lf 3473789)))) (node (node (node (node (lf 2483134469) (lf 8043465042451602014224) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 9150512894450206359592) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232104534087) (lf 891801247240732698) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574767) (lf 111060204470286) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927837191354318991) (lf 6198808653873847435288) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1515701) (lf 9150485880549023481910) (lf 1515701) (lf 1515701)) (node (lf 48934106587159) (lf 909834887673495620) (lf 48934106587159) (lf 48934106587159)) (node (lf 16711884985) (lf 945838393039405078) (lf 16711884985) (lf 16711884985))) (node (node (lf 7969822190145161560200) (lf 7527046286976412385308) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 9372062998708729348180) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 882780298318807048) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 7231889380094826070054) (lf 3408153) (lf 3408153))) (node (node (lf 1315079681447600132) (lf 6862999530218191224862) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14430052551) (lf 1318924) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 882795691481792524) (lf 15369543845) (lf 15369543845)) (node (lf 3342667) (lf 115462009143366) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 6715326490739862650896) (lf 1122313) (lf 1122313)) (node (lf 26941189349391) (lf 8043618180232095678508) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297862) (lf 891802896977936420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 6125057704176870785044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944596496389) (lf 8855148807692109463576) (lf 15944596496389) (lf 15944596496389)) (node (lf 855785096552431766) (lf 7896107285733515526202) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901719) (lf 1062958374515998790) (lf 8120901719) (lf 8120901719)) (node (lf 1153061708313116862) (lf 93468823470106) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 119859250954395) (lf 7822257242551085383708) (lf 119859250954395) (lf 119859250954395)) (node (lf 516153) (lf 88519812939784) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 82472499068936) (lf 8523603999) (lf 8523603999)) (node (lf 3195173) (lf 8560235097389424853030) (lf 3195173) (lf 3195173))) (node (node (lf 127005338443943) (lf 9297996769550045495326) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877828) (lf 1157540562485264398) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 1071950177184858124) (lf 128108608430249) (lf 128108608430249)) (node (lf 3514795) (lf 8781695129655400267858) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11342651529) (lf 6715389541134645952528) (lf 11342651529) (lf 11342651529)) (node (lf 131403384971407) (lf 7600878309163263246382) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448521) (lf 1157532867514368038) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107210014928) (lf 107762072190996) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 116560313385109) (lf 7896026202248525037592) (lf 116560313385109) (lf 116560313385109)) (node (lf 16711622809) (lf 9150512912042392404040) (lf 16711622809) (lf 16711622809)) (node (lf 9150562459341049888920) (lf 17248632906) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3260675) (lf 7231871364596804927524) (lf 3260675) (lf 3260675))) (node (node (lf 17044242358287) (lf 9150566931048665137180) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 1157540562082611208) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 7748515291257270468616) (lf 1056857) (lf 1056857)) (node (lf 3457325) (lf 8707773023381373927466) (lf 3457325) (lf 3457325))) (node (node (lf 89464347826477860678582280) (lf 8855401012569777553438) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443753096) (lf 1157532866306408468) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 14093533196) (lf 16040943819) (lf 16040943819)) (lf 3408249))) (node (node (node (lf 9887797112474236461060) (lf 8043618164838932889616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879702697) (lf 9298086850338686091310) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 891806195512819754) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 90170020102166) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782210711) (lf 6641539521041959993372) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 9372026965513663807564) (lf 4094074909) (lf 4094074909)) (node (lf 999920078253801626) (lf 17248878696) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 8781541981979301953572) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843072142) (lf 6862963501421172195358) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 90170758299660) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105553) (lf 891790796242665484) (lf 2105553) (lf 2105553)) (node (lf 3195205) (lf 108864805060676) (lf 3195205) (lf 3195205))) (node (node (lf 163830319906859) (lf 9371729708147047514152) (lf 163830319906859) (lf 163830319906859)) (node (lf 51132458688525) (lf 1157518572789252118) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507057823949) (lf 84671925010446) (lf 132507057823949) (lf 132507057823949)) (lf 3383707)))) (node (node (node (node (lf 4630814725) (lf 5829873768000938803216) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 9371909852132142661672) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197523471) (lf 1157540563290570778) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740299874350) (lf 1044913186795225102) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 26939175854089) (lf 7526974227183351070744) (lf 26939175854089) (lf 26939175854089)) (node (lf 12148056213) (lf 9150512902146787754038) (lf 12148056213) (lf 12148056213)) (node (lf 65426781003799) (lf 1157554859760517188) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711438235534458972) (lf 1062931983351250966) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 50031738724379) (lf 6862972507520915324956) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 9372062999808240975958) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1071931485486940168) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 8707628905994274553894) (lf 3522841) (lf 3522841))) (node (node (lf 125906229502117) (lf 7896026205547059920926) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 725162012908371982) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 90167872618508) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 13288521798) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541666164741) (lf 7600770206279531741200) (lf 22541666164741) (lf 22541666164741)) (node (lf 34637770743823) (lf 8855355984270085161004) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125265038) (lf 1157540563961659428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 8781388850795878055956) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 6715371531134182948888) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 8043708259921224646714) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 141300532691014) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 891797396534116378) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025429) (lf 9150422815860589019164) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 725160912994074632) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 7231862342004387381256) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 129753513033766) (lf 3211559) (lf 3211559))) (node (node (lf 12282355879) (lf 8043681222930297585694) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125765) (lf 1157554856136638478) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803241) (lf 909834881834975244) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309933) (lf 1071972167954841682) (lf 3309933) (lf 3309933)))) (node (node (node (lf 110511187435657) (lf 7379481334988652527632) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959783715651750) (lf 8043618181331607306286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 945847192018108454) (lf 16174948557) (lf 16174948557)) (node (lf 974931) (lf 945837293527777300) (lf 974931) (lf 974931))) (node (node (lf 47830836387863) (lf 8043618169236979400728) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455803985946) (lf 9298122893429356281928) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 50033349713947) (lf 1071972170840522834) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 91270471270436) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915343) (lf 9372062967922403770396) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 1157554855733985288) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 111059801817096) (lf 1827037) (lf 1827037)) (node (lf 3359035) (lf 8781596028473365381162) (lf 3359035) (lf 3359035))) (node (node (lf 128104447402149) (lf 9298140884738121613342) (lf 128104447402149) (lf 128104447402149)) (node (lf 181425459003467) (lf 945844442366623764) (lf 181425459003467) (lf 181425459003467)) (node (lf 1941613) (lf 15838576652) (lf 1941613) (lf 1941613)) (lf 3506553))) (node (node (node (lf 25840603766799) (lf 8043681215233716191248) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 9371909855430677545006) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 1157540564364312618) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511223) (lf 93468555034646) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 31337759301653) (lf 7600770212876601507868) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107741) (lf 8043744299713359953998) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 15839010924) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 909817292601770020) (lf 3293455) (lf 3293455))) (node (node (lf 270361) (lf 8855211861385427648542) (lf 270361) (lf 270361)) (node (lf 125358017413317) (lf 141298653020172) (lf 125358017413317) (lf 125358017413317)) (node (lf 1925349) (lf 738671705165299724) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 8707809066472044118084) (lf 3162439) (lf 3162439))) (node (node (lf 129205167038635) (lf 9150404808059149271080) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114897932) (lf 1157540563022135318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 91268994875406) (lf 132507057627309) (lf 132507057627309)) (lf 3506559)))) (node (node (node (node (lf 1630345) (lf 7379400270195359711248) (lf 1630345) (lf 1630345)) (node (lf 130304812884133) (lf 7527055302971760164908) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300615) (lf 141297579900954) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 1071934784559497230) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907429036952849072140) (lf 6346391613663047041048) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 8855401025763917086774) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 13154656324) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025498287898684) (lf 10067296278) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1270064576834273307) (lf 8043564128240474112028) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325103) (lf 9372081028500401651824) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 78074452492296) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 8707745999584586399782) (lf 3391773) (lf 3391773))) (node (node (lf 125356406538405) (lf 7379535385880762466334) (lf 125356406538405) (lf 125356406538405)) (node (lf 44535120453701) (lf 1157515273717448718) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1044926379994693644) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 1044946172144058442) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40133852274697) (lf 9150296708473952649232) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318524510375) (lf 8855364991469339918380) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465169) (lf 1071946882073083940) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 91269397528596) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10182981059645553156100) (lf 7527046284777389129752) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639157) (lf 9150566947541339553850) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 1044946175029739594) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 115459056353306) (lf 2105597) (lf 2105597))) (node (node (lf 51129237020685) (lf 8043681221830785957916) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564857) (lf 747686057956655112) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 90169080578056) (lf 17114587343) (lf 17114587343)) (node (lf 3424553) (lf 7748515309948968140842) (lf 3424553) (lf 3424553))) (node (node (lf 1384489) (lf 9371864810638310735902) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 10805690382) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063144) (lf 107760058925068) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342703) (lf 1062977063327989864) (lf 3342703) (lf 3342703)))) (node (node (node (lf 15944059559941) (lf 8855220860888101011472) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 9150485876150976970798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 1157554857747251238) (lf 5839167571) (lf 5839167571)) (node (lf 16980287669) (lf 1071938083094380564) (lf 16980287669) (lf 16980287669))) (node (node (lf 1252047979033067543) (lf 8043744270026546003992) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325099) (lf 9372081006510169096264) (lf 12819325099) (lf 12819325099)) (node (lf 121510733373595) (lf 14094180434) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 8707628904894762926116) (lf 3514795) (lf 3514795))) (node (node (lf 86441664234464075638292494) (lf 6715371534432717832222) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 10805641224) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 945830696458010632) (lf 1826977) (lf 1826977)) (node (lf 3375425) (lf 127554758180906) (lf 3375425) (lf 3375425))) (node (node (lf 128104447385737) (lf 9372062969021915398174) (lf 128104447385737) (lf 128104447385737)) (node (lf 119860593524939) (lf 1157554856539291668) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792233005) (lf 6051198666989325418510) (lf 68726792233005) (lf 68726792233005)) (lf 3375485))) (node (node (node (lf 1216014782356914191) (lf 9371864802941729341456) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12550856885) (lf 9372080992216517935150) (lf 12550856885) (lf 12550856885)) (node (lf 14295916741) (lf 1071950180607967274) (lf 14295916741) (lf 14295916741)) (node (lf 7986667575) (lf 882787998256103446) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107194376) (lf 8855148809891132719132) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 9371909873022863589454) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 15973228654) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 8781695104366632828964) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 7379481342685233922078) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 111061479538700) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908965) (lf 9932275724) (lf 1908965) (lf 1908965)) (node (lf 3293511) (lf 127556503011396) (lf 3293511) (lf 3293511))) (node (node (lf 128655344124075) (lf 7896107275837910876200) (lf 128655344124075) (lf 128655344124075)) (node (lf 130305886871749) (lf 88520753332246) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 7748515294555805351950) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 6198790635077291409424))))) (node (node (node (node (node (lf 2483101701) (lf 7526956208386795044880) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 9371864816135868874792) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298815684) (lf 747686059164614682) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9298240007367613317292) (lf 7748524301755060109326) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113810124972175) (lf 9372026932528314974224) (lf 113810124972175) (lf 113810124972175)) (node (lf 1387141674337476628) (lf 9372026952319524274228) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14295802005) (lf 17248370730) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070709319761976) (lf 909809596020375574) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 7969714099905612644488) (lf 8043537106642709839900) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980091053) (lf 9372062995410194464846) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 738665108095467528) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 1071946879187402788) (lf 3277079) (lf 3277079))) (node (node (lf 1315079681447624741) (lf 9150368773764572102686) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486189767) (lf 141303082745868) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676901) (lf 10334978060) (lf 15906676901) (lf 15906676901)) (node (lf 3195211) (lf 13154304068) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630359) (lf 6346391609265000529936) (lf 1630359) (lf 1630359)) (node (lf 1062952877763674276) (lf 7896026213243641315372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131406606491851) (lf 765702107411333156) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773255855) (lf 675621315885056020) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7674638256168252850312) (lf 7600770210677578252312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292327) (lf 9372026953419035902006) (lf 12819292327) (lf 12819292327)) (node (lf 8191327264458147414166) (lf 1157540566243360838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093889002892771967038) (lf 91269800181786) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 102265185861787) (lf 9371765730346996776988) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819226783) (lf 141303082745889) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 8707538817509052563464) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 8707773021182350671910) (lf 3473695) (lf 3473695))) (node (node (lf 161631833489447) (lf 8043618172535514284062) (lf 161631833489447) (lf 161631833489447)) (node (lf 48933166964745) (lf 909815644944941070) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621361844068098088) (lf 909820588183601164) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440993) (lf 130855440597066) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205152083120300036) (lf 8043537100045640073232) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403384971431) (lf 9372026947921477763116) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436416017) (lf 765703206922960934) (lf 5436416017) (lf 5436416017)) (node (lf 132507057856721) (lf 7305793440084505690132) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 98966516727957) (lf 8043564126041450856472) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416622745) (lf 9371864833728054919240) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 111061479899210) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 1071941381629263898) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939732) (lf 8043735265026314502172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548465) (lf 1157533965012746248) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 8781415865796572561416) (lf 761945) (lf 761945)) (node (lf 3244331) (lf 7748524317148222898218) (lf 3244331) (lf 3244331))) (node (node (lf 31338833174537) (lf 9371873817837565493278) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769540) (lf 1157516373631746068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 111058593857548) (lf 16040960235) (lf 16040960235)) (node (lf 3482023) (lf 130857722298476) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143932933) (lf 9150404794865009737744) (lf 42333143932933) (lf 42333143932933)) (node (lf 7583703081) (lf 7896134300734210031662) (lf 7583703081) (lf 7583703081)) (node (lf 14363033811) (lf 11141390374) (lf 14363033811) (lf 14363033811)) (node (lf 136354744402100) (lf 84672461881366) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 14429659287) (lf 6198817663272125448220) (lf 14429659287) (lf 14429659287)) (node (lf 4094124077) (lf 9298122895628379537484) (lf 4094124077) (lf 4094124077)) (node (lf 999920078253867210) (lf 127554154315880) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 882795694837497892) (lf 3293449) (lf 3293449))) (node (node (lf 7010483411371519295630) (lf 8855193846986918133790) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463857246212) (lf 88520752545804) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777873) (lf 9127772168) (lf 1777873) (lf 1777873)) (node (lf 3522881) (lf 130853293113386) (lf 3522881) (lf 3522881))) (node (node (lf 8560118009301034107016) (lf 7895990182247599030312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535388921869) (lf 17248190484) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057873069) (lf 675618017350172686) (lf 132507057873069) (lf 132507057873069)) (lf 3506557)))) (node (node (node (node (lf 4630618117) (lf 8855121781696298680336) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 9371873823335123632168) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 1157533966220705818) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 8560235084195285319694) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1187857) (lf 6346382606463792283672) (lf 1187857) (lf 1187857)) (node (lf 12685058213) (lf 9371846809433940754486) (lf 12685058213) (lf 12685058213)) (node (lf 52232641470487) (lf 1044942876494856260) (lf 52232641470487) (lf 52232641470487)) (node (lf 136904835801273) (lf 115458787917846) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 7600833263271384809500) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9372081013107238862932) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 891787497707765768) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 7305676356389798494246) (lf 3424537) (lf 3424537))) (node (node (lf 99517413531813) (lf 7600869293167915466782) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503794375) (lf 2105356) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 891802890870751244) (lf 16040927463) (lf 16040927463)) (node (lf 3391821) (lf 129755660517446) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13745036271621) (lf 6862900443329807499280) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941189316623) (lf 7527172396562072010796) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1157533966891794468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762365821102) (lf 6272631656766815633428) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 29139004497941) (lf 9371657641756916432920) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 8043681238323460374586) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 1157554859894734918) (lf 5973401625) (lf 5973401625)) (node (lf 1153061708313116862) (lf 882790197279359002) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 119859250970779) (lf 7896044218846057807900) (lf 119859250970779) (lf 119859250970779)) (node (lf 516145) (lf 141296371073032) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 8707556831907562078216) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 115459861659686) (lf 3309861) (lf 3309861))) (node (node (lf 12282306727) (lf 9371783745845017919518) (lf 12282306727) (lf 12282306727)) (node (lf 99135754527527676485877768) (lf 1044923633766301710) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 93466407550988) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539297) (lf 127557442535506) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13490135177) (lf 7379472327789397770256) (lf 13490135177) (lf 13490135177)) (node (lf 131404458746023) (lf 7896026214343152943150) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948559) (lf 891803996489564198) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107209818288) (lf 891794097999233044) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 116560313417877) (lf 8855256894083166552088) (lf 116560313417877) (lf 116560313417877)) (node (lf 1531963) (lf 9371873840927309676616) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1044950573076250706) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 7305658340891777351716) (lf 3293443) (lf 3293443))) (node (node (lf 34636696870935) (lf 9298140883638609985564) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 1044923633363648520) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 107761266884616) (lf 729121) (lf 729121)) (node (lf 3506477) (lf 909820591136653354) (lf 3506477) (lf 3506477))) (node (node (lf 89464347826477860678565896) (lf 9371909846634584522782) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 891801246838079508) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 127551268519948) (lf 16040943787) (lf 16040943787)) (lf 3424633))) (node (node (node (lf 9887797121270329483268) (lf 7527172381168909221904) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 9371873826633658515502) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 1157533967294447658) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 747680009434742806) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 6862900449926877265948) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 9298276018015710412876) (lf 8389107765) (lf 8389107765)) (node (lf 990912328639266970) (lf 1071986464491683948) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 108862657576996) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 7527046288075924013086) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 141298250317836) (lf 125908377247941) (lf 125908377247941)) (node (lf 1712289) (lf 1044913185854963724) (lf 1712289) (lf 1712289)) (node (lf 3227973) (lf 909834884787814468) (lf 3227973) (lf 3227973))) (node (node (lf 163831125213227) (lf 7379517376979811090472) (lf 163831125213227) (lf 163831125213227)) (node (lf 59928551710733) (lf 1157533965952270358) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057823917) (lf 7231862345302922264590) (lf 132507057823917) (lf 132507057823917)) (lf 3408255)))) (node (node (node (node (lf 1171593) (lf 6198808649475800924176) (lf 1171593) (lf 1171593)) (node (lf 130303739125925) (lf 9372026945722454507560) (lf 130303739125925) (lf 130303739125925)) (node (lf 61029271330831) (lf 1044923634571608090) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192058063) (lf 127552879132686) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44531361898505) (lf 7895909108658213191704) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482917) (lf 9371873831031705026614) (lf 1482917) (lf 1482917)) (node (lf 65427317907479) (lf 1071964474259128388) (lf 65427317907479) (lf 65427317907479)) (node (lf 1711438235534458940) (lf 129752439291926) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 50031738740763) (lf 7527055294175667142684) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 9372081014206750490710) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 74774709633032) (lf 16980353181) (lf 16980353181)) (node (lf 3195163) (lf 93469628776486) (lf 3195163) (lf 3195163))) (node (node (lf 98967590600869) (lf 8855256897381701435422) (lf 98967590600869) (lf 98967590600869)) (node (lf 15503909063) (lf 1157507577135939598) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 11006148620) (lf 16040911015) (lf 16040911015)) (node (lf 3277139) (lf 8781596046065551425610) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133852209157) (lf 7895918111459421437968) (lf 40133852209157) (lf 40133852209157)) (node (lf 61026049810447) (lf 9150503889449974857772) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092016033906830) (lf 1044925284308811812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 738671710668357652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 7895963151853741735960) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 8855364999165921312826) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 13288874054) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 108861986488346) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069845) (lf 9297996768450533867548) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056825) (lf 1157506477221642248) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 7748371176069194350600) (lf 14967038159) (lf 14967038159)) (node (lf 3227943) (lf 130853024677926) (lf 3227943) (lf 3227943))) (node (node (lf 127005875364007) (lf 7600977379558972555294) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 1071945231530573838) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 945863679390810124) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211631) (lf 130855977467986) (lf 3211631) (lf 3211631)))) (node (node (node (lf 110512261177481) (lf 7527055287578597376016) (lf 110512261177481) (lf 110512261177481)) (node (lf 8781442908838841073806) (lf 7600959373956556062766) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 1157540564095877158) (lf 14027432081) (lf 14027432081)) (node (lf 16980582613) (lf 115458653700116) (lf 16980582613) (lf 16980582613))) (node (node (lf 47832447000599) (lf 7896107267041817853976) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371881811994) (lf 9371909869724328706120) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 12765570287955624935450) (lf 1157555960211685458) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3416479) (lf 7231889378995314442276) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431771) (lf 9372080982320913285148) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 1071945231127920648) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 8560235080896750436360) (lf 1827033) (lf 1827033)) (node (lf 3473723) (lf 115460130095146) (lf 3473723) (lf 3473723))) (node (node (lf 128105521160359) (lf 9371927861033094037534) (lf 128105521160359) (lf 128105521160359)) (node (lf 181425459019851) (lf 1157540562887917588) (lf 181425459019851) (lf 181425459019851)) (node (lf 68727060930637) (lf 130849803452428) (lf 68727060930637) (lf 68727060930637)) (lf 3539321))) (node (node (node (lf 43432789811215) (lf 7600977371862391160848) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686381) (lf 9150666020136072118318) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 1044928582843695146) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 7305793441184017317910) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 48929945346069) (lf 7822131141761518780444) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107381) (lf 8855401038958056620110) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 17248911468) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 111061680865316) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 9371720695450234617886) (lf 270353) (lf 270353)) (node (lf 125358554284229) (lf 107762944606220) (lf 125358554284229) (lf 125358554284229)) (node (lf 1925351) (lf 765693303332175884) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 945863681806843972) (lf 3211591) (lf 3211591))) (node (node (lf 102266259734699) (lf 9371765736944066543656) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912724082885) (lf 1157552657650221078) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 765690009897746446) (lf 139104127590573) (lf 139104127590573)) (lf 3539327)))) (node (node (node (node (lf 1237135) (lf 7600761199080276983824) (lf 1237135) (lf 1237135)) (node (lf 846773498580123812) (lf 7600842279266732589100) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 131405666967755) (lf 10805788698) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 130851414065166) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 82209907429036952849072136) (lf 6420178589958019465240) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 9150548930943806783542) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 17248583748) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980484317) (lf 6272631660065350516762) (lf 16980484317) (lf 16980484317))) (node (node (lf 1270064576834289691) (lf 6862999529118679597084) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325087) (lf 9372081032898448162936) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 6051198663690790535176) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 882796794349125670) (lf 3440925) (lf 3440925))) (node (node (lf 125356406571173) (lf 7527109338470707314718) (lf 125356406571173) (lf 125356406571173)) (node (lf 48933166964805) (lf 747686058359308302) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 1062940778772611084) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 127556905664586) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926016521) (lf 9297870661063897497616) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524510351) (lf 9298086849239174463532) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436448841) (lf 90170758971428) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279994892218925104) (lf 7231889370199221420052) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 99516339658901) (lf 7895981166252251250712) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639145) (lf 9298140900131284402234) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 1157552661139882058) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 1044919783864991770) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280084) (lf 7600977378459460927516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 765700456466169864) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 7748380183268449107976) (lf 14966972575) (lf 14966972575)) (node (lf 3457321) (lf 8560172049193664806954) (lf 3457321) (lf 3457321))) (node (node (lf 31338833174565) (lf 7896134291938117009438) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 17248141326) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 13153894412) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375473) (lf 129757942218856) (lf 3375473) (lf 3375473)))) (node (node (node (lf 42332338626565) (lf 9150368766067990708240) (lf 42332338626565) (lf 42332338626565)) (node (lf 3288719377) (lf 9371846805035894243374) (lf 3288719377) (lf 3288719377)) (node (lf 6107619411) (lf 1071947981584711718) (lf 6107619411) (lf 6107619411)) (node (lf 15369674933) (lf 130851816718356) (lf 15369674933) (lf 15369674933))) (node (node (lf 1252047979033116695) (lf 8855401009271242670104) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325083) (lf 8043708269816829296716) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066955) (lf 17248698450) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 765702104525652004) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798358) (lf 6862945487022662680606) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463857270853) (lf 88520215609356) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 115457848393736) (lf 1810649) (lf 1810649)) (node (lf 3408193) (lf 8781713122063677227050) (lf 3408193) (lf 3408193))) (node (node (lf 128104984289417) (lf 9372080983420424912926) (lf 128104984289417) (lf 128104984289417)) (node (lf 128656686547147) (lf 1071945231933227028) (lf 128656686547147) (lf 128656686547147)) (node (lf 1639378441600868428) (lf 7231790287708884205582) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3391869))) (node (node (node (lf 1216014783430656015) (lf 7896134284241535614992) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1491124) (lf 9371765743541136310324) (lf 1491124) (lf 1491124)) (node (lf 117112149942421) (lf 1157555957527330858) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 107762206408726) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84122774184073) (lf 9150296715071022415900) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 8855419053356566134862) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 17248927854) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 127554355527716) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 7600842271570151194654) (lf 1319057) (lf 1319057)) (node (lf 179225630408775) (lf 115459526115340) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638241477) (lf 882787994900283404) (lf 15638241477) (lf 15638241477)) (node (lf 3342663) (lf 1062957272118689860) (lf 3342663) (lf 3342663))) (node (node (lf 1417261) (lf 9150485872852442087464) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 141297311465494) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007368016167084) (lf 8707745986390446866446) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 6346364587667236257808))))))
set_option maxRecDepth 524288 in
private def p29677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c4fb88d30f82043431f8059088a2a3a362c2f50a061a1c34e854b8f9a11c63f087de86bf1b0435e90f70baa1aec35f8aa9154e2aac358856306ae0d2c36289f70572099c1af80ab08e21a1c3e687cf0dae1b643ef87c30c7e152434e82f521e911c61af80ab0d761afc55484b921d2234a1afc6bb0d7e2aa436289f70572116c35e90f715561ac4238835f0e62152c3434bcd8ada0d5c1aa80a88a971ac435e86bb15561afc55490f708b61b144fb82b908e20d7c54c86c1154e099c63d85fd0baa15b42b4854b095a12d431f8aa3151e1f0c1b486d90af21cf41c581cf005a0f22398c6bb0d822a9c13386bf15520ae487b85d50d6215b41ab83550f9e1f4c36c86db0f861cfc31f81cf089200b4054886888e312c427d868708e21eac3e6435f8d8a1b0435e8c7b0bfa17fc0ff90f70d762a641af848117b51b4600a86d106cd0d7e35d8a990d7e0f9435e86c10b8a0e6c1b4835f050a198a1afc35f20322f321afc35f002a1b463b9903503191b1636086bd18f617f41f285ff03fe43dc35f835506a20d2c1a181bd0cc2198c2bc901908da11f4142818f0e62164c36886c5178e061c3b8d055034d1b461aa835106960d0c84c46c580220614395872f0d8a1b44399877106ce069c6264731987232445ed80110e62061287cc72f20a31e843b847318e6241441b350f798f61aec35f8aa90d822a9c35e856d0ad216742d0859f13ee2a3c2c185ff0bfa19848798369078d1c5636f8714a1eb052c49350f38d7e1af41aa83510af2198c2cc818f03c531ee2ba86bf0d7a172c87186610b921aec55486c1154e15b41aa834b043e31ec30390c521e32a3c2cf8ceca1df045461050ed85c60a0a63dc6bf0d7a1b042b6856306aa0d2c10f85ff0c0e15dc2e485bb08060da4330463198f62e1c1038c3a8c5f18c42bb862ea1d70b8414150e98ad20d5c1a890e78212006408650e59972103c67f50e38b164022870d0e119a51e5e00087970f761b32870c65519e527862d089e0a1bf011c39986e38fb21b8a86ec73b208341041c050db8d821af42e585fca1b309cc0c781e09227436417582e71225436648482f3126d435e8568760a18f114c86350b18ab61aec85850d58686156c0b550d3857e4346162827ea19f0b1c13f50cd83560ab2865c17b0291432603c8077113d431e1b483c8a167113429890c1216615c41ec84c306f12de65bb8b7906b143161b4850d0805430e2d685b10af1194e3608652a18314142838378a17f0f6421750bd914e01d446250bb8ebe0ce285cc31d06460a0a859c44d216615c24d8c9b100f201dc4be49b1936201d452b475d8eba0ce285bc18f03cd42d6370875505ad42ce1da842ea16310bc21a85cd0c5542be36f87aea15b1b643e750ab8aa61c743f087a4a15317342bc50a782f614540a447ab8fc21e623c9c6dd0f56154a3a7c4ff0bba08441fa874f0f5a1e4a3aec75d0fd71fb43f550a58e2e1c163ed8704a147079401483ca8e331f2c38c50a18afe0dda121c24303f9427e2cc8578a13b121c064509b96de2db41ac5099988631141ac509782fa42242b48358a12b1f443a84bc7978a2f1c1ac509382f205f444d5091988e31241ac508f88fa11a2846c2990501422e14a80c6a00b0f4c80281ee89930a5c13f410b82fa1324085508982fa042a0b3c179063e059a378c6f10fb61e1a843c08121021de2842c5950af1420e2e78578a1031f2c379507f857a0ab283ec58d0af141ee2e883e2891f123c2468552a0f3120423450778b2a3d92831c29d20c541d63f0871ca0e71ae431e907186721f143e38762a0df11fc234506d876e0e62835c58b0af141a63f68794a0cf40141ea50658536067a831c2cf05051c1e3dd8706a0c31b0435e86bb16121834581505f8ada0d5c1aa80a4a07b40f41bf505d8f421df282dd01507ad416682781f08d971b2c000478b846207c2364c6c10d761d143a486c90da21cd43c581a507ae08ac204862ea0af062c82ad01b0e65414e005902d000240e680987188e971b0435f90388dab1b543a550518daa1dca827c749209b0004367c6d10d9d412e1eb9049a00a07c2823cff906fd411636a873aa0871cec1c190418daa1dfa81fc7db0de140f63be87a10e7140ee1cd83a106ea326a552c6c10d7e168c2d28aa4a073168c2d28b108f131f2c3c45037802a063281ac6d50e6140ce2c48578a04b1b0435e9024a063406c3a150298d821af4814502f83fe3f8e0008fe303191c063ec8700a05b04cc08e502b80320792814c2170bfd409e11981eca04b0ff42fe5023847606a2810c133001602f280fc5730d821afc2b685690b220f242e2501d88fa198280dc7d90e551ba63ec86e8a0331afc35e84810cc1405e1ea901580021e24809c7cb0d95012e02580a6a0233f4c0d2500f8cfe29ea806c677160d402e00a8188a0131afc35e82970cc5401e7fa8362a00b1d24801c7a10f152dd61078b74a0031b2439a8feb9fd60a0a7ffc40f1ffb0f5c7fdc3831ff33f743c34ff787aa0d9c7fac7851fe71f643b54ff188fa0de27f7c1ff03d93fb623186609fd70a740d44fe9853e069a7f3c18b1fcb00047f1c72b0fb21b0a7f0c3e906cd3f7e13e86629fbb1f6c3bb47478f961d1a7edc4a308d53f667e68fd783523f563a28fd38fb61cd27e8c40f07053f3e36086bb048e18aa7e6c23303e1) (ReplayFast.packedGroup 6 0x15a41aa835103c20f242c985ba8eab0d8c1d8d0f903150b5636086bf0b2607642de426390d2167487187810d761af457986c115da1ac42b1855b06ae0d541a58343045228e413185d905e618c459381e912aa21f41d88449128618fc0a487bf0f92043c37086dd0eaa1bf44fb802d0032005c04f8bf902da0b844de8ab302b20b524fbd0e30f021b0435d8aed0d7a2bcc1a58355045228e42ec895510fa2e1c61d835116aa02445da802103c231740e08a0692ab0d542b683570152005c05246df8dbe1bfa434d0e30f020d541a5822910d1249e01d8b5090d31e0435d86bf15e21af457986c115da28e42ec8ce10b3e16845638051140d1f4e2c5819c8f8b007c05347c18b9e3f3a028c56d0ad20d541a88051214507562c086c10d7e164c0ea85bc8f031b0435e8355069617142c190db21c6087a39fc36321f20622335c6bf0d7a160c33146078e3a1f8438646038db61f122e2c6070aea180a21cc355069608a21d8c5d900c22e1a090c5c50ae6170a043c35d01a602ac15786c10d7e1af435d86b10ac60d5c1a5808713be276c4ee859f0d8a052c481408781a20d74069808701ae02ac15785690ab60d5c1a1816d02d204841418125076211ac01184aa877f2d1c5a183a116a10ec636086bf0d761ac42b485630ab61224254835b16262c542cf835f8d0e0ec43e987c70f0104861ae80d1055e048436086bf0d7a1aec35880b116162c3c586859f0d89048633583430ab60d5c0b486c10d7e1af435d86610506160c0908ce112a6167c4aa40878d821aec2ad835706861114223843913b6221c582808702d90d761ae86bb0d822a9c35f8aa901062a3c2cf84b5088a1af455586b10ad20d5c1a883bf0afa198c1af8a2904c61764179863f0f821f0c36b86d90fbe1f3c34e86870a060aec49388d3018a439a1afc3bf0afa1afc35e86c10106198c2e2835f0b630d541a58c7a877f1aec3608aa70d7e2aa404190f086bb020c1ae858906ed0d7635d8a990ac615b41af86bb0d7a2aac3608aa701062a3c62685d706ba3252041c6bf0d7a15b42b483bf005a020c2d88c39079916c635f86bd0b121982041c6bb0d822a9c2d88a9108821af455585d709fe0efc01686b10ada15a42b18357069627dc1ad873f07961674041886904d218fc3e086d70f1e0fd40318927090e052a041c6bb0d822a9c35e8aab0b622a442eb83bf005a0d7c2b6835706aa029c041808514a62a5c317860f19e127de1df802d0ada15a41e4873f8d761b0455386bd155616c454885d7077e00b41af855b06ae0d541a8834b0686008c013838d02da425c5fc8aa31336035446945b1877e00b436086bf0ada15a42d8873f06d20f3480f857d0b791cfe35d86c1154e1afc55485b113ee168415c83bf005a0d7c35e8aab0d6215b42b4856306ae0d4454c84b109f61a1c3e686d70f322f34434803b11a60434055873188e60d6c203466b8afa29fa2d8c3bf005a0d7c35d86bf0d7a15b42b4856306ae0d541a8834b0e6216c42ce83cd03ce0da41b58a990cd60a6c39f8bdc8b631cc41af856d0ac633842d88a7f21eb0da42034a7f8d7e1af4330473186be15b42b184070d761af45558a7f077e00b435f8aa90d6215a42b1835706a20d2c1ad8369153212c427d87310b3a1a1c3e686d70f3211cc055873f821a234c05890f48e631af435d8aab06d21afc1b586c1154e0efc01685d914520d541a8873103cd0efe1af86bb0d7e2aa43608aa70d7a2aac2b6856906aa0d441df859d0b4227dc39f8b55079a079c2ec85d70b1a28a4548818f06d219aa39fc6bb0d822a9c35f8aa9077e168402889f68e63063c33543bf86be1aec3608aa70d7a2aac2b68563077e175c5488a7f0e7e1cc42034a7f8d761b0455386bd15561764514835f0d7e2aa41aa834b05720ad44fb8a7f18f7063c114473f8d7e1af439f8b51187315f4330473f8d761afc5548a9909621af455586b10d0e1f4c36d873f0d822a9c1df85d715221764514835f0ada158c1aa834b1872101c114836b0302073c335818f13ed0efe1af86bb0d7e2aa43608aa70d622d5467083c3187231ec3e186d90f9e43f41df8a9909621a1a1dfc6bb0d7e2aa41af8b5521fa33841df83c30d822a9c61c8c7b0f861b6439e8c95195e0e6c23690f7095a12e4469805913ee073c00a9103870244061b290ff9fe61dd287ec2b9057627dc02c88d2a1ef0d7c5aa8ce107861aec3608aa7187231ec3e186d90f9e1afc55486b10d0d31ee1af86bb0d822a9c358856d0ac618fc2208c4d880e2a4261cc26704d227dc02b88688e630d7c35d86c1154e1af455583691522175c5aa83c319c10d7e2c18c7b0d761afc55486c10d7a15a42b185fd06be1cc425884b509722a6454788d306d2122406186628e6343dc2ea86bb0d7e2aa43608aa70d7a2aac358856d06ae0d5439889270a060bd4362869d066a0ae415d87df13ee234c36b87c10c7e11142248a8f10d2016405447318e6202ac36090f70baa1aec35f8aa9154e1ac461c86870f9a1f3c3ea86d70db21b743ef87c30e263134469817501fa00b45e6886921f709a4224863e989b1af435d8aab0d62030405f8a9914fe13ec177869c98730aec15a88d3017e29fa398c6bb0ac60d5c1a590f521ee175435d86bf15521b0455386bd15561ac42b4835706a2140c17a869d0d8a1f7c19a82b90576)) (q (ReplayFast.packedGroup 6 0x25e02980d10d761b042b4855b06ae0d0c04b851d0a42146c58289db162605b421284aa8833438c196c21f0bfd03862ad80d106860d5c0b686c10d76038401180210831025e042810f079e1af435d86c1163a0bd428186b109ae1e7c37087dd0d31021602980d10d821aec2ad8357068605a44ed808519a62c62042c05301a21af435d86c1163a0bd428181730d6215b42b4856306ae0d44042809711c60424055813f0e4210e436e87e7065a1a7204bc6bb0d821afc04286bd05362c2c0588a971781021635d86c10686156c02980d106ae05a44ed81111586025c042429b8d761b041a1855b00a603441ab816913b615a406a8b1301cf118c254409786960d0c2e882e2810b1aec36083430ab6014c068835702d2276c0a6835506a20d2c14d809704c60f7c042888700c62d8400b8021212e2cbc0f080e711c5025e1e786c10d760f6404b8b048537014c0a680d1026215a41a884ad16c204cc5c9852705364222293c053029a2d840998b930262422a256c0d10d821aec1aa835106960d0c00b80230042425c20ccbcd11c5025e35d86c10686156c02980d106ae05a44ed8151029a15b41aa83510696025c3ee87df0fc61b8436b86d90f2a1e9420c8017004202a484b81e1110e238c50b8c3b1285106635e86bb0d822c7428181730d7e2c6c358856d06ae0d540528b61173a221c006843d0002154c20c86d3095a12d482040978ada158c04b832d8baa101c2b1855b0b12325427540978d7a1aec360852680a71af435d86c1163a0bd428186b100a61b5c3ef8b27065a014c36b871d0d821aec2b68563080e1a145b480190126025c585836915b11a1634286bb0d820d2c1aa90e30452291c2b6835700c2083c4438be9003202a2342c6bb0d82014c36b87df0d7a149e58e82f50a061ac434e432da1c61b0435d83550696098c3c08229148e21f40348b86856316341bb4289880a21f4131415d856a0a22073c03b142d024e35d86c10ada0d541ab80a9110e1f7c3cc871d0d7a2c7417a850302e61afc58d86b10ac612c434e85d5012626f4239806306b6101c13140938d821aec2b4835706a202ac0588092812f1aec360856d06aa0d5c05488870d7a2c7417a850302e615a41a88143165e02ac01e8093821a238a029c6bd0d761b0458e82f502e61afc58d86b10ada15a41ab83550e1a1f346788a8700a6238c25c82bb01f603e401680b101522c2c443803b007a285c56c80930302063c5238061012e31341e6409784c20d6c1b4826308861d3a049c6b106aa0d4462681e680a71aec3608cf1150e15a41ab835100a60a6408440538f9a1aec35f86c116361ac42b6835706aa039c58984ad0126221c0548fcf01fe014c02a8a1702420ae45c28bdb0d0a04cc0ae40938d761afc3608b1b01ce2c4c25687a50e4a1af458e850302e61ac43af832d05620d7487480e301fe276c293855302c6025c0498b2e8ebf1f3435d86c119e22a1c35f8b1b01ce2c4c2568aab0ebe1af458e82f502e61ac419c86830cee0d7407189db061a09f45614aab8d821aec19a826504c2285c52390e90d761afc3608b1b0d6203fc343859d15553f3e0298055018105763d287250d7a1aec3608b1d0a0605cc35f8b1b0d6215b41ab83550cee0d7407189db0a4e154c0ae8073012602944434cf18d761afc3608b1b0e1a33c44718fcf21d1407658990198cee0d727e7c6bd0d7e0a142b685630cca10e4679c487151e101a678c2b502e612e405780f899a7044c6104caf8d7a1aec3608b1d0a0613ec4a980c51615325635f86bd20391c3e3e8870e8ec31d8419c4c8b8afe16ea63dc5810af131362ce868696a31a1c86b833887131b0435d86bf0ab60d5c1aa83510686009c011802902da07940f089db0b2216045a885bb16260e2406a8b0500ee2e5a61dc26500761aec35f86c116360aec25c81750ada15a4387873d01f6034461c83cb0b3a07340d08bcc98731b0435d855b06ae0d0c1c48023160a2ccc0b6807713b52fe60ba80fd01422f7638787d10df12f3636086bb0ad2156c1a8834309560ab458980d706b92ed62b68563087240642c18b558b1210025a8c6c10d7615b41ab8355072600741c68b05014e2b64443803d00ee2cca5a1c23718c12c9e2ea869c961b05cc089852121560502578c49316252bb615d868301fa1f54563c7ad0e252ace281855294ff03a484449bd85ea050a1dfc9bd077e322c1d48c9081831b0435d80c10b3e29fa060c6c10d76030456c4aab86aa0d4485b49278b42249a554c6c10d7a160c2ff40858ada0d5c1aa808501492a9e2a987ed8e1e1f443d346db8db61bea070c5690ab60d5c1a8834301c2422400b816c8f7f1efc391c7ed0e452a662c28378887310e435e86bf152f0a64332466b8d821af435d89df0bae276a21cc48104c6438c14c866b087221f487049bd877e0eac4de4a29995e334c2488cf290fb1b0435e86bb10fa28a458e4a918d7e1af414c8662951f0a643354a7f8b4a285a060c5a1140102fe35f86bd018202fc3324a538d7a1aec35f8b1f0d822c742b68569079a2b742cf803d16a128e62a98687215a1e9a514c5db1491281e53e860f16110a6e14d858b018e01340ce49f7855a09fa43ec6c10d7621f24dec3a31955250e36086bf02421aec58d88e3142e2b642d2804116a121f62eb85dd148d21a636086bf0ada) (ReplayFast.packedGroup 6 0x239415d80510b3a12e434387cf0fa21f0c224863d0c121be40ba83570ada156c1aa8343005a007400d8019002e027c0b6843504b6277c584807b14f9015680481e080a303841ab85630696052c07086bd0d761afc58f804d06ae15b41aa90e911ca01540438add0152014444489271435015635e86bb0d7e2c7c07090e911ca0aec4ab804d0d620d5c2ad8343005a007400c801702da277c02a8add0b3e02fc5ed8bf717620d6c05880d5029a01645878b171832118c09440558ada15a402a83c6810f1aec35e80e121d22394043835b0d7e2c7c15d804d0d620d5c2b683550b3e02fc5ed803d01e622243e28bf6810f1af435d83570ada15a41aa83cd14a62b7444483bf0046029a02cc6bd0d7615a42b1848908722c3a02ac6bd0d761afc58f805505720aec50d805911c901561dc802d0536038435e86bb0d7e2c7c02686b10ad2156c02a88e50972021c2d08a1b00ae2224134844907121a0c2528b1708822bcc1b48b0f01622f5c1af8bd0888305cc280806301421bfc37d87690f8e1ebc3888553092e03ea1c4c04d089209a435e86bb0d7e2c7c25c81730f9e1f543e887ad0df21c4c05080fd00c602c45798369161d021e35e86bb0d7e2c7c02a88e509720ee4016829b02e6038402686b10ad2156c5ed8cd10d0e02c43e787d5161e1f443d683690f4e1c4c57980fb08821404068848f094e2c5a02ac3b9005a0a6c0b980870d7a1aec35f8b1f009a1ac402a80591112286c13484490b423344655835f0d021f3c33087d106d21be4579806301410d7e35e86bb0ad2156c24884a5162d02fe222859f096a0d7a043c58901c21af435d83570ac60d2c05f838902962924579808700d2255a21ccbdb192211bc66840e18872135c54885730aea038226bc0bf152112b62c590648513140c4de82890d39021e36086bd010e098a1c4c56d0ac6100c20385c915510a6e2c48c9485131f9c0aec7ad0e4104fe2e8857881c315b42b18aa90af2162420340938126254449c81171205024e04989af02262b0205fc3550696162c2c18228813716846764097a0e218fa049c1150222275a042c5950c51014e0d18c5a809b014c00e86bb0d7e1b0458d834b0ac60d5c0268953029602ac05f88e302ea014c01686b109722bb42b4855b06a20d0c00d8019055a12ac80e405380a61aec360804d12a60d2c2b1835702961af435f856d010a33cc33240858d761b0402689530696158c1ab814b017e021435d86c111c615b41aa83570152221c1c48027142e250c01d8c38810b1b0435d834b0ac60d5c0268953029603145858caf0d7e2c6c05f88e3057612e402980ab0d6215b42b48a8f080e0d6c2c4847306ee1e641e586d70b3a1f3434340538d761b041ab8563069601344a984390295013635d86c10ada0d5c1aa835106960d0c02980d1010a02a484b888711c601341318063165e03cc21c8b64810f171443e8b86809b15b40268563080610142c285d50d761afc3608b1b06aa0d0c1a5835100a60344042909711c60aec25c83570152221c35e8b1d05ea140c0b986b10ad2156c64a869d0fbe1b5c3d287cd0d0612a45898495092e2e045a6809b0aa50216026805301a21af435d86c1163a0bd428186bf163615b42b18351068600b40428b0b0126025c47184b90576038409f8263218a101456c85d5010e006c156413f82e61af435d86c1163a140c17a802d010a2c2c049813f02820d541a58069148e0574871822882bb0f943c0413f8e421b743f386bb0d821af458e850305ea1ac434c40e182e6038204bc093009a014c06886bd0d761b0458e82f50a0605cc35f8b1b0d6215b42b4856306ae0d541a8834b0212030c0558a87027e1c7c39086d90dba1d443f3815d0d3a06042ea82290511024e026805301a21b0435d85690ac6156c1ab83510686043c0b489db02262c64274829b11c62ed40844085809a014c06886bb0d82158c2ad835706860214087816913b6044c2768b18810b1aec35f86c1163612c435e8b1d009a014c06882f50a0605cc2b685690ac60d5c1a884ad11c60424055813f0e3e1b643cd847306b6100c21c404d80a6034435e86bb0d822c7417a85030d7e2c6c2b4835706a202140878093005a025c58584ad11c6013408444ad896205cc15d80b101c303f4303813e809b1aec35f86c11636025c58584b10d7a2c740498085021e0bd4281817302621ac4055813f01921c74026804f0dae285c06087cd05721a1a04bc093010a1b0435d80971632139408780530d7a2c7417a850302e61ac42b685690ac6038424480ab087204fc20387210baa1b743f3869c81c3034436086bb0ad2156c1ab83510686005c00e816d094e276c58980d511c6121c08440938d821aec042810f0126038458540938d761afc3608b1b06aa0d0c1a5835100a6034484b88e3057612e42b683570152221c35e8b1d05ea140c0b986b10ad202c4049813f0dae1c7c38687cd0db203f4343879b007a16742398ad906b60f32070c6bb0d820d541a1834b06a2014c068909711c615b41ab80a9110e021404b8b1909ca15a42ad84ad09ae00ec50b8389094e038458980d513b5135e35d86c10ada0d541ab80a9110e014c0688569165e30e403190c704c512b635d86c106aa0d0c1a5835101a2425c471856d06ae02a444385690ab62b644a1803d07122d342538af1168d))) (q (q (ReplayFast.packedGroup 6 0x15a451983c6948b19d433f8ad2946715dc2b98355069640941144055977e008402a49518e422b4c2d089fc836f07f40db828280ab254402a47cf8b2a15dc2b1855b06aa0d0c27582e103fa1f3c12d414998b60a7c5fb4055829201545df4a238706184c3dc87788dfb1b0435d86fc943340f40d447b98f961ee2045c4d515e9015649385630ab62864233846b144628cc3e782e109da15cc2bb86c10b361afc2b4835506a2005c04583df218e01540904a33943211ac2bb81f91446166c1a88343003e005c156827f21b20a6c80f4a2b98422f9c8168b8e944715dc36086bb0ac6156c126862f03fa10ac17084ec9437175c1314a198ab615a44eb49ff8b4a2c024fdc67313fd059636086bf02c927d60d486cf80021b3c39c495792ae27ec65a495793ea255a50bc60d1601217636086bb10ba299a50aca93142319d457c4a0d8d821afc58886751539282e3a58a12940f27d44fdcca7092a2fba4fac49109322fd2390c6c10e4127ce32a8cd093df124c49c49e98caa315a4f3c0c10cc609f433d88e482930524643495799b6124c5ff472194221d2c568414992ae0522060c6bf0d76013406087210b462b6a0a4c9510291255636086bf12a9277e2d085a314b9059653b89e90b4a296a0a4c34306a20524156801f177d05261aa8343029209540b249db89ca11aa0b2c5690ab62efc0b28d030d3a275e00f84aa937b1afc35d804d162a168450a49af8caa335a4abc021177d255653989e70b4229c24a9c499127125460118bbe9287122c49c473b83521ce439d87a10eb61df43de83830cf2185249cc383120700043bb87db0d8d05260a48577177e10ac1f1890309ca249a472c6c10d7e23945528a8b0b422a32493cd03121b195466f49038b2e0d441a5834305c61f12472c6c10d7e27cc4fa859f13dd238e2ca858f111315b42b48019079521f62cb858f0f870d541a8902a8293052464347b7953a1e9e4f885a1153d05260a48ccc8f2b282c506859f13f51c8635f86bb018228620b2ccff046631a20a4c14902ca2efc39085930b321e5443e87c3036e0a0c16781f10e8a1f6c3db8cff19da43943d386130c6e33da3e1c7950b32164c3e18ced21ca221a34ec6bf0d761a72443c6c10d7e29ac534859f14ad21f62cc801f10e3156c2b484ab0d821aec67f8d0319724394601849910bb2bf43068af68e4305240b28bbf06aa0d0c12a87208d3b1a7442e86750ce6293a42ec6bb0d7e1a741ae867714e9215e16790588fdb1e1c30a87df8fb61eda390c6bf0d7615b42ad8cff18d2340c11987210b2210b465c90e514d629bc33a86730f3f410c0d447218046166a0b2c16519991bfe2cf8a1282cb1e7c11581650dfd1b2666d829b193505962cb858f06aa0d441a5834319da31a43648165059e1c840f846c98b2e31a42c78ced0aee15cc1aa835106960d0c26787cf059e07c436481c3201242623e7c35106861f16141801f05591e7e66686c10d7618bc20485950b1e1e7a3e1c56d0ad2005c1e547a78aee15cc36086bd0bfa17fc1f281ff200905961a88343050604bc0b282ac8f3f15dc2b986c10d7a10641e983e50bfa1d3a20cccb919da1e1c3ed877706fe10641d08c9e8e431d143ed8735034a070c87190988293052464344199a0632e41c184910e4105261aa834b0ae615dc36086bd08320d2c1a182e306aa08940a48b8f041a33da0a4c56d0ac610140a487a7145505262b68563080a0d2c1ab81490ab613b43cf87a78e9e33323cfca3321de24323cdc60b10ba01dc4c247999446182c50f47958ada156c2cb859908591e062b6855b0dfe10ca3afc637009a19b4522475187420d8a3a7cb8f07de33da392d06703dd183e308860f00991c8614d8cde8e3f215c43b807b10651c765c78c21197233dc20883ef15be24fc08989b68e27098c36086bd15c2182c51885d915c51bfe2bb856d0ab61b742ca842e8dfb295c567860d15951bee4d888708de70534370c0810002404c37946dd8d821aec1aa83430c5e18a42cb82528db305cc05882b701f91b5e13a80a48d5f14cc357469d94a2403c539468586121a82303c44b217d171622985070ae1149e35c863c829705ec0a5410d81e20064163810c8a3712f429b844d0ae1135e2e38632892f0d242b283570d41050e0bb80630a02050a247c17305e201840a1444582e61ad45594441800240e408c4439857612e42a987ed01f10e2686e81a686bf09140fe415b8d821afc2c883b7191504f610f84030b8903862c39028817f163c2de40878f5a1bf2025c3570ada0d54025405984d2112404e40518d7a1aec35f8b1f01c243a447282bb00a2167435884b90d0e1f3c3e886f902ea01341ab85690ac60d441a5814b12ae255444482690892016404380730046008404e809f00c2018c01e803b14922bcc56e8a1b21b2431c3324087809a1aec35e8955111209a435886bf163e038487488e5057601442ce84b90d0e1f3c3e887c3089218f4304856d0ab60d541a18087017e009c012843504b6281a05fc0bf01222e4c0798b96817f2d940798b68810f1aec35e8955111201640268449069603842b183570296255c35f8b1f21d2239415d80510b3a1ac425c86870faa1eb438987cf0fa21e9c0ba855b06862ccc5978b3701f604f4068855302da056c4ef4059809a09a435886bd0d761afc58f80e121d2) (ReplayFast.packedGroup 6 0x1af42b481b10956238c7ef80c100aa01cc35f83570ada0d5447281a30cea25a403a88490032029a0d8c6bf06a20d0c37f89bd11c60ab43db81a30cea284a029c05500e60d541a180530b2a166412d81b1091606dc43e838f0d3a340a1c7c38f00a616642c8835106861f0c156438f80aa014c2cc8595036e21f4039834306aa096c2c8838f065a33a2337c6c10d7e279453585a114d10e3e3e7838f00aa014c2cc8595036e21f40d8807306860d5412d86bf0d7625544ef866f14f5277e36086bf0ce6182c53b49558d7e1aec537867314d525460268a7b0b4227b23e7c05500a616642ca81b710fa01cc1a1835504b616441c38720871f015402985990b2a06dc43e807306860d5412d859119ca0cb61c780c2836f015403980530b320d0c1aa859504b616442bb857303f243cc029838f0aee015403980530b320d0c1aa859504b607f40d8848b0b2215cc35f86bd036e31a411d80c319d23f7c34e41b180a616641aa859106a2074c02a80530b3216540d8887d00e60d0c1aa825b0b220cb43a5c38b0e43030c676432d80aa01cc2cc834306aa165412d859112aa33b20d8c0530b320d542c883510362074e00e81e4836306c4204857700aa01cc029859906860d542ca825b0b22074c1c581b70c1e104c0618cbf07c6014c2cc87ce83a706c402a807300a616641a183550b2a096c36086bb036e183c538860b14e906de029859519fd06c62bb805500e6014c2cc834306aa165412d81f90b2215cc879805500e6014c2cc834306aa165412d85910ad2156c0d881b7071612a40e98ced0dfa1b0435f89fb0181074e2cc85950b22318467287210f2906de36086bf14122bdc57c885d0b4233920d8c591070e0e4437f8cec80a7015403985690ab60d541a180530b26165c25281b704b2282c4ef895112ae1d2c11b81d3082a32d434e81b11112030a0e9c05500a6165c505874b036e254411b859313be0d541a1807304b2156c2b684350aee15cc36086bf0d7a15a41a58a6914d6221c31b85a1079628a44f281d30659282e02a80530b2e156c0398569094a0d541a181b704b206cc2ad856d00aa01cc2cb8435142a164c50585690dfe28ce00d83ca942b165c2c986c10d7e1aec57b8afd15f2217467d8ce50cea168454981b1141127ee3ca89fb110d282e655841519c9015e02a807300ae417c4f18a07937e01d443f409b8d821afc57b8af901362822500ca1515f91d2e3a58cfa93c701e403d8836836f014c2bb81b70ad2156c02984a50ada01540398597086a15dc2b986c10d7a158c17084eb20f6059450081f30bfe26bc4f18cf6940315a42ad84a5135e27fe42e8cfe81871afc06149fb8c1a27fa3cac6c10d7e1e524a8c95119051ede36086bf0f6d26be65c89af1a05278e36086bd15ee2bec2ec8a3a93bf32ac674849119a11cd6628841518c11c860e4801916b1015e03986c10d7e1aec1ab856d06aa299c5388a7514e62604305807719ca216c4aa859f014e015c52c41658e42282c659405380a6340a061c16513be27ac2cf89e280a715a42ad84a500aa01cc2b983550686030c129805310fa1a7414e89fb0e96280481187350fb61d148048a06944f1b0435e8a690bb229b24fdc6bf0d7629d43368a7290fb21f4118823b18fd21f65a18c4880a7030c02a80730ad2156c25285770ae6163c36e840913f6238c029829d0f8621f44a88a01046206a439a87db0e8a281c0cd805504623fba503c9510aee15cc36086bd0f4e17fc51481ed041230d42488c2e940331442488c5692a331d42488c6e90fb1bfc02a8cab18b6281c3cf46ff8d7e1bfc4a8405391c6163c1aa834300aa01cc129869d10fa281c4728a0100a5281e63c823118b527ee06185690ab612941a88343055a0a0c5038573059e40241aa834300aa01cc129869d0aee1b74204858f0ae61b0435f86bd06a2078c3d385ff13f6289c54e8aa1153e27c42ec85a119c127ee02a826713f628361c189fd9fba1d124fdc9fb1892309462e820903dd27ee118829f17d91e9e1aa834b043d030e2b9900901851c862098415194510ee14f865517e9099e628829f17dd052643280751329030e2ad805500e615dc2b986bf0d7a158c1aa8343029208ac12d862504ce07ec17084eb20f63f7c1ab805500e643542ad835506a2163c0f18569094a15cc21d80f111c609fc874801901860ddc1df87210caa27ea390c6bf0d762a245228ad68877281c02a843b18b62fdc65f829f195610443cf443b8d7e26f450687210f4d099e1aa835100aa01cc1a1814904b6163c31286090ad2156c25281f305060ab4471905f04ce10ec4d78cb888770d541a881e30dfe33b2133c35506a2078c35f826713f612446288cab087630ba4fdc35506a2078c35f8cd118ae30d421dc0c1038627ea133c6c10d7e1af435d8ac915ae2b4456a8ad313fa2ab4439843b0b420ae4133830f05d605dc83949af8922337a390cc69053e300a0a4c57703fa052413e87208e9732cc2488cd68e431af42b986bf0cc51bfe35f87210e961bfa0a4c55b0ad2129402a869d029208ec63441498aee07e40a4858f135d282e2088cc4829315a42ad84a50d3a015403986c10d7615b42cd862f085e291c1aa835103c628cc0a488e513e5052602983bf00320524500c6bf018219d433f8a0a80a71afc35d8a450182014c5004a478ada)) (q (ReplayFast.packedGroup 6 0x1aec36085cf0c5210243158357049a43540d88d03045605242b4855b094a020c4f4829d045606a439c87a10efa26bc02a40838ada15a41aa8351003207941e589f3010603020a4c1491a0506c65d68655177505264ab835106860ab42b4855b094e06c40a489e88363303c5f78267029a26520a4c43b0f3d038687181e280ab0e0c32a8ca680a715b42b4836b078d012e02581b300960d541a880530b22074a029c1b1070e01540d880e10ab615b4039843500a615dc31280550362038443e855b0ada01cc21a86bd06860d5412d85770ae61b040a485ff143e289c67b4149869603841a182e30502012c0c787a681c306c42ad856d00aa01cc21a834306aa096c2bb8357069607f417090d501c205240b283df20be429c15a81b70d92105465a41b780aa01cc0d883550aee156c2b68435029205941ef804b06a2078c0db8056856b1afc02a807306860d5412d82b5009615dc2ad856d086a05941f180530ae61af435d859b0b3a16b4196807710c219cc7f6885a865b1afc15a86c10d7a1aec3588829131626144c4897d11d6112413485290f3612d4222863d0c061ea215ac98700ee217a0a4cd0301c2015403981b106860d5412d832c81c30d5c02a80730aee06c41a1835504b607f417090d50ab615b421a804b0ae61b0435f86bd0d760d441a5814902ca1cd403c807b0c1e0f7c11c822f165232cc82f90a7081620fc40a883b108220f417a82b50d92038215ac6750b3620b42ce827d20e60ad4415414980aa06c40a48c65047633ea0a4c35700aa01cc2bb81b106860d5412d81fd05c243542ad856d086a1afc35d835120be0524156835d0b4619cc0778a068b47271c03a888286bb271403a88808293015403981b106860d5412d857703f2156c2b6843503fa0b8482f835721aa012c2b4835104fe43640a480190955052606186bf0d7605245088afc8363012c2b9835506a2163c2cb80e1a012078a061c6bf0d76030c806835c818719cc33f8a948097030c070835500960d0c02a80730b2e09642c987210186165c2c9804b00aa06c463c823719c906c606180e10b32156c2b6805500e6165c21a82a10c1e33fa061c0c30362164467641b18096014c02a80730aee15b42ad81b1086a168c312c38f00aa01cc1aa834304a621f40b28d03065b156c2b6805500e610d433b832c8b47015402581b110fa156c2b68073086a0d541a1825306960b8c141829d070e0cb4681438780aa32e420a8cfe865b255463481b98f3e32e20d8c0c30b1e33b2061c59d06aa0d0c025805500e6094c2bb80c30dba21f4196859a81870d541a1804b00aa01cc1298781036216541c3887d018506c6029859d06aa0d0c025805500e6094c2b4855b0372276c0d884aa837316741aa834300960154039825306a20d2c1718283055a06c644480c3190e08c4634404b8096164c676804b01c206e41ab805500e615dc029804b0b32156c2b68597086a0a840b2838f21aa1b04061905f00f201ec41d88310b462092070c5990b2615b42b48a328097340c02a807306860d54025825b0b1e33b402a807306860d54025825b0b2a163c1a880e105c20a0c1568889036203bc37f41b18cf20302070c05500e60d0c1aa804b04b6165431280e103621a0439580ef05051cae02a807306860d54025825b0c4a03842b986bf0d7a279a340c05500e60d0c1aa804b04b61894070866f818219e437f42a18d821e5415085a50b422b2a150c6c10d7e2c042d18acc836303042b4855b06a20d0c25582ad0107020c37f40e180a616542c785770ada15a42b1855b078e238c255846b08ce13b41b483de8097014c02a80730aee1b0435f86bb06ae012c07085950b2231946748cfb0476030c1c3866f082633241c7905f21aa1e6c4a840e1809631942bb80550362012c0fe80730d821afc35d86b106ae15b42ad82e121aa038421a859b0b3a04843648cb5183a0e6c20a8a6f14d627944bf8a1906260ae40a682a10ea61da43eb8680836f0a6c02940e18d821aec2b4855b0b1e18bc67481b701c106c60258c650096015411d81b10d93163c67d41b18aee07f42b986bf0d7a3f7c0d8469d8392069a0d8c04b0b3609fc142857703f207fc36086bb0ad2156c3178ce9196a1024070848b09560e0c444877511ca1f640d1872b21c6061c62040e1996a1024029805508b601cc2b9855b08d6119c303846d20760dfc3ba87d90ed61b2424090e306ca2f8c0088c408097012c070869d06a20d0c0d8469d8b221d2c34e438f89ca0f8a070c577009607f42b986bf0d7a0e3c2c78fdf0ab615b402a8073086a014c2bb85730d7e1af434e87b701c205923dbca4d0cef1afc35d8a6f0cea29aa1c7c04b06a20d0c2cd838f055a238c390438f8ad2156c34e8ced036f12ac47180c2809731a402a804b0b1e08ec67f40e19fda0f8a02bc56d0ac60384203404b98d2012c1a8834300ae06c601382ac80af15dc1ab805500e607f417090d50b2a08ec67283950d7e06dc02b905f036219cc80c41b78b2a014c1c584a311ca0a7c5fd405786ae0154039857703fa0b8486a8056809731a40258cec814f00541b3404b86ae0154039857703fa0b8486a85730d7e1af40538fdf00960304041c67f11c9012e02a80730d7e012c0d886730cee020a0d8c1b10346266403a8866836325a403a8848814f156c2cd85730d7e) (ReplayFast.packedGroup 6 0x37438380e08e971e341e9473d800a181a39ac4cb01990c2628b830902951cae16781ee8e531f34390c4710d311c76192816c8e3700148264717812201ba384c1cb0e07001c0c446ff8d9600043a3901b0deb07bc0c686dd859e1b72377c09100061b2c33b806e8ddb03fc06446eb8f261fd2373c5c31fba0e02372c3ef07a51b7614282808c9f10441c144398c06193a144c175087105ce0b982888d8b1ad436246d989f22c3236bd0c921791b4e02590b08d9b12cc36c46878d6e1a1a0a0c17302811a9635986a48d4f1acc35346838d6e1a0a34bc6b50d2d02860bb80a0813b05dc04e463f8d7218fa07ec17501f903e60ba80f881f705d407d46998d6a1a6234ac6b50d291a6e35a869a8c771ae431d46c98f5a1e0a363c7ad0e51181e3ad86068d871d6c38446b18eb61bba357c7a10dd91ab63d086e68d571f1c3c846a98f8e1d32350c7e10f1d1a463dd871a8d0b1eec38146818f961eca33bc7cb0dd519be3ed87b08ca31f6c37245538f5e154a327c7a90aa519363d285528c7b1e8c2a943398eca0ce2312c7630671000636180008c0f1b4c00045c38d8e00020b8c6c100961aec314415f82e2057a0b0c17102c1027e0bb809e82c705c40b145b18a62181a2d1c6bb0d5d111635e8684887705fc36b405982ee016221bc6b921f50b1616290d88863114c86243578c1e4182054c17f015102960bf80a4828b05ec0a2416d82f205b20b4c17902d10c16360865085ab1b0432742a18d821932083c17d020d04260be810884cf1afc348416b82f205aa12ec6bb0d59095e35d86aa848b1aec35441d58d7a1a820b2c305214d05262cb87c0828f1f4439e40eb8672154c857876681870ce43b48766811710dc2ac84308107095c19f825c80ab075402586c10d7e16f416a886880a7014c02a81d50116012c36086bf010615d42de82d5053621a202accb900aa1744041405580961afc02986c1010615d42de85cb00aa158c2ad83550686030c12d80eb09da0b8414085b103ed03ae041808b00961afc02986c10aea16f40de85bb073611ac24580eb053a0e2463440eb8106030c2ad834306ae015404580eb02d615a423584ab08d20d5402586bf00a61b042ba85bd0b76172c2b6842d0ac60d441a5827f003207848638295028e2efc38e8ccc8187158c2ad83510686030c27682e10f89030e04585690ab6275c235409b9fba1cb2045ccb90186020c2e8809b0115030e010808b8ab6158c04185d109ce0154075808a8137156c2b68055086a15a425283570ac60d0c2738cff02ca340c04580c305c20aac0b6812e8107014c02582b480a732e404d85d101060154025856d0ad2156c6818cff19da31a42bc8021086a2efc1ef841500a6052406186c10d7e0a8421d81ab10ba221c3398a16811715b42ad842d199a4394045409b810631a42b680550ab610b42b48d03199a0914872826705060aac2558c0310e2126404d8a66848b340c222808318d215b402a855b085a15a4252824502ca26bc4ff80c3013706ac04d408b8ab6158c2748569094a333466f89af01163082122c5690ab612942b68055085a091466689af21ca27fa222c05519fd030e06186bf0d76280221dc6bf0d760134583859f159d05960b2840f17510db687f838084cf15a42b1855b05c213b42358149804a12aa070c6cd000103062fc8228810703840d085690ab6340c6768149010612ac13380c10cf603bc47242678ada15a41e3836d04cd020e0d080e1124e340c0a48ced08ce020c337414986a20d0c0a487c313ed099e2b68569078e014c1334419a2020dfa1c3c01506c90d7687f836281c315b402a855b065a174421685cb1972249c1ae81a10d821afc35e80eb199a33fc6818ced19ee43940708637160219cc7f68af681c3013435f86bb06aa0d4431b8cc1081e2c1c2d080e1141d0d76493805500961b042b685690ac6156c2bc85cb0ba210b4276846b09560d7414180ed1842333467f8ced19ee439431b8ab715fe045c4e1435d809615e42e8856d00aa156c21685cb0d821af40fa8ccd19fe33b467b90e50c6e106451e8b030bba0f4a075c35106860b84141812f01d60ab2196c04b0af1015602587c118d2012c2e782b50ada1aec02586c10b9e18a42ad862b049a10bc02a82e103f608ac20481ff009615e41418281053a0a140ca832d195630bc0e181a920aa061a196c283053a1e7c24589db135d0ad62be857883731e8437a40558096173c2bc857d00a906c602586c10d7e15b42b4835506a207841e485c280ab012c3e08c690096173c2bc80550cbe32e402586bb0d82173c315822b04fe0a740d487390f421df431481b1037210241bf8019077d06e602581b78b9e40ca02ac04b0d761b042e7862b049a15b4314855b085e01542bc81b1036e0f84267840908ce122c0dc8cb904561e7c1c1829d0eee0a0c3ed871705320b3c51541b980961aec36085cf0c5618a4115840904fe0a740dc42678ada15a400c83cb06e506de2ad860708d611a432f80ef04fd06c602585cf0ab601542bc87c10ad20d441a184ab055a119c32f827e832712641c1414986aa0d440c981e2810715b42b4836d078d015635d804b0d82173c314862b049a0d5c86a822b08121f041aa83510362052402a8083003231ec0f0408380961b0435f856d0ad2170c2de857f00320f2202ac04b0f82)))) (q (q (q (ReplayFast.packedGroup 6 0x13402882f3144a18dc1df83570d7e1af415c836b15c62bbc1c28ae70ce615f4674436b80ae04f42b6856306d6100215cc04d00a233fc179860d06ae1afc35e82b913fe29e215cc04d00ae04f435e856d0ac60ae45aa8ac4857333fc51282f30c6e0134028860d0c720efc1ab837b00ae12d41d686c90faa162402b813d0d7a15b42b18401140a0ae434343ad827a1af42b685630ab60eb41d7835b08022b8c5328a050866022401f887a85e715b402b86bd0d820134512813d0ac616242008a1715d501365128cff0afa013431b8cec809b01342be856d00ae158c09e8589080228942c586c10d7e33b464f8a17188a00545748a0305e616941b143bf8b1233fc02b813d0d821af42b685630802152c13183bf0c162baa2a5c36f0963279c51243bf99fe28942b680570ac604f420083bf0c1e0d5c36089ff14c5109600a836285e70ae43b786810bc219b417981831506197c57284fb09621a642a58682877f182c50d436f80ae33321abc057199a43942c5834b06aa04f4029822100ae15b42ad842d144a33fc2b1836f13160d5c2ee8b550e250dbe2c5834b06aa04f4029822100ae15b42ad842d144a1b0435e8631190e28fc51e85d70f4506c602685d700a1015e02b8926832b429406f4057827a33dc0d8805682e307041c4405780ae05c43698195084a2efc601814d184106561df855b0ada05c43048a330869015e02b81b11841015e02b86d3027a1aec2ad835506960d0c087816905c6065402680510bb21bf44bb41958686015c1a5810f05c61b4c2ad8169077e05c4204813d0d820d541b7866b1352321c1408cb918061cfc0f58975032a088239fca230932340a335c60d0c6e321c676857f0b02327c3188c4503da0054827436f8686015c08786d30ab605a41df860902e21b041aa8425190e09645df823706de261202bc3bf02e21b4c36086bf0ab60d0c029842502da2efc0d88c031a0630840a6805706de19b44ec436f827a33dc31b81658afa33b202bc05302e210945df86d3180606c4610814d027a33dc2ad834302da1aec02680510cd61764131897707b2059402b8092836315d40d8836e8dfb08840ca8280877f05c42ba81b106de1b4c2b4855b06960d0c1df82e319fe108c14084ab14750efe2ba8053140233fa1b7c4e507c106c62b68563027a05c41ec846906de101a02bc13d06aa0d2c1a1805705c505c62ba813d06aa0d2c1a1838f03620b8c1ef817100af08a42ba858d00ad05c6029857502e227fc0fc41b18b1215d40d88c8707be015c50541b18da60d0c1a88283036206d601482ac836315d40f4817119fe0d541a18a410e7e06c41df86fd036a09520d8c6c10d7e16040d881af02411cfe520857502e233fc0f4813d06aa0d2c1a1801704b21bf44d782210e7e1e624d7c581135d29062ba817119fe07a409e856d0ad20d541a58343078e0f242c08017044209643188798941715d409e8355069608a40fd46d38b1215d4369813d0ada158c20383de8da715d4360856d004e28cc012805314161b4a51dc65f08cd28ce02985690ab60d441a583430042007c15684ab08d613948764a2b882228a682383d2944f18bc67f474f827a1d3a512c13d19ed287e33686a48c6304f431847218e421932318c631143e30a41068b6e943f08245ba4a198cda340a50bcccd13cf0fa464f473f988a081c5c7432d8386069214dc0150e7d04f609e86551a0504f61968cdf0536279c2e5813c942b0a74509c28504fd28462e385788f471e8c1e94a0f8b9615e23f9c7f30c75282e02586c10d760d541a1825504a610ac3144a09829a0202503c1bd2015280602586c10d76108c31449ff86aa0d0c011802904b527ee0e181a693e708ec0d249e98b9627924f3c04b13cb160c2bc413da1c604f24cbc4710c992436681829b1219233e46780d5132d277e17081fc93af1b3c0d347998d821aec3cc49c3800641324dec27d033d1fce30187f2935f32e464f83a119d904f636086bd0ada158c1aa834b02791e664c587991449262e30786c10d7628f43068a408dfb1b0435d86fd0c1e296c3058a5e865b160c2e4832c9313161c2bc49878b8e18a24bec5c907bd25a63f3869a92af0b0c1334145828a432c18080cc92ab14142764951898612ec1cc48e592060dfa471c39b0b7d2226140827f059e0a747ec47c78f8e1de2443c69908e242ea441c3e906ce22061ea887d88da133c2344871a09e07ba434c13300e2219e33b86ca90c30a54140485f8916217623684669093160441fc58f0af111962368464907b0384348811a90770bfc1358358905b2e045bf83589057305460983588fc3413c0f647db88aa194a3ecd0ad0d0d1d763ae86a680df083403747a38f461e322edc3d30bb6184a3e8c36708da11a23e7c0090d951f2e7f281888f8f1d1c0f747c587360e023e1c46d0f831dac1b347bb8b123fc23dbc4cf091611aa3d9c0111c751ec678d82311bf91ebe23e84668f5b1dac1b147a9800a03823d3c567095106e60dc87488d631ac43b947a5853e06a23d1c6d503d91c0e0e087028f4308dc0f6479b800e4132363c6c706711e5626783d68f2308c40d4478f9fae07b23c1d03103d91e0610486fe8efb15fc2bc47779fea0f4a3b5cff300011da6167878a8ecf002c8264765846207b23b1c3a907011d6e2088ffb07a51d4e07980050e9b) (ReplayFast.packedGroup 6 0x3f4541c1330141282e0bc86b90d6e274453589d28e6305e43ec81110692159439886b503aa2752398c7d902f20444538817f107200bc3038773007a26d405782e902de05ec06183390f3a05740a183570e6227241b0894f86d23272398c56f0aca13f4398494d8076099450580fc8fb315941a4817b0fb207544a747d982f205ec47d830d14e20bac541894d057612e435a817b02fe208c0bc88fb0aba05bc2b78353068233d412b80930a5a1f642ce8653129609a431b875c8fb305ec35a817f104605bc3ec894b04d22d423ecc17902f623ec296856f06a60b5430486a70fb21fc2541ca710ad60d3c5418266950f196c4a34a8399ea05ec0bf882302f22a0c4a585d70bb20d5c48883c316ba00f401d893d0b72241a1e1c56f0aca2a1c1e18406950f05fc1a4835302fa016c0ee8228950705ec0bf882302fa29ac2d9890714fb016c01d8b5c94f715741a0825694f305fc0bc882f04d226a249ac17902f626ac089893480a305e40bd8050912705e40bd817d1126044c4504a7780b204cc07c4a75929a04444e94a738222140c4ea4a7182f205ec0be88ab02222262535c56f06a616d4329405180a226b2533c77f06fd02de00980b706cd0b6e16d828094cb081c0c44a638b9e18b252fc2370c252976006801507e9296e28590ca94b317441ef40a984ea02a2242c483090a0d2a52bc3fd07c1294e2e7824d03f9112e1f0844b07c5294628384048c2f185c22783048e7f002439f4a4d8826416a430c2e110c1292623680ce948f0b843404a45849208fc1504a418cc20b2433447d385020af414146bf8636067c35f87d28b4b112c1d6846b0b4a11a251fc5cd07c528f625a853107c128ee14b87d2939f165c123862c939b05fc0bc835306820234010825491bf05e40be8a9d139a034c46f48e182f205f455189cf01a62382252c0f1004e129251bc655171528d632a8bb8946712442498bfc944f15bc2b2877d0af215ec2034a2596960ea46674a17803a15ac0bf856f02fa0f1c50b805a943741540c44a19981a0e8c59c4a17869e0d4c15c4a0b8e1e1d82502c2f50d31280e2b5855d0b3212aa500c075173527fe7f9901b06ca02d40c549e782fe05f40de803b00b62cb21d7c0b1015e0eba4f0c29d0991276603a8b5e935f0eac1d08b448113114404443438a0a14bc1a1498b85b60a824c2c12712fb142c0a54227906e034c405422384460d1c11349778af620fa4bac4111271065e0ce81970b0e08924b9c2690892149a341c2bb097203ec5ee809e8a830aec341421d8a8205b20b3c9730506059c18f816b094208724b9c32501da05ac10ec53508d5086e10e821b054125b62e6842b07bd25762988434926f14240ea408984de02240524927842e101a486c53304ad242e2e88323063607f246dc32104ad09c6314863304e2194a364c52f0d91221e1f5836290f708ac0fc484f8b9e07e241dc3eb0eee0d9a40ec5d10d0207e418e826d0541145628a814a8f3314440a541db83b606723afc4bb09551d3e286834a8e7f0e8c1b147138a6214dc23546fd8b260ad217cc1fd05f207e2378c23d04ee07e2369c5cf0b2e18ca364c4bd06dd1b0e20983d68d830fec1da834a8d7f0afc13946bd83fa09cc0fc40ed864a03b429d816c8d77104c1eb86f101011a062e881fa84e709cc17c82a08cd7301c0998bc48c7304cc59a463182f205ec17081268c1f05ec0be908a8c0b05ec0be80c88bbb05fc0bc817d11b6202c03b88a88b8b15dc2b986050bfe115418245bd81be0e0c361877e8b4b12ec2b8c537069515b618f8535024a05a22b4c4bf04cd039e25d80e68ac7163c15a454f8a8e15342a7830f110d156e281854b88e21a6a28dc5d103fa07e417c8275045112d61fe897c89630c1c2fd81d4880310040318069109d1006485806510390c0e18181d4877f163c320862c875b141c28684688097012c41d436f809617121acc04b0a350d5602590b28697012c2b842a180960d620adc305054209c409ec21503f101561f2840907bd014e02b89d480a3044c49b404da0360622025c051009a04f402586c10d7e0d541a58cf700a633b468190e30af217342e88cff0c6208843af4053921a056c0298c8719720134360804b0d7e16ec1cd85bd037a0dbc02a872d18d23f747e983ad08120dfa0adc04d0d82012c35f85bb073616f40de86bd21c6056c3308663188a327c2368285076300541d7c3b106c90eb636086bb034a08cc1158a2686df327c026804b0d821afc2b685690b7a16ec0de83c903ba3114318900a80a30dbc02841b186321a9a028d0e30362289409e86c10d7e15b42b1835506961014114805086df1d3c66641b1943206c21b5c8f901a6225a1abc94113760444558435191d225cc08a896c8687118c274426380ee01d43d141b18ada158c09e8a25080a06c413142f387360dfa0b2c95d13e2035445a41498e06001c7f24057957e04444a7404d809a0dba028c05115d101360268589096101360b2813d06960d542c5822900ae15b42b18405009a1b0435f83510686167467b9099171e0bcc1078149146a28dc0f189e085e715d436086bb00960134315822b0c52102409e8cf7190e2e3c10687a2809b15f4026835506a2162c15cc1e70036078a028c6bf0d7a2bbc2ec8a36809b2894179804d19fe18dc1b783e90afa1624648404d99fe)) (q (ReplayFast.packedGroup 6 0x97c15d875c81f3015c0bf817902de05ec1a4856f0aca0d4c44980f911de20bc1448143126a0aec0a78545089210f44d489a105aa06c430e81d50c12024c4bd8051062e097c17a875c829f05e407c8057112605ec4778143126a12e414484f902de053c049851f07871e4c3ea81cf8cda15020a7c55d0682097414480571126050c49a84b902f205ec07c88ef09f205bc0e787930faa0aec2b78353029e194c2ce8686829f05e407c83c31342182414480571126050c49a84b902f623bc27c816f039e154c38a86df0c7a41a43c987c9057605fc417856b069e15bc1a989a914f2053c2938a8d044216844ce802d12be079c1e683cb0b1a0dec2ca841b00f225ec31085788787182414480571126050c49a84b902f205ec07c88ef09f205bc0e785530e2a1b7c3c987c9057605fc417856b069e15bc1a981b10c3e188c4d48a79029e149c54685a1133a257c110802d03ce41f41e642218e2a1b7c54541cf80ae050c49a817902f603e41a4856506a614744d081b11352053c375861f0c4e188c0ea8cf519d601442ec81fd0b420d442bc895f032208820a7c59d01f205e402b8893028624d425c82bb02f623bc27c849700a20bd40a741b18ade0d4c30c82d482870a240bc80f900ae05ec0d881cf02860bbe28f8730851305e40bd86b30e61073e0bc80f902f6015c449856b069e12cc25784b7134626944ce8a7b01260a24133815314f205e44d481b102fe20bc2ae83490ade0d4c1a0859d0b72257c01d82b701421be404381470f9207340e7852703420604304860d0c1625ec4d08255070a10b41148680851305e40bf882f02f623bc2b7856500c643d44cf41538ade0d4c0a941b182f205fc417856f06a6112422389a9133a054e2d986528287015c0bc817b01f223bc27c817f105e224c0b7856f06a61e4c32685530fce41d43d586df0e2a050c4d4865314d616cc4af899d04ca0adc546414380ae05e40bd80f911de13e40bf882f112609a40bc817f105e05ec4778a05135a195c32c89a3131a0acc1768a8d028503e61a4856503aa03e40bf817b00ae044c40d8153126611240bc8a7b01261acc290889302de014427b8cf519fa17642eb8637121224ac67581b1126a0aec25c8a38836305fc0bd881b07862d7401e803b125216e448240f982fe05ec02b81131036054c499844902f229ec04986b301f21484449816f0692159430486a70fea075402884f70f2612e449a87ef08e21fd40b7817b09ee1a643c982ef0966247c32d892c82a705e40bd8a7b012603e40bf80570226206c29088930ade0d4c0be82d50ca618242ce86a70fe242b40a9893514d6055e2d98a7d1209054e15d84b90d0d03e60bd81791525015e0bc817b0a52269c07c8abb00ae0c6418a80930c36295202bc17b0a5224c40bc89a70ade0d4c07c8abb05aa125c02b82f50a0618240be88d50a9a2af425c82bb165605fc436816f02a6024c29686a70fea1fdc3c980c3087a097c55a861d14a9054e2b7835305aa05fc4368179134e05bc30d861914aa2ad412f852b087a03aa0a8c52d0361053e394868681f305f429488d50a9a2af4595817b126205fc4368179134e05bc1a48565029e075402b405982a2112413480eb067204dc09d8087158e01640a680f882a309a40a8414f84d212e415d82f5029e05460ab815502a20ce40438ac714ed053e17a8503089209a425c82bb01d6154c0a9814f0dbe016409982888a9b2cac294817d11aa05ec0bf886d02f2269c548854d056e0acc4fc8a8114d629ec55d8093089214b40be88d502f624c40bc89a702de196c32c8ab900ae13f425987208a9b14a454a8a910a9a05f446a817b126205fc4368179134e05bc19c90bb158e11c454789f900761b343ec8ab8951f14a454a8a910a9a05fc4368a6b151e112455d4a9582f2269c0bd8a9386321cc2548c17b0a5224c40bc89a705da0bd4540865900ad2a3e0be88d502f624c40bc89a702de0ce485d8ac708e21f6455c84fd096602c4075815101f1274e5638087096e2a323ecc65700ae140c34c454d82fe21b4132826913f229ac55d452982fe05e40b78a710fb2044417488390a5215342a384b3096e12e44e489b513a61e745058a83018609941348965151e2742541c1790566196c4c84a0b82f21fa432b8a908f3b05e40bd879c8a5305e43ec811102f614a44b28a0b0e61253615b826500760ce44a680871505282e53882b702fe05e4088883904ca00ec174816f0ade0d4c359830f129a030c19c81330fee021c050854508921a9c4e8860905a914a60bc87d9022229c4505852905760acc4e9899114d627444c1c17902f6044453d809302fe20e422482e90ad60d3c0b7865904ce29cc4ea859d1a021a643f287e70c061e4c35189728a5305e40bd85290f3b0c3c398ca7b01251bae2ae834104b9186e2b783530c360b52294c7d90222282c0bf8179107205bc0bd83490ade15941a9873104be09a44c189d105aa2a3c304861d0c3626d44e08093088e14a40ea86a714e61baa398c7d9022205e4398899114e205fc41c816f14160ba43b0870f0672021c546815d01861e743f48a930cba272427e81428e6305bc3ec811114160ba43b0870f14e202bc39880fc828702c407e814308e600bc3d64a938fb20ba4088817914e62a4634c89d4951f15bc1a985b70ca52a3601e84471517) (ReplayFast.packedGroup 6 0xb140c78b9b06be309a05ac17d02f6016444c8139016a12dc15d86b7126205e447d830d02de1d84856817d02f6016444c80b5096e12e40bc80f914f615043368092816b05f40bd80591132196432b8921128e032c05a4151827202740bd8059126205e447d830d02fe208c0b7809f010e05cc25b81510cb2248459582e5067105ce0bd817f00b2208c04e809f010e04e4498817911f60c340be889900ae15ac2ae834f02de0d0435b82bb0d060ce406880d301aa0b9c492894912220ab425485e90bee06c20a8c17d02f6016444c82b30cb2248209cc09d02f6016407c817902fe208c029813909fe13ec1ab894702a208440b9809e842305f40bd889902fe208c01e802f127a1eb44a7417382f60164498805305d6015c2ea81730ded05460bc817b01f2016447d817f104615742b78073029a01dc600894502a2009c21a415180b205ec0bc88fb02fe208c03b894500ea247407c8a7b0126027449880570baa182430e81510fe6153a0b9c4710d2d04ee31386ea8273014c0bd805912620bac35a809d02f223ec186817d113203e402b85d502de1a6c3f387e901860aec15984b7124229ec049852d0f2612cc543409d82f60164498817911f60c340be889902fe208c07c80570baa05bc1a985510a92110c224843d06ae153c4a285f50bca17c402989130d361fa406182b70576241c25b85b50c2e279202cc0f900b204e409d879d013904ee0bf817901f20164088883900ae1ae435a854f13aa17c44dd8063164104e60bf817901f20164088883904d2153c02b817b04c20d442fa89bb00c62e3204ec17901f2016408882e914e205bc04e8547096612e44e484b71506030c505409d82f203e402c811114e2027415d82b3096e26442a689830a9d02760bf817901f20164088883905d229c402b85d50ad605bc0bd856f0c4a030c85d83390d521aac30187e920ea2b1c4e989b50272253404e813b01d629cc280813709fa0d5c07e89c90be200b41b4854f079a167404b413b81f201640888179136a0ba402b85d50a8604ec31d854f02e605fc0bc80f900b2044441c82e914e2015c2ea817b0be617c41a889bb00c2084424783f514ba0eba09dc07302f203e402c81110aba05ec2b783410c12105c4e08435070a272c292825d012502760b7805905d242ec09c80c30fd2189436d817f02f203e4088883900ae17540bd813b013a150c030806306a20d5c2fd81738d36014a09cc17f02f203e402c811110720ba402b85d502f6110c22483570a9e17c42ad805280b303e402b817f02f205bc0bd856f06a605f44d388d510da04e40b982ed096e1adc25c858314f6024c18c805915760cdc2ce83050b8e14a455a86170af114a60b780f902f2269c0bf886d02fa235417684b70d6e12e40b9813902f6015c53d80930632016455d852d0baa10f403b813b04c228b42f980530a061e4c4b4413b8c4a03ac36d813b01390cde35b85d50d8a1a1c55f87d70be6030c1308a2c85db03e454a8173027205fc436817d11aa05e44d380570baa05bc0bd8a7b01261acc2948abb04d20164061854709661fa455c869b0cae2afa0b9c13902fe21b40be88d502f2269c07c80570baa05bc0bd833705760acc25b8a8114f6024c29686590cb6014c55c8503096602c434d81730fce01840318793145a0d5c22485f5157504e607c805706620ccc178813905da04d417a8a2d15022afc2f98abb0c3e05fc436844902fa23545fc84b309722ae432d84b68c3f28b402b85e9150205fc436817d11aa0d3c1a9802d007600f44fc8aaf0c37063c86181e68c331a6c2218996812f09a422480968baf05ec0bf8823126203e402b826104d224442f9854e8873112421c843687e7110c031864d0d420fca2dcc17902f603e42dc81570226224c0be86570cb2032c4d180b117c9055e07c85b91126015c2ea817b02fa055c32b8659019624b405a891e82af05ec0bf881b112615ac1a7817d00a213dc34a87e50c06099c2ce8437126616d40ab45b980ae03e42ea856b069e05fc0bc817b02fa045408b8815111616e448082eb0d2e1f9430182670b3a10dc47e85b50b6629f447345b982f205f40bd888b0cae196406588f711da02d605a8be48a9f05e40bd894b022227422a6c0f90ad60d3c1338a7102fe05f42da85b300b615145ae803b008221d22a2c17902f6241c08889648a5315ac1a7826702fe21b40be88d50b6a16cc53e89f88a4f171c4f244b781f212dc55e405381f205e40bd80528a3b40843808000896f05e40bd8a748837163c3be43178b8e19042c7862a85df171c4bb4289885628fa0eec3530682094c2cb825883630a0c2bc846b0556280a0a9c1dd0335053e80a83d28287104c11b87a280af015c07cc17902f604ac60f4057829e05ec02b80f9022e05fc0bc8115102a050c47e844904d21ae40be888b02de125c48084f705d61a643f38793096612e447b88ff0cb629ec47680930566153a0a7c05702f205ec177414380ae03e408a811702f205ec2b7835305aa050c28f851d0126186447a414380ae03e408b8115029e050c0bc817b092e240417584f70d6a05bc390414f82f205f40bd888b096e12e4478815311fd050e07c817900ae045c08a817b0ade0d4c16a849712020bac35a860902fe20540be888b02de151421e844711ea23c40d8861d02a6024c47588ff061e))) (q (q (ReplayFast.packedGroup 6 0x11ce298895488e303b409344458aea0b74141832303f90bfe16c82ff03f5110e1f183df0a5e141c275443d854606ea21cc42704ad105e1ef853109d50fd62b384aa87e70f8c2258570827715d42b9816d02760c9c31943c3858204221dfc17d02f6031a1d8c77306cd0ebe12382f886bf1c4c21742ab855609fa1abc23306590d461678280866f141428683e0866715d42b98332866b137c2554333877a16bc1a585330c510cc61d08380865f07fc43d432b827211aa187c5a507c50c361b390ff07050c1e26a901685eb0b8414042ed874607041d842e7a112042c260839885cb0e6c3d642d184662222162c17707e50aee35c8438812f05dc04b42b78636262a143c01513fd09ae2c586be84cb0ecc3604251801a2992110c3fd1479087600187168423140c50241e78b92295a0e7c589090e0dda0d8c5cf139d06b62e383be81cf14bc07341ab841a07b20b9c2470da5055e170812e82ab17441f041518642168a09dc32b043904e6190890c822f144c25841158ba207f207ec58d06e903ee28b844481f30f941ef40c3860e143c0ea40b587421092059c41504761e7a04ec2d914890266278855509dd024e24c838080b308ec81186150f721cda02bc26b04a5014e2ae83410b1e0972028c17902f603e4398805901f2014c028811502f205f40bd811711160aec25c817f102a1adc02b85d502de147c1878093120213dc175869b0fce1fa43c980c30886112413088f311fa17d41a8409380a20c3c029851f00b203e408a817902fa05ec08b888b057605fc40a86b700ae17542b5816f0ade024c27a84f311e623dc2f885fb11fa0d4413482e7012e030c2ce859f0fee23c435386a506d2182c33983c711ea0e1447c409380ae03e40298051022a045c049830f0a3e01640bc817d02f6222c25c86b702de18f43f58a1e812705ec0bf8179102a110c22488f30be223f2028c0590d6e014c07c80570baa05fc0bc816f02f6224c25c82bb0132044c27c882f14f6024c28f809d007a111c07d80b50f260ccc13087e70d360d442f98050813b014c0bc817b01f202640898a7b0126147c0bf882f09f2016444984b90d6e05bc04e84430785027602980f90132044c0bc899d02f6015c2c18a7b0126147c27c805911260aec25c86b70baa15ac2b78353133e0274059835b016a17942f880510d8a16741e39085060902d60bc817f105e05bc4d48a79089202d2059c17901f2014c04c811309f2016444982bb097202cc4a789a2816702c407e84730f561c3204ec179133e26740bf882f09721adc2b5856f005a00ec017895f0f5a027409c83cd0f9a0da43d589a3016211ca04cc0f900a6224c0bf817b1036026401e802f125202cc27a84f312561eb44a7892c8167014c07c817902f623bc0bf881b1126015c53d80930632148402c82bb09721adc0b780b302721f543eb87930186110c224892b126617d42f88912827312e40e740b382f605fc40d80f900a6224c04c803d125200ec482805704d2098412f8933121224542db85e7027502660bc817b01f2015c53d809300a623bc290817f1036016444982bb09721adc2ea816f0166054449980990666098448485f50be624ac30c8050813305ec0b7889302fe206c0bc88ef0a4205444998319027202620a8c26908920262059c17b01f2015c029889309ee13d427984d309a20144495892d1996337432e83fd20f2247c64e8be501661f0209dc057069e0d4c01681e703ca161c0d68578813302642a986df013d04e60bf817b103617540b78549088624ac2fa85f11226014406187e90d3502760bc817f105e05bc2ce85b7013903ee01e8447016b08842a9409d887226a202cc0b500a603e402c811302f204544d584f900ae17540bd856f06a629ec2dc809300a2147c17a869b0fba1fac04e832f14f21a9c2da86090609027602c80f900a604540898179135616e402882f509f2015c2ea869b0fca180c05a817f105e15ac1a782670b3a16d404e863f135102d602980f900b2044c0bc8115135605f4450817f105e13e402b85d512be0adc01d85b900a20bd434d87e30e1e425436689a30cb626340578286813b112422389a90b66267202cc05301f2055c02c4095801e1f0202cc17902f624d408b88fe80a703e42b5834f02fe05ec02c8931104602741328269120e153c02984b70b6a099a029c059013a03e40bd893102fe208c134854f012a0994483825f123a0cd40bc88fb02fa22641a783410972014c07d80d101a64334492405380b202742eb805302f605fc41182611222015c07c893104d2153c2fa894109fe0ccc2ea854b0e1902660a68155154e03ea04ac17b02fe208c132890704be24740be8899069e15bc1a9802d007a026404a893d0b6e0794182825116bd02760bc817b00b223ec0be889902fe208c49880f900ae0d3c1a9813902a2053405a833105ce0b9448889210bd2196425b84b9013a03ec016803b007a241c30d893c813b015c0bd805902720544039817911f605fc4118075123a01dc4a2813b126202d417289210cb212dc07c82e7122217cc2a7809302aa027418685d50e161c443f5860302e618fc2d0854482e705ec1a983410d4a1a9c33a8609124a06ac12d4151827205ec02c893101f205f444c817f1046015c0a8802d007600bc483904d0e5e02d417382d105ca24440c489210bd2) (ReplayFast.packedGroup 6 0xd6c2b78565124e07fc1f2834906a608a42fc86970e26008447f8021141e427c2c988f1053610940e5876f0cee087247fc34f06920d4c1a088ff21351c4e1a48353069e0d0484c8c67001207fc389421d970608745d7469786b615bc2b28191124e0d241a982290bf217ec1f28b3b03fe00547f186970f8123fe3778b9a827317442b78353022a04e43eb48fd86b623de2b78565080521560e581c91845076e5b38b7f03b62dc23e1c55d0ade16442c784348df728d45d545eb82520b8a0d9c1ef174106460c88353069208942fd85f90bd606ca331c17f02f221522d5cc4f167a1bec5cf41b386a60d2410f8225036628ec0c789890b56198a0d9c3530692087c1128a3b069e0d4c0f281b3131106461ad834906a608942fd85f90bd6087c1f288f711f61f0c0bf817d11fa064402d48fd803a15ac2b783c7131216a433048fb8026003c5b148f786a60d24307821e91e326bc5a783a3195123be004801316691bee20a83a30df523b62b7855d086a0d6c2b583c902fe05e46588b57176e0e8c42ac9b10df6215403d88308df705fc0bc86fa91c7133c167805091ab0234011842c914322846588ba5028631b2450c34f02f20d241a9834102fa224c63e909117422fac209823b0eb6231406a897e9127224c5db8b9f0466103c3d148938822050c3d1823118bd0c8619082e285170a2c13f4889852e162c33348758742440a436c3eb1fed1f3618f87cc9073208c084482f8a6611aa2b4c46b08d212ec29b84aa898b099c2b484c508cd075649b87f303a9168e12e85a30a7211aa411c4c1098e119a0c8c18f032219a20a9c58102a50b0616082ac8fbb161c0cd46998d3242d43ee481b86360ab23fbc58d033509be13781f88feb0bec52d430184fa11a4062812c82970c040a5479986021e623f9c47b08d11fae16087ea89df005427747f184660692381c57d090211a4233852f0e0612aa3f7c5910af11fae2608a7e8497028c0ef83c500b5090612582408fd3173c2cb86f10c55090e2e882dd04851e7619b879c8fb317440fc4199852e066204cc7d9013106662c581988fcf0a0c83f82808fc7430427547d989d6141c52c47d78c6618bc2c786528fab049c3e6c3250505084e147828083a3074410945178452172c0fe42878a2e432a109c213050e15d40cd47cb85c207da3e4c2dd04ad0a1e109823d03f109ae14b827f04d60a02024c0130dc6070414380488f57119c2c4863a861f15dc18783e08f3b12ec1f9474f8752239239ac505097614bc1a5463b8c760dda381c7350ccd1b261f583d48d730af416186628c770de4364846889ef0ddc1ba84bb0e9d076e35481db209a1ce427b823b20461e9414e8dcf04fe0a5c30f8d9489ef19546b841db80461ae4354879d0caa413439c872f01a218ec2b98fc103b63c1c0e184f704a241da0edc1a1052e09fc140829d06360ab434e81db1ac518ee82687490e061eac826872f0c76070c2fb8251041e27947af47ab9eb208c44f281ab1f751c0e82687030e5218ee83589e51e020fc431d801d1a711c0e82687390e5e41ac77e832f0e051e7632a8e1c8e0700746b146b98caa375a354c59105690cbe0e08703065e06920b8c3a302e1186622686a88a8b001430c42bb801e15120bbc1770575025e35c80968aa7003c2a943af8b9e0eba110c5c904410c9e193825a877b0ef41b7424184820a823cbc40707b91be60e186f88e273f9438146138c263f747e9837f0e2606923bbc3a1016b1ca482e905101691d7614f87908e97115413d82d48e63003c30347298e5e1ce427b47218e7227ca38bd0110b851c5629c82448e2706f4471469788da1a5a309c6350c251c4636790228e1f1b3c3c8470d801e0024685470b846627d237cc77103111bde4ab86668de73d5c32a8f688dd73b2c32a8ebc8dbf3a3c369c6551d391b3614f86c58386275a27bc1c309ed1b0614f89fa8d7f0534355c6ab01c11ad614e80f08c37053430d80e08d63003c82646ab8e0e037a354c5610ab2114c27583dc8d4f1954730454d801e1532061c6670186198a352c1bd14751a86190825c8d3719a433082c9859215a234bc2850cd1016633e867900b11a5611986cf0f491a1e20986248d07413c7e6465788120f9452c461f8386187a326c0090c770eac3d64629873611b41b24627841207b2312c2370de5188e3bb84248c4308dc0f8461f8d9e27ca280c73903510b1628082c48b4b083c00983f1026616941b34513a09a144a30ec2370fc1186e348811e8c330ea407981c90091185e208905a8c170c7c0b445f783861f2a2f4c4111ff912c61d084b08bcf15f476d45e58c0e10443a545d7802a003c6c845b987421eb22dbc5531b19153e007854e8b6b083403845b3841a07ba2a0c14d0a8116be2c5857d1df1169635880708b3f00341038fe28ae3083c7f1455b87e2083c0384553801a002c71845518386286c196454f802635d22a6c3f10f81152e6c5800f1dad15261f887ac8a8f09dc329454587e21d422a1c41504761bca2a0c49901bd14a600a80131c5914861f287ac8a3f0e843bf8773016b0dfc02a80b48a271d243b2450f846e105451144ff84121d9227ec415127113de0c4832f065913ce1d1837e89e3181c1d18a6689df0e8447244d389260e0a268c409127112de329862c88c31e5c23044b189260e02247c4910705)) (q (ReplayFast.packedGroup 6 0x540c5484382fe05e4421807712c10e7e1cf8c5290df23bc5e5440182fe05ec200893b10de018451748d382f605f423f80c8919310443278ff907a122862c9877c843b08ac1188c730fb20872449cbab169631541bd856b069e05fc2b78353199e28941e581e50392210c0488b7e90a311bc59a83ab17b1212e1db90a08f47122c373476582fe05e438d80910e3d1c6e0bf81790e361d943c78069104e01ec425478f82fe05e40bd881900f620523b2c17902f6019403b806311d11c6e35a806311251ad60bf817b10a201a440f46a5869e0d241a98341165a2dec1d18b78888f2d242238ca08b5b05e40be85ad1192228c06c88d68b5b16b454480d5132516b606b80d3136515165ad85038caa2d2a274c493093233620c8cb4901e62f4a02bc057032228ec0d7c297035e09fa1a1c34311e23222269c59711f9111e65e856b0aba15bc1bd83a9085e0f2c331403591a2233433988d2806305fc0be80350062200a1cfc411173d0d0e4788c8f07522d02174c2b319420e7c65842b38822105466141ed81aa24e20a1cfd50f21015e02b801f02860d041a48353069e06443078bc7188e015c0ff81ed059e07bc3a4871b045b005c59e41ed86821f9a0a1c7130b5a050c636819103fe05e40bd860f179e049c16781ef0e9241340058b7a8287015c0f6814303220d241a98017045a1c4c1598beb167e183c5e480050b8619442a28c7705de0892159c17902f6049c16784cf032207fc0bf81ef0e8a1d247e9900307ae1024046822b0d4a0692116c17902f604a438941ed80ae16b40c8817f02f2328400f81ed04560234204801716922fc4116860f17a508b639e80050efe239449c84d30746122c65d87af191907b602b8c7103223fbc3a4860f17a61c6c00b8b48831f05e40be8fdd1fa60e0c0d4848b0d69015e0c78ba70a06314c11881ff03da063c5d3850318a608c42d68ca10aba15bc217834100ae050c1a483530e8a3f747e98791034a06f41168b49039232f40d68224845b05fc0bc817d00b60e6c00c838117e2035c06c889e831f140c2d6855d0ade10bc1a08057028606440ff856b02f205ec1a48353031e2e9411683e5044a2d7c2c381ad07d62e8c54c837507360f2c15982e903de0bce167812685d31d147ee8019172a024c5dc42b3832207fc1598051059e07bc30787490ece2e42159c55d0aca0d0c3d784e8845b06442d6834100ae15742b7842f0a06063c0ff822d099e0f54392878d059e183c5c887e70e7a0064598426382f205ec093422d83fe014416781ef0e9206443078b910ece2d7a0c7c1ff02fe05e40bd818f0822313c3b282310e92400c11688291032098c1ea84cf022604a4606426383fe2dec0338512845b08c4208817902f605f436b807711d6144c056860f179d063e0ff878f11260bcc80287a307a6098c174830b046208b43c38789189e3f740c7805d0d95063e0bc817d0dae0dfc592817f02f205bc0be839b007a111c59e80a100b6021c0c783390566263a179c89302fa05e436b81ff00c62dc45bd876504621d147ee8fd305e5224e0bc817b123201d447a478f83fe05fc0bc817b06920d4c42c8835103e08c4627878f07ca08945b8858707d6019c4498c4a8f1f05e40bd9005059e04440938c068a0716b42ae856f085e0d0402b8143032231c46368ba10f1e31b4208817b02fe207c0bc834906a608945b985870a061c7c1f5806718d6224e1ba839b11c9140e2ae83410a051e3e3c784110aba05e40bd834906a60d0403a88f5044a2dcc0318503136d1e3e208817f10b205ec48c855d06920d4c1a0822516e6018c53085038bea095c31741438b5a07fc2ae834f02fe05ec1a4856f06a60d042168255139a050c6388c7d21222e845b9839f0476246442c80631141050e2ae856f0b5a10b44e68353068209540ff817f02f61e3c0a185031962317c5db8b89082208c4449450382860d4c1a0825502fe05ec1cf8503173e2d7c11988939232018c42c450386a60d0412a817f02f605f428181ed1232231442c874500c63f747e98b7116f60bce0d282f313cd1e3e2ae856f085a1e3c661414391262e940a18cb091430d4c1a082550aba15bc216834f02fe0d240be8c7118fa42446368ba1073e228411d8a2b0032231442c803d167d1e3e0bf817902fa32846298ba7082a08ec28988c510b225fc3c7802f01a62d2400c8bf08e2715741a4856506821c4a47ec5c713111c4e17184ed00a11a8e640865518e516b601385ac8d2f314c62a84d5180d17e62ae856509cd16b61a08191069e0ab42644503869e0d241a98341046e08ec848439f881e104c5d242e59fca1c2210ec55d02f205ec2b284e7025106461a48353043d014e0c888fd0ba20d6c2b78565124e0874029907b06b615742b78017142e00742b1843480a708740ff83e500a60a6e00a817f02fa1eb4000839b2036281c02d40c1882a0e0a029c0c1032223f42e880530af103061ad856f0aca0644493834906a60302029c35b0ade15940c8892706920d4c114835b0ade15940c88927187e087447e83d9002e0a6c1f2834f02fe0d241a9834102fa17ec2fa909b001e014c0bbc2e500b5014e2ea8b9b18460d3c0bf817b06a60d040f185ad0b3a0bbc0298591187a096c616823b0cc610545378a6d14d2216448c839f0d46140c0bb429b803608760c888fd0ba2) (ReplayFast.packedGroup 6 0x5f40bc855d02fe05bc1a08005209a1ce40d481a7045608bc11c807b00f2071c3c787fb04ae04dc09a84af10821acc07540f987a2009409c8031091603bc3bf837f082210243b9817d02f2007c078802d06f600ec2b5856f06a60d041e486630456096c0d485cf1fa605c407c80050b8503e65ea885d01f105c6204802d004a00ec1a783530c1e0efc0f0827d108607ec0e08c311856014c1ef40f990de2f2c5e980f906c103be0be817901e200ec318855d0aca411439e81a9034e08ac0de81c1092211ac276811504fa0efc51d8bc280630f44016813906f615ac2b7838107121dfc0e481c1208a06a401880ef01661cf40b883c9088e1246619860f17a905c60bf817910e601d44d940ef803e2eac0b8873d172100c61c0877f071203bc01844478076234c5ef841b17b100c61e880310c0d106e2e7841a87a304e41bd8025007615ac0bc856f02fa1244280844701e200642458b3d070202cc3bf8b57208a173c0d4822b07a20f2c20d83c88a03006400f8b30892300645a54447888e122c23380190922120459a4491804a2cf40238b2d0ece002c099873911ca06a403c822b0f1d111e023802500760e043bc877f0e32411400c80ef167a11ac05981a9099e2d5c11585cf03fa0b3c13e83bf166a40b459641ad965a003c0058b4111a62cd2023c03b0c62011c00c8b38808f04e401d8631182605e40be8723008e122c0788467053a007c2368b99035a1ce482e905106fe10242088c1114b20f941b0847d181506b6012803b0c62301c34e81a72046070460b8c1b180a173c4244047807618c40128c07003e2e641c087750dc61c8c5b58091008e06f40e08a3b180904e60be81790ad60dec2ae845b003e129414e802500761d9438f8491088e318c3b485c311ca3f4c2048411082a1a740d48cc719f21404115907b035a04e23b4c00317151c7e3b283810e3e1dfa3b2c01916b91c8e01d863100062daa38fc60700062e3231ec17902f604a22f5c00d040e21c22c3cbcf02662dea28ec34f06a60094815411b8236215462c45019952339c2488cce89671f0c15a4197869e0d241a9840303ca065a201c7c318f500ee01d82ed80a205e41a0817b069217aa08dc1c1039230da01dc01f02360d241a0803b004e13941718283196e100c00c80ef05d905c630788d3173605c45d14403804a319a176c4e506820d24171828108ce11b41428403167e302417688d316e62f24001851c85db119c236828518d60bb414b8c26880713941a0834905c60a0c14e84031779103630788d317360bb45d144038f221ce45c689c316b900ee012803b004e100c62a8c630922313a201c17d02f200ec2458019004e03c414e80250806111c2068c81092231b2223cbb909222e92206c17d02f2122c00c802701e20a742238b5b171610343c8444789221e445bd8b45081b270c39c440386a60d041298c7317562d2c11887910e6e1d1c206840303e110360bc817b0ed2049a201c34f02fe05e40bd834906a60d045d5882d105608c40488819022220a201dc56b0aba05e40be803b053a12921e8c17f02f2218c5258075132500ee1a98341004a094c01d86fb02360d241a9822507a217240ff801907be12d41f2805316ee1bbc5a043d182fa15ac2ae8179094a00942048019004e03bc1af83d10f3e08c435143d182fe23fc636403b82fa15ac2ae8179094a0d4c1a0802504a6046c0bf817b00762e7c5b883d107b200640778b3d01220fb6410885300d221e21e8c02502fe05e400c80ef167a0fb404889e310fd00ee0be856b0aba05e401d84a483d705fc0bc817b0e361c7c0f58a1d00c2245a0f5c07500f226da01dc35306820094129811b02fe05e40bd8027003203bc01d8ba116e62cfc1f6809113c62084429887f00d20f6443c403b82fe0f445d28b5f16620fb401d885303d6081c106886b1736100c5d9403b82fa103445f803d00760e22206c17b03d6081c106806117362ecc49784038b0e26f21f6c17f02f6246c42d806114410f460bf817902f608c448d898110b6288403b80610f3e2dea08dc55d0aca046c273435f98aa195463142b3946e2dfa08dc01f00ae009c08d856f06be0d4c1a0802504a6314c6388ba704622e9c650817f0ade00645a4844716fa02443b2885914a20bbc159411b804e015c01284cf069e05fc0bc83490ade0d4c1a0817d023631b4848801f06be094c5d0841107da0f44464878709163f747e980f106fe0a7400c81a7167e00fc020880887db1c6c5b941638ece140208dc01f004e015c01284cf0ade0d4c1a0835f04a6046c0b18c4f00322cf45b880030c2d058e01384cf0462058c47583e78f0e1e347e9818f8daa1e44831878a82c7133c20883d7031e1e1a08dc403004e133c068816f174a2c8c5cc816317462d7c1f5811b07aa2e443c2860f00323fcc5cd8b3107461092169c0130c0d058e0138ba517322c8c068816f11a62e445af811b899e04cc00586070d9603843c687190d0a0f541eb902d02360fb41f3840d059e0b4c0b182810e460a1431e9021096602e2201c353068200941298057177a05e42b7802706be0094267817b0aca05f409382cf11de03c400c829d120210448258231167a2dc43b287af08052406627814382861e2a47fcb7b168a08c4048885a91df009c24585e9189e1e2c3a4900311d70f5438d8b7a91af))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80c10b811c84070554176411d802e061401184cf023a080c0c9837f07462d6a101c587168a183c0e08c2c823f327400781850d961c640b08023042e0d241a0829d050609fc1718155099e047408f80d912720a642c341ad801e302452c84090046303400b8a1911c9058660f8c9d001e053c10b818506920d040b082e317420144267861a82c3327410b8155099e0614007861b1779053e0a78b77029e07a410b820302c21c4c64681ad174618f4267831582fe05e430390590f1a08ac1eb8409011906b60a78203042e06b2105c17f02f205ec4b788e900c6209a0d6d059046208dc6258c970b2e21c4103820d185623f46494161829e085c0d68ba3040641641158237073e325c204842302c23222101c00b001a2f2c3078c2a82c30614303877f02c106b60bf81790042005c6258b41000641641158233011a10ac64b4161832632620a7c217171a0d0c0a78ccb03d21c4c02b800f07d621c40b081ad03d505861f5810f001e05fc0bc840902c218f404684cf045641243644161a0b22c8c0c2817f02f205bc0be82070406082c5cd860f17220c54030880702c220ca18ac18502f205bc0bd817d11e622540b0c3150a56058407a86c683d705fc0bd88771462018449f414f868607a402b8b8d001e085c2ae856f00e60ea4115823103d61024217840307d6053a201c02918a50f460bd817d111e018c45e4343842e2e341d4822b07a22e34007821706862ef41cfc39f03d50d0e5c6800f0812102c2e68423081a08c41a18446880332940888c0c8687085c5c6800f0b9a108c1cf83d10c0e41343bf874903de081c1068343185a134c6564343881206140c98c3f0ad615bc00d83c90802100c1a14447830a313c303877f0326318a206c3d1171a003c10b839f09662e942b5856f175e0f1c1d0840088170f4467e823717790f465c6800f042e15ac0bf81790ade008c1d4822b011a10242158021002e0f241e8823316ae13c465843d1989e2cf41d1840106fe07fc3e343a9801e41621d3c013002a0e965b1860f16d90e7e0ff8870871308dc82c435f8b8e421211cc2070dfd085e167828105323274167817902f6049c10b8c6711f6307c1678051099e06145f28b8d026608bc0108bbc845f053441e4217859e00b41a081a10fcd074e028855d02f205ec2b2812709d5071e2748938833f0a5c0cf41c5848e213a0d6c409029d067600886068337173c8424185805a3002075c58d033603ac02b41378b2604d62bd8a0e8223139431e40f987360ac2078c8d101aa2a7a01bc17f02f205f441880370ff503ae10b87dc81770d3c1a981d281634134394403b88fe119a01cc02d146613a45f940318c1e2cd2016c765007200c4012803b0c6205fc0bd817d0162301c016803f008203ac3fc80bb022100b601c80b1004a00b41af80bb8062009401388d301f100b60188353004a0d3c01680bb03c203c401d8631007202c4088c66b16e103e662783a3189502ee012803b0c6200e405880310736183c5b88bc50cd6009c62783a30002312c374870101fa0ac41f2846d00da00f405d4039805a00c4012834f02fe0d4c0be8003006e001401980390ffa2d8c30781e0816302c40168031004a00ec318855d02fe15bc1a9834102fa009c6068a190752007c6058c171732106c60d843504b6105411d88c5007a2162078c17f02f605f440b803d111902c601380b081d700c401d86310aba05fc0bc817b0aca05f401f80410ff21fec08984eb101902c6018803b0c6215740bf817902f615940be8185016200fc0e38041038a1fe43fd81130222203440284eb0f92204c296831901d630b4307858681d71acc018816f07460e9c1d280eb01f22f92075c137026a03aa058c353004a0d3c01680b103c2413439c89e1034d02c60c2834f06920d4c1a0819d209a1ce484c855d0aca00ec318817f02f220940bd88170226211c275817d0ffa00c41cd860f0b0e0e8c0d3829d01e2118c42282b101622f2a0cec03102f205ec0be803d111a226c0ce860f0e2e007c03a8b5f02662e420cec717003e28020c2c03103820d4c012834f005a06040f0803b0c6215740bf817902f615940ce803d102e20948268113030a211a0cec03b0c6215740bc817b0aca05f4446889b209a044c45c818589da174401d872f0e72069c0d2829d045607e40ff8a13030905c686f81a6827328dc4164031804e00c465b40478caa3402018c56b0aba05e40be8031053a00642528139035a011a09cc17902fa00c414e80f109160e043bf856b0aba12943038003000e00140048b6301f3183c4698c2a808f05e40be8031053a1e8c0784031804a0f440188047178a183c61180070f4600c4012813918aa011c5e280ef8902119a023c139004a00c462a83d10076001400f86070dce1dfc3b9848b06fe119c204839f08da17441ef83e506c21ebc625403187a204e401d86310aba05e42b2817d0062122c078801f008e2eac235846708da03bc5c880050b863f4c34e81a9034e2ebc11581bd03822e6c2768581033a09f408a40ef877e0a1420640478062122c00f83d1005a011c09c802506f615ac2b78353068203bc3bf837f0812104420a80f902e208bc12d8239112614741e584470392210a11cc41b007508be09c837b007618c42b5855d0ade159433183cb0b3a111c2758cd5147e32ea0b8c40b0a46) (ReplayFast.packedGroup 6 0x18343398cf8806b15ac1a78267030a05f406a80f1006a22d42d08ce680bb06140bc817d00ba233c46f405f830a317c14f8cf880bb06140bc817d11be036406b88ac80a700b41a4834100a60b8c01487e680a7014c023855d0aca1744276908e80a7011c2b5855d069e0d242b2805304ce16243d7847d0af211a4330839109da12d449b40538b221df201bc3fd0b9217f2019c55d02fe05e42b788d480630a7c5dc402f805a15ac2ae80b7005e00c400580030c1e2cd400e84ab0016000c59a801d179e0614019803709322f8201bc00b00062cd400d802d069e0d04156817f02f6248c02e8864806706140bf817902f605f406c836b00ba089a018c0b700622dec00e8b2d000a04e2018c0b703020e940028b2d00362dc41bd8185005a15ac2ae834f02f60d040be82ad171612ac24c829f124602b4466402f816e011c02f82b1005e00c40058b2d003a11f40334031805e00cc0188047056211f400e8185005a15ac2ae84a700a6054c0238487056100ce0238b63165a234c00e8066805f05e40be8037005e00cc451406786820d3c1a48353105a0614016856b0aba129c5bd84930239017e05b8181029e017c1d28067008e06140028b2d003a2dec249847d16fd019e245818500ce0014596801d16f6124c2338b7e80cf011c0c2834f06920d4c1a08b6311a620b424a8b8a80bf011c005800300be0da40334153979e124c5ea4067891606040c2860f08ce2cd4248801d09262f3a02fc17f02f205ec033881500be23ca033c17f02f2019c02e8832829f02dc016856b0aba054c005800300a6183c0a78b3482a702dc08e802d0ad6157409c8005165a053e00e84aa827306041d2411d830205e40bd817d11f222a405683a4816f02dc006801116c60d041a7834906a6011c4698138816f011c1a7817b06920d4c1a0817d2136002c84e8bc280a705fc0bc817b106e017447c404782a606940238591069e16641a9856b04ce02dc1a0802d055a09fc183811d193a014c2ca85650ade101c2e2865d029e22240f18299050a008c088863107ca05fc0be86a303b60d0c1cd805b0f82167c4288c32808f011c0a9c20b1939011e023817702a60d3c1a9860f057105de2b7856b008e0f1c016855d060e02dc08884a7023a05ec0e98c9d07ca06140bf817d00b623c42d6827d02ee032c236876b06c105de0a98047823a32741f2817f02fa0ea40ec8177037a011c05b8631023a0c1c0bc817b02520f640d2858f139a164c1d48111193a014c62a8bab043a1c5a0ecc1a50b260d0405b863106a60474183817902f604a41ec858f139a09641d48c9d0222074c16786a30ad615bc1e488ed0d0616aa0d2c5650ade0474203814f13c9054e18380b70222043c64e811d07ca1eb43e0815308de333c1d0840082a72f641d08bce829f0c1c08e856f0aca02ee2e48406816f0c1c08e80b702a6172405d8591144d02ee05b801d030a069405b8023029e2ebc5c1814d0ad605fc0bc856f02fa0f345a7809110621fec0208825005202ea0a7c1a5023a02dc0118c9d07ca193400e8b2d1662003c0a78639016e007464e811d07ca1934596800f0f8211b430241a5816e069400e8b38834b02dc64e811d07ca193460b8591060e054c2e48a2682a704742b78565080d02de08e856f0aca02dc20340b981e61ea434280b8816f32dc18385c9023a06141cf8c9d00a60f94016856b0aba05fc0bc817d074e0ea430385c3209a1dfc3b98fd30e5e02dc20184ab02a6102c1cd805b037a076400b81a509323fa46118b9f053605340a78061106d069608e8c9d00a630fc6318251034a21ec640440b830a327408e83e5084a024c61f4403874e0ea4201856b193a181c3b9811d07ca00b42ae84ab06860e8c5ad8b3b014e11b4233850288070e7c05b83a7075215ac0c28c9d023a014c016855d069e05e40bd834102fa12b4255834307462cd45ad81330932053c1b58b311246008415640b7993a04741d383a907ca02dc35287ac816f0e9c1d4904d0e5e181c3b983a9023a327402983e5069e05fc0bd834906a60d040be815321361094053839b08da016c0de80c9002e062c5b18b5f016e053a1d4c11d193a014c00a800f00122db40a98b2c874f047464e8053074e005400788fb095a2db21d3c11d193a0f9430387730ea233aa1cfcc9d023a0f942b78565181a101c5b5839f001e16e460b439f993a04745b5800f07ca05fc0be839f002e0e9c0ec8176874f3274183811d0b92014c016834906a60d04177825b03f20b8c3f3439f993a2dac0078a1906873274290811c860f23dc08e42ed89020a64334422d835a085c031806980d21ffa10bc17f02f605f40d6888f00ca1fe20a7c18501c21a440a7420b801e0e9a101c6830466170c1679000823f047c10541ad82f605f444a817f02fa22f40308806829f053408c88e3045d047e0bf817902f6047c47980611065047e0bf817902f601a40328814823b2e3408f8c1f023a047c64e855d0aca13b400781ad0406053c1838cdc8407047466541ad87d6332a0b0ccdd030a186c26a8cca829f11a42368094823f053c3188c84823b053c08e863102221a8a08ec16112da00840b082030812053c64e81ad00461cc43bf811d189e0dfc1d1822c823b05841018409023e32743588739023a069a101ca591399047664e800f0d961c64398877f02c2)) (q (ReplayFast.packedGroup 6 0xca030c17f02fa06b4034821680a305e40bd8035025201442fc8051099e014c02388d3002e0b3c017817f02f20184204808d045601e45be831516e501e602982cf00ae05fc0be811f045a0614017904d0e7200840c880d303520c54623406180ae05fc0be8045023e01841164065835a01941e84061805e00c40f6818480bf05ec0f586b500ca018c487405384c600d2028c033099e25b40c28031006a27342048111005e071a019c63d006900c60188033196d01160179015008900ce2458035030a014c06a802900a2017c3188047003a00d42ae817902f615bc1a9834100ae09540198433015e04a40938151069e0d4c0f2834104aa011c3fb80ac80bf00a4023817f003a00bc1a7817902f60d4c1a0802300be015c12980d903ca1fdc05b882512b6239c4ac860700c21e345af80790089017e2ca81b7008d0146245802300a200f402f40518046011c0bd818501aa0074245803502f20d4c1a0825b007a031c0288128818f0d4c1a781e502f600d40bc8129024e054451d80ad8ade0d4c182834f03ca05fc0bc817b069202dc10f882512b625ac4738967018e2562029c55d0ade008c01e8053015a10cc06c802900ae0d4c1a0825301ad0366023856f0aca15fc1db837505de101206bc17d008e05fc00e834f02f60d4c0f287f7016e22343fe88b11166424c03089d8815b015c023801d09160d4c1a0802904a602b4057c59120d902b6023834f02fe05e40bd835302fa07943fb80b7111a1ff445886d701ad014e01e8023091600d40bc817b00be014c093405f808e15bc1a983410b2a108c2e684b5073200a41db8253096d014e01a811102f605fc01e802302fa05e41a9834104b2014c02f888b0ff2224403a86fa80bf05440238185005a0d3c0bf834102fa02b42ea85850b920ff425a80af01b2017c401909f0559017e167817d003a0d241a9805f00c2018c1e888cb043e09f484f8196815f00d4088817f079e06141a7817906920d4c1a0817d0ff622bc45286b30a4a018c162848d105902b60a88353068209641678179069215bc0be8497044a0b5405780ad115a227444f88af018f01843068b88815f15bc1a982d502fe05f440787ff10262004408860d0bb233ba056c34906a608941a08259005e05f402f806111761b2c03a87470365017e0178b5f16e601d482c4053808e05ec0bf817906920d4c0be81e7101a22ac44c88c7044a01d406b88c080a315fc2c883b707320f641ba404587ae2df2018ccb7007a00d40188111030a007401186fb00a61514022809101e606140bf817902f60d241a9817d03a601446398bd50922031c307820704fa087c42680d3104d01460bd817d00a211b40648be480a700d408882b2808b00d4088802f03a60b3c02286cb053a1d1c642827f03de0a5c1038c42808b00bc3a68184806300bc023855d0ade014c0188ca1085e2e94303878d07ae0f54174803d00ae2dec1f7871b195a07740334031806200f631880348063011c01e88d317ca015c023801d007a234c0c28031174e0644638805f16fa05f4023817f003a2d240c288d3032200bc016809110161ffc2e180e7040e194461880f90089017e0bf817b02fa226440688c100c22df2018c047007a423c0c2802f0c0e1e3405680f30ea6015c01786070f1a06141a9834107aa0f5c1f284090052094c07880af00be29340188b9e81e305fc0bd817d112e202c45f85dd01af01845af40af8b2a011c016855d0ade0d4c1a080e704ae135c31786330ca615d41db8370815b011c00e8b3107aa0f5c2098b57165a16541f78b5300cf16145084053806a098c167802f0046328418a863118d901460178460807b15742b284e700a200d40c2802d0ad615740bf817902f605f4254888511ba272c4a480d3153609f431883bf150a015c0578a4300c22d8a01ac035196e307c2ae856500ce13b42b5802d006a12ac028846b030a13a4167802f02f205f40b0803d11ba272c05680d3153609f41df403d80ce00d42ae856509da15ac01684ab0682014423582cf005e05840c284e9069e05e40bd817d177a0084156803d06d6248a01ec067006a15742b284ed0ad600b4255834100a211ac167802f02c22ef400b817f02f2008434b834f055a0614274817d0226014c4ca88a9106e00f414f8b5a815b0d042ae856500ce13b4028856b005a00d42558185069e05e40bd817d11ba272c4a480d315360ab413e8021150a02bc5c840679a0200d465b80670ad600b42ae80350956011c2b2834106920b8c02887af09d5019e0c2802f093224e420480470ad600b42ae8035095641ec3d7809880bb10441e94053805e061427486e6806b00d41a78341005a06d41414035808e014c2c680350af202b40cf4035869e00742cc83530b2207942b78595060a0d0401682ad00ce008c12d8397006a0172056c349068207d41714067853a1324029c047003a00b42b5855d069e0d4c1a08053095200a415681e1015a035c0338184815b1574016856b0952011c00e834f06a60d0415681e1015a035e05b857f0b220edc2e0884b0cb609fa05bc11b169e2cec0e18b3c815b06140bc817d02c9019e03380d901ae424a033c18502f205f445b80d312c500d62b5834f04ce0d042ae825d030a00d44708a4f153e27c430685a119c500d62b5834f04ce0d042ae825d02f200d44bc899b1332) (ReplayFast.packedGroup 6 0xcbe3978739065d0d56118904d0e7206a414e885705050d2e2c1834a850f411481a828686a728540d3434f8aea11140bd434b8afa3efa1a4c27f0cca0b0c2624343802a0d0636586070f120a263b9888281771434218836901760f8a054c28912da10ac529824d0ada213c054808c867308c438b407b8d56181c3bf838300f627d2199c41503250cc61f78133001616d2194c44b07c20ffc0284325885201420efc1df008d0c7e2138050837306e403f431580160382189c6551e3d0c3e32a8f40860f19547c34305840e17da17fc00d1ad50bf62c1858b1f02082477442fb8b821d2c2dd42f389b20142178c007038206d2174c645017d072e0e580070315053e211814e83d700240f541ed882607b2027c487009d0b56007883a859b0b7c3ea42558b16179a055c0ab04a9054e22a815281c70c94071411b802a046a01bc585006d0b1611e87e884270b6410942bf85fa24da05bc3bb016d037611e813c80833f741c08fd30e0a037402081a6857b14dc29c863284ab004400985b6830b12ec0c2419f868e09520b5c015033d049629a831f024a05aa15dc5390d410ae6283852f00a10ade7418e870822379a159c4e100a10ac63c686d50f0a406c10486f4854314bc255855f09d909f62e782bd04fa0bfc07581fc82f70b844ef817b03f5048e1468293008d032e14c828101de120483c80cb02461fd214dc5290f663b3214bc2e1038d09962ac85cd04c90a2e3b990350eda3f4c143c1a704e7285446b40b9800a02e2137c499053e02ca135c6e91fe601c41b381311491099e127863284cb109c13842638ea243fc198426187ee014212ec1c30369096626f85590aaa0e3c05d83dc84a7137c2ac855502fa11ac2e485370f2d047e2c7811e808b107402242518afe03c2091c4630246032a120c46b08d2127c23c8050829f17342ca8399029e0f7a11ac0ed025d08be2b98666845b135430b4227874206b419842258b1211f41bb421f874600241be83d70916133c2328364843b12f42334217853209fa0a1c299050209fc167829d028503360668299042d03360048015042e00b469d865504fe34dc24080ef0fd6033210dc52f09d9085e009800f00123412105c4150c4907d6151828a83db1fb436141eb87461eb20f2c2fb02460a1a09ec5cb0279078e1f5862283bb20e426383c3219d076e1f8820d0bc5071e14081c7050504a627283f707f611fc23a805101ca14ec4ed40e5825e04a417d8514809f162433381cf019a09fc16680e5009d07663d0841513fa0dfa0e9c26d03c20cf412941c7857a0454340890b009506de1fe8e78836b1dc40c5410b8252042c09641b38c5a05bc04241ad891621741b241a5899e1f420cfc3a303821d520cbc1c311ad015682e905106fe01541b140d989ca03642354145828a032206cc57509ca03620c8c3a106da0aea0c2c4c1019105fe29885b106e61134217846709b2017a0bec46b01b30364234417b85021f4c02540e381c605b20bcc2bf008d05de36d80a082df0ca412b416588f211a20b0c33f04ad057625e805082a717c416a4151859a132c844410b863e05b2027c04f0215053e286845300a102a622b80a8828305d425c8792827308ec1198df882570bdc18e8046823f19044c3411d87be014c1f040d588fa035208dc009001e341a089c3bb00a1044600a80111e8211fc721410d840e00343f040fd802a3f82078c47f01e103e60058133045d03de29a853b08d503d6233847308d503c60788466805b00b413540f1805a18ea075c02d0481039e01684f681b300b43ce40d7805a0fca06ac02d0f55034e016830e818f00b41de40b7805a0cca057c02d09090276016809c815b00b415b40a5805a086a03cc02d148901de01686bc80eb00b440e4069805a09ca031c02d04c9012e016804a80c300b41b7405f805a0d6202bc02d0219014e016835480a300b41a54047805a0a8201ec02d008a00f4057404587ee0f7a01ec73507c500d61fe8a9880671acc1898760805f029421d826e805b00d43188053059e1594016856f007a101401780690c0e1e345c683e50066133c1ea8047030a00bc82687490e720dec638905903de081c61880eb037a01142698cc71fd2314a022cc710aba15bc21689cd198608dc5d3403d806a05e40bd82f3171a011c01683fd005e41343a4803d190a16cc67a403989a241ea016c03d005900c620883d6805b011c028802d0f761bea016c07900a200b401882b316f62dcc5908035005e011c0c2855d02fe05e40bd856f02fa0444469842f16fa2d8c2088045209a181c26787490f1a04ac1e982cf20b207bc03a8809103e01dc07b82f1087e1b62018c079005a2dec5b98b2100a200d4087802f008e06142ae817f02f205bc0bd856f02fa00c408888d300ae10bc5be8b63082226dc4b88045106a23d4365826105e213d484081410102229c0ae823501ea0ce2018c2b3005b01e40288035008e00b42b5855d02fe05e40bd834906a6017c0888033094e133c0188061044a087c25a8409015a00e44dc88f900c620da056c04701fa0e6c0bf817d00ee00e4405817b02fa225c03188d880ef00bc0c280d500cb181c3bf837c80c300c40178185023e018403b81ed00c9017e016856b0aba15bc02b842f023e017c03b84ab00c3061408f806101aa05fc0bd83ec80f30dec034c031099e))) (q (q (ReplayFast.packedGroup 6 0x9ec023406380c60a6438140d7893e126c2c4847d01ce035c02841878b1211f484787af0cd214bc28484ec824b1a04092907a82bb14bc0ae4185840e0e9a0b7c5970a4d041e4118106823f113c52c40458766047c0224169863a067c1714165883e0c7a0a7c44f0969017e2c4847d0f5e017c1b8411f8aea0dd2064c421064900ee23f803b06e60ee408f847f093e128c1b983b3070a0e2c12080510a16032209dc4c3043904c626c816480a729640298154825717341ef83e1083e024208fc475076a0dca08ec22f06061982084c08d003e1f340b44075848e06ea034c1c721a60b6416e806900e903fe284866081cf162434d8509211d035e1d98376818f0fec13040b98b920ffc1fc82b901ad02de1e190cf02110216297853707b5018e07f80ca80871e34144403da08a063a004c0270086018c211907b14b2141c004845b0b2a00f41ad83f9003a0edc098816e8087108c031907b0b2a010c09d808514b1010e031803d084641ec021842300c641ec52c85070b2a14bc1cc80b7027d018e01e8063003a1c3401e80e700c600746a583ab1eba02e42118a3f09ba138c2e683df007a0d6c004845b0b2a0edc06384070f4e0e62073c4230b9a0f7c1f287ad007902e62118009007a0d6c08f85cd08b6110a01ec00908b6039c08e80b9007a14bc1e4411d80c604741878008823b039c004845b0846173483d84430079039e0318009084616542e68a3f07be138c26e814f08b615e40958f4280c7108c0318a3e8173108c51f40638846173405c80450b12047429780e700c60f7a08ec4230b2a17340118399007a0474271814e817302e42ca85cd00460f441f2801d0af236fc7018d4f05fa1bba01ec4230b2a173408f803d096a0f7c09d814e82e3002c00680031a3d053e01e83fd0109032606782c7019102e605c8423147e138c2e683df0b2a17342bc85270afa021208fc00908b6108c2ca85cd0732007430c8a3f07be141c2758407076e04c205cc4230b9a0f7c21180b90a0e28fa05cc00908b6108c05c855709d628fa05cc35b0012116c21185950b9a28fc221801d09d60e642ac8533080e047c1e640098846002451f406d85060bdc13f4009801217342ca82b48087108c2e683df0a0e01b41ad83d909d5002605c84230b9a0f7c283802900da1654011814f1e5a383c7d580090e92010c7a9813b02df0a5c275413b8a660992021c2310c4e16bc2bc4009808601b400e8d5700121734211859507be0f94828836307360e642978085884616542e6808508aa04ea0a7c5cd0b2a108c021806d005200741ef83e50172141c011814f1a36356469f817102de1ce439b90510e8e15e483582e71a6e0d8c313839b1a8a0e64297812a82e308ac118862d1a8a11542a381f882df0cb48358d36829f010c2e6842307be0f9432641318aae14bc1e683988173108c2e683df010a17b41af4085884616542e6862d010a0ea40b74043808601b603684230b2a254451f84df08c6053a036c4230b2a1734036855903660f7a036c06d08d1024626f82f280db137c26c83d28087108c2e683df0086108c2ca85cd00da02441cc802708a639e451f803d00c614cc138409180da010c21185950b9a009c73c8045007a061c13885390b12039a036c0430baa009c0db40438846165401180b9076e0a541e883fd1bfa36dc7b9804300520e6478d801d073635340018091039205c414f8f76808702e41e8842307f2010c15c8a3e8087008c05c829507a20ff46fe8db7076e3dcc1f280291eee3c6c00e829f1a9a1a74001809103921ce435686af008601b40798131030a392a12bc3ff04ad0a5614a85cd084628fc1ef84df09b20fe41e9c0510936119a14ac4230b2a17344a88a3f07be0cdc26f825787f2014205cc0b9084617341ef84230b2a173412b839908a628fc26f80c70275095e21185950b9a127c24d8a3f057206ce22a81b28173108c05c8a3e830f165401e80630a72099205cc3d1084616542e683d309c602e4022803d027709c40b782570c5a0cfc3ed40b987a6138c211801d005217340118dfd1e360f8c79e83ed059e3cf43d88d4d01a216542bc828102760a14093818702620a5405c8e4a87db1e2c3a28fd30eba3dda1f1c3d107a60f662718507084617344ef816f010a115420343d387a2141c2ca84eb0ab214cc132803d080d0f4621185cd07bd0f262c487e2836f06dc74543c7853e1afa1dfc6551b290ef61de800d000634d21decd8d000e3432173c015001234da163c2c705cd061e78d8f3d1a9a3b947ba81c104121e0c0c343b78af60d7a1d4c4230a6628fa01ec3b70afe0ddc2e6842300790e9e1198fd7204d07de191831b067e0cec28b81f6869f0d9c368876f050a1d1c395828084930b74023412b869e13aa025c23f0492012c09581fa874b03dc305439f8aea15cc3158a630a7a095a1cbc6bf0f6e186a0efd0d303bd061e104818684e7070c13989fa8397072c1c8c09b0ec50e3e16c8349827a011a143c4690b0615f414082bf0691089e0e18015050e0a2c3bf82268703070c14f81b4809f0a64027429185220b6a180c46905060a0409683010f310df620a8a0d0c410dbe3d7908f06db122c26785e886d715d42b9824d03f217bc316436992ea217c3e041ef840e40dc36e81ee86c300548264359838200541a9c0010b86406c7e983530315) (ReplayFast.packedGroup 6 0xa0a109c29f0e21039601480e483a307441098046873308dc35d438d890203bc24d838c8727173c0bd438d83e2085c14c86f686e7119c3148398859b3c5c147c2391b4503961b980e501ae3c820b6c2e105ea05b43f38301051e25f4166437590c205b2072c02d01c90dce1e18da281cb1674072410b8aaa042a19fc00f0ab5086e0f8821a80a7014c1ba411d8ae6047205dc45301750ca61c2854a85db172c02542cb87ee0de213cc5c90651050635b814083ef00542a7411b82360ef20f0c5d102f9074e0f882ec808b0fdc022409587d60252072c0e500523cca0bdd0eb02f60c8c4ef40e581aa03920b6c2e121d607dc3f340c585c20bd487580c502c31c7409340e581ca00a42c88f211e2e04d41a08f3482270d0470d40e580523ccc0148ed5079e00a4072837302260bbc79a824101aa3c82089c0271ce23cdc3438df481cb00a40728409022611ac267905a822700a41c980e583d2044c072838d093e126c00e859102c1039606a8113093e126c00e83cf004e16440f4857d056a0f442e980510c8e0eec2dd85bf0d1605440f080cb067e09e40b687e708b20b3c1f280e5099e1c941ea82070f1234243e78d9882271644233846b0732130c27084db0225042e26d84690a22042a0b0c57d02c2190c1e8805082c316ec2df82cb03a607840b0862e87a3136c3f943cd8ee611741b243cb824609fa1e4c01500223922143c123008e1ae413f41e3850e21f40f143c38c0e1e341f586c910fa1f020f1c6c90f0a1e3480d86d503c50f067a685a51b4d0ee600680111af5025e826874909fe025a1dbc985025d0ed63dc85db03190db61b6875c80f7124c03d436d9faa13fa19cc3a3000e181c3738773091621740d94311a0f20db407742898022001c682426b88220bf204bc413012d08ce20a823b051108c62bd87ee837f09ac00040978466144c11886070672170c30f8711040a0c443de81bf207e297c04b807e8153007c054423184621b821d9cdef001e35a21d6cee7001e36521d5c1711a0e00146ba4055874601521d4c0111c7d0e9e00a835487230b3c82942b98e921ce411982b91f990e3e1d18055065d09ae7f1828504d50b460e1833884e309c414282d0871707043cd872084e30034103827103190e1600a800d1b490d4632f835086ff0934427437780ba1baa10ec1c304390576207815c83c7003410386f480bb01741bb8ea70b2e166475c83731d4603fc75b8ec901ce103c75883a103c6361a1bbc0ff01ce3ac41b98ea30386005410ec21d053a1b121b9c0ff1d810d3e24587ae860b00341824287802a081c1f5834e81ff1bac02e80ff050d0b5620782d4850f163c7648eb906e60a1c758421b85da41e4846821b057d0a1e207826108da0a1a025c1b700960a0210dc2ed20f203bc34f821a80930e8c27980490ee9068e83c81a301dd057682d845f127103fe2b9847d044a423c3d783c10b5203fc0ae43738b223ada16ac2d508da09821afc6f1073d0d7624c8974839f162424381cf06f20e6c1f28a2886af11fc23381a320dd0a562c480f080bb0a5402e43258022254a18fc3910e110c5e20782fd92720bde3db905a830b1edc1eb405d8dd63b2c758818500ba3a8c01282f7033211b40c28025002a3b047338eb7093221d2143c2d51b0d07c614c8481050d01763758eb105ee3a8c0c28eb903e23ad418b8ec307d200846f5805d0f0a3fcc39f82fc862f061400a8eb91d6a009417781991d8e11b4207830f88320e8c17ec01b1a6107c675c81f1026a3b1475b83e9004a399c24c875b004237b20f8ceb903e23ae400a8eb7004a0bbc7338ec9081e254a17bc02903090bce1d1835d09e50bc61d0837f08321de423687890f2a11a2173c3e707ad0b1e3db864e8293081c0a442b9859e3faa158c6cf06ad0a263ef8612830b0a540c2403b80760a2214ac0d50dd50a2623f906f08ce0a8424e84a109da15841d6850b06e61bb41e5403b807611fc83783ad08ce127c276427b8b0a283a073c47d0f5e423c073821a84e340c4813426188d2119c0d1c4cf09163ffa06bc0d70f5d0616758818508b61baa0c2c1851d423aec75c81a31d5627a41a18ec28347005475c8ea503463afc0e182411d86149c76386cf0fe1068e75c8ea5002a090476182ef03463b1c14e870a83470a0c16782ef0d063b1a0c2c1850dd63a8c4f48eb906863b120ccc4690542119a0c2ceb9030a3a9c75186eb1d5a068c75681991d6e3b042938ec9081e13ba0ccc015004e3b0429381991cce3b2439b838104661d1c13841999cce1b0476041859d72061475381990dd607c47514199853a3a8c756819905de3adc1308ec88333005401382ef1d921a5473341859d4e3ae47518199030a1bac0f8cead0347090476241999d723a8c13d81990dd609fc14282f11d5a090400e8d2e83330a7c0cc86eb004e090473241859d46068c1778ead1d9206146c341a384fe01b4141828505c60c8416790b9062e068c3bf8eb71d9219f47e841a3a06a1b5446b81a303e23ab213dcea3056a171c00a8283059e3ab43418ec8848308241f48015048109c636e81f084cb083c81b4261881e08cc39d4241856222041a7421d84fe0a147f341f9801a36120ccc0271cc502960fa80a50331072609182808097012c0fe41b7813a0b741c741b387460e1a0cfc46d2205026e04d9036831f)) (q (ReplayFast.packedGroup 6 0x11fc54c40f3809e0ea41ba82b90036228412280251e163c242e48223020e05c47708d971c7234f47368f0512a603cc1c0820d0c22230a15ccf091dc20ae476a43bb9c723a8c8298d968767105424743ab81aa0ea678586551df5017e1fe813100bd0e9e267908e86f3160c23b828d0d1a199a1a4c0eb06910cde1fe81e7044213ac19b8378872f0dd4777438d90fa414a1bac375028b195478540c794b2051441180c686eb0dd477f405f80be12d21bac38d06ea3bea1c6c0d51df50ae615c8e3887031d9c3a481aa85730ae43b38d9685ff1394234846b097611e409482fe86eb3ba40cb831a86db1724064825707bd0c6e1d082d085ff03241ee42d180021b9c7f981ac83eb003c44340838046020a0e8c1f5054e0742166c57702f502b605681c8855b080c6ec4231801e08c2147c00f078508c61f590070d91084e6f190531ae5025e71490531b05020e01680d5010638840418df30106025c004821301fe08c46fc85d1038e009c16e8de9051e1aa470b428f853e06841568380846300241018e1e8427020c0148df48107084c0418f0a8427020c04b823100123c241478213004e39b2147c083032d08c604180291da9065e774816d801e365a041c097010616440b685d1056905b604b8083004e05b40ca819706aa39d20cbc009032e3da41018fca832f08c4004819706da080c7e342318b9208c20cbc29f00120f9a0cac015032905b60b68029059905b600a802902d9020e04b800900520bfc00a8083051e17440e3817b03c2009c16782dd099e0b440cb861b07c5065e2e8817b002a3b1c75f823b065a154439981ff20361f640cb825b050a0d344fb42d19d4a186c737428f81060bfc014809706360a3c7e282ff002a0b4218dc08300523ce2041c2ff0052025c041802703c2133c0e382dd059e17440bd801500120c6c1e985d102f60c6c30d829f1d820974156c6f9050a07fc13f87d9055a0d3412d431b9ce2186c7534083812e00a417f808306360e9c01480271ce10c6e04b802905fe0a3e00a80091eba3d9c30f8f1681070a3c04142458e2a20bc122428f802a0a3c367875c851f005414740838012020a09cc4e502f9020e0688083002a3d747b38f1703860e0409c828504fe0a0418d85a3055a434c16189ed0cda27aa17fc2ff004e39fa17fc029012e065417f85d1038e05ec0f082cf099e186c75842ff9e863c841688f7c85131e0474b4273801a36f20cac00d1b7d025e04b8ef7032a025c7064195812e0654014828904e63dbc177859505fe0dce2e782b485ff00547a782b18f023e8a139cf6f002a3ca47ce8001209a406c39c8272851300a404b8195004e0a241778f71002a0ac41c982ff1d123e8c1b68f5085ff3c9c3c08f10856300542ca809700ba009c74482b11e550a26014809705123dc2158c607078e1dcc24583728513009c00a8e891e561b347cf419b8f023e820cac027012e06547798df11dea39ac0148ed1053e046c3884195812e00a40ca8e0b1f4a3ca41c5801d1aa5065604b8e0d0052025c7b88015012e3e9c74482131e55046e2eb8db5001a3b8a04bc0d5005a025c00e811a823305340ca81188227044c0cd427d84fe206c1404171875605c4144401384fa00540098e2284fb39a40088e2483370ea476b416d9d9a00346cc4135826a37bc0088dde826b00540098ddc8157154c05581f71af1044e00a80131c5d03fe1d980e5802a0bfa06bc1d50d71025e0168096818b13840624097812e37cc04b80ff01ae379c2518fdb099e1ebc700846708da21b46b840d7812e044c07f8e1501ae387407283cf01a20e341588df702da039c70083c31ae103fe04b80ff1bd2128c7ed87af099e380c233846d10da35ca07fc113012e03fc072411381ae03542c88097033604d40898e028337039470f82031bf1044e04b811281af025c6f985950336035c04b80e5004e149c13e8e190686380213ec0ff1bd1066e04b85950a4e15f406a819b1be6380c70d82411bf103fe14f904d1c2e1ce44fd409784fa039404b8f0b01fe0f6a0b6c1a102d903fe2ca852701ae0dd407f83971dce0ef4781439785a20e5a1bac02706ea0eec3038ee700863c0a1bace7d06823a5213ec09701ae025c13e80e506ea0f5473684a31fb6119c267846d1dd221b46cb43d5804e0f4e749861f1d350dd61e983d484fb03942ca8527004e035c1ba8027079e09f47368e7f06863a5a04bc0e5012e03541ec83551ed10f662c889e90c0e3e1c0218fc881ff3d041a08f60812f03941ec80d501fe025c78482031dc1025e072802707da39d404b8e9a87db0a7c1aa83e78e223d9a1ecc591056a173c06a83d88583086c846821701960b7c16043d98b22009c293837581ca0dd473a8e7f1d2e0ef601e804285230a4410d4375853e1c3c7a183411ec50a4683c81d3052224da07fc0270afa066c1ec859113d20f3c01380ff06ea086c73f8e291d2e0b4c0214375804e06841ba816c81ff15f40cd83cf004e164414f8323077a03fa1b9c0f506e50c8e0d082f505c243ac14287e7064640bc3e543e39d32187c74843db9f96187c7e243d99cda0f5614f87111e110f4e14f904d0e221ce44fd8fc2877b0f1c303848b0ee61c4407a83731f0909f614f827c87770f3c13e829d04fe0a147f381c31f890e5e7de8f5b04823dea13ec39300ba0e5c167828104fa) (ReplayFast.packedGroup 6 0x12644ba8008805300fc0144009807e00247cd403f883a00dc00a814f07e619547d48009806e0194110803f1c22002470380150126383c1d080550589024e2cb80778b9a0ad202ac903012500fe01b8065044200fc02a8597002a1e042938fb080ab0e2401b8065044201542e68597056a165c293835b05ed015601f822100ca00dc0048597002a1e042938f8a807f00dc0328221007e1bcc2e68597002a090c12381c5003607fc03e81bb037a01dc0c481d70e5e40d402a851f1aad01f612383af04861734151804706be0f9a01fc5cd001200547a38247004a03740e2811500363a0475981ff059e35440a6861b0f361f3c267872f210228fc1f0900b08120f9403e803f0f59088611080651c250b160128de484430e24032803704423ee400a81d91f6d09863bf833284430194014c0291f1901960a78221006e019413080150b2e0094293828884c309841f3406580ca0b12165c0251ce90b1601286d280cb053c1108037002a124c2e685970c0e1dfc25882c500ca006c21142c5856a3d72155c781066d098600a86070f021dfc258834a844310740a78037071200541304171804a34b20a7c0290675037612385cf13bd00de01b8f79060e00de01b801b084900de00d803700ce03747098389081a037401b814f02e21bcc11087811f6108861ae8f9a82e30fb401b414f858a384c01286df0c0e1dfc1ec8f9a806f03742068037081501360b88282806f037470980dd06ea1034026831f0b0a0dec11084b5086a053c16580370cba0aac747431f8b92109c7aa8d5b1f6a372c24c8207063e1bf47d644278b0a17241fe837b1eae088425a8435029e18040ff861c809b103406e83751f6e1bcc6af804d1f650dd606e840d06ea102e70983890c0e1dfc1ec8f9706663e621ecc41103263ee21bac0dd081a0a5c70985d111423ebc37581c7059e0dd41c4c0250dbd0dd6303861b0efe133c83d840903261d3c6ae42b7821a371a06ec01b01b908b620e822d06e1037620e840d01ba0adc03386f307da009432a819b08220e22172c2370a1e01fc0408615086e14b418c87bf02bd0ade06e865508163882130c49309fa098206ec40d01ba0b1432a80250836181c3bf8d67056e1d8c7e240dd881a03741ec86551c420fcc7d440dd881a03741ba42b789260ada06ec0dd0caa359c6ed8fc505ca3f22212c0071abe001c211c6551acd1086709841d8caa388219bc5271f1d0b1612385cf03fa0b740e283af13be0cdc11486f1058a10e40d8440d80520d1a06ec5d104860cdc06e82e10391102e13086f3046e04346ed4403860e3de2200c1ff0f950b9e1738d9686230c446bc43ff9c1a220c70d43fb8a4e37fa0d6c773074206b437343f788221b921f9c41120b6117c4ba43ef8b9204e206cc0d907cd0fb62c483e683b3126427e41b99c2e0bbc70d404d84121e840ec81b90e8600fc02641b9882a08dc0dc87a087d305bc7b143e78b2e42a21f1c57501e101961d181eb0cae01921edc6070efe193c1ed42b786f63a4469582b70e9d0f6e27e8fa487b3174445042e5800e083c17243d587d60fa46c94041808238d21e9c015001a35fa192cf671ed239141928e74878f010477643bf803e09621dec00d000e343a1ddc00d000e34421d8c40f0dc90c96207832480cf165c03343ab801a00446be438993de1b7a1c1c6551bb50e0632a82391bb50de60208f0886eb0dc40ae826086e319547d443378b0a0cda1a3cf8d067719547ca42ff8472373217bc4991ef237347d781911f65098632a8fca846b16242418370832f009412c40418c1201041d4816d81063bba057c589027d00d601a8221015d0586784804180820eac0cb413189c20582020c04102620ea4774826108da181c0b683b080833bdc02083a901e6078427284cf038e0b3c17f82348083010477b42a5867a0a92020c2f700810b460f084df09b20db41bc82ec80830ea409882ff00823b9c00b82d0808339b476a8499053e170c02080171a790b461688d3a85ff03cc1d481c7059e078426784e501d20eea17bc0211dee0ea407981e1038e139426782cf004a08d67518df30c3639b2098c23505ee04c41d442f79dee0ea40bf80f2846b08d418b83a8846b3bdc07983a906f60e5c12882ff03c2071c26782cf077505fe02f833b068d04c620783cf05ee08d2063c47f026241bc0bf84df018d0d1e1bd858908fa423c3d78131027e137c25584bf02390cee2c4847d211e1ebc09882cb09be127402842a5869a0a941e542fd889a016a04cc09920f50b9e0058e38858f174419d834704b60be211ac4fd1272103c6f8403d807a0b9c3bf82c6843f1dfc3c68773043d03ce0798f0881d3085c07780e9019503ce0798ee0820704ec23b8103093a068e34484cc82db0fac6cb40f382da0ea4079840f05fa068c055416d9dee03cc0cb816c839f053420a8237210e0e0a0b6c1cf075205b41ba84e508d6122c11a8df286eb3a8c6f9820b1cd908d61be82cf046a0a0a0e7c017039d0ae6234875f08d5073e0e7816d05710b461d182d0857339b469e83a30dce1264785425989ca11a423584bb095614dc12c419f88d6067c234416d839e05b415c419f8916067a15cc02504063b52111c48b09f9073e0798ee882e30b3c1c440f39e1203540798efb081e19540b881cf1c6d05c61df800b02b903ce0798ef6820f)))) (q (q (q (ReplayFast.packedGroup 6 0x9427e848b08d6133c30b8e88809b0024018802501aa39fa019c03100ba00c401480090066122c233846d082a013400a84190746006c0b8404d80620024019848b004a11ac26784671cea071c1678e671cfe11fc04b4033801200a40188033009a01760128e9a809b03043ba8ff305961054012804d003634b2026c1e109be005404181b300fa0bca019c031005200cc0128e7e806700240bf82ca80630174014800900ea028400a80310066122c24c846b099e013430b8fa4809b0024245846b09b61384233846d0052126400a80d1082a013420c82a7054603bc23b80ad07420e8c0ee8051062e3e741258d528067043c043803303c63762019c10f010e3e9a018c0a1002a01d402e8029001206840b383770c0e082c3c68033091612642358fa5099e00c2019c015209a1cbc2e187050c0e06b43b9814d01a2020c35f80db053a05d4157827f05060a141678fe311ae186c2208201040a133c27c846b08d20ae415d846d0a320d940d9839d039a1d040a381410066196c4ee40a1805200240508499069e3e1a050c05d00ea0024062810f0052021c05080d51f050286050800d01aa36ea050c35d1f4d021e20a82370182143c1be8779059e42043a38281010201fc3d08627050a0564102820705ae112413487590eae021c30180a1039618fa062c07500ba00a40048377018a122c24c846708d6133c06f8fa51f06185c23f80111cb9037e0a6823707320ada062c02900ea0ddc02e8009039e03547c2407580ba03440148009010601d41ad8259002a031424c8fcb04163b2a062c01503d213f4764808b8d7e0a7413f828300da0a1416782e31fce186c18e81bd099e034c0dd407580ba03440148009010601d4272846b08d20ae42b483dd091603dc094812f059e0df47c2407580ba00a400480750916126406f80c501163e0a06fc7af1d5d031624c820b001a376a03ac0751f0a022e02f808b001a001c00d8d1481171e047e34075882a08dc060877921021d1c50486271d8a017c7584065818a1c740a5812680bb002402e8065005201d400a83db091611ac26780de80eb022c245846b099e01d406fcfa9149a3f2a045c3db00eb00447d48fcb1f0e0d5c730405d80ca034401480090106017409c84e50ba211ac23485691eca122c23683dd082a0f940948f41002a0c3202ec0650052002402e848b08ce11ac23684cf00ea0054045833900363522045c1c7059e186c7638415061d01d6004805d091611ac267846700ca01d47558f4108fe36bc07c8e4280eb00a400481c7059e022c30d807481170034003801b1a2d0176004802900ca017400a808b09fa3d92045c0d1010607840e385d1099e137c167861b1d8e105437e8ebf0742098c20c807d87ca11b452c846707ea10d202ec02900ca01747b28415127200346d7405d801207840e384cf059e017403e861b001a001c00d8dbd00be358203eceaf00be3b0a02ec009005201d402e80d51b7901d60bf8eae80cb034401480090106126403283cf0822193c04587750ef63fcc383824500ea031c2f484cf08d211b403e81b3070e0e847ae832500c6352a03ec0d109321d6c1f2807d1ec63d0c0838324818f43ac06f85e880fb193c3bc878901060fdc2f484cf057203dc0ab8db080eb1264068808302ce0ddc0a68541138e26fc14e8675054209fc4e2865b08d10196004806500fa09140148f5100ea43ac17a82a7050a3e9c17083330eea406c0e49037047a100203ec029001201f406381390ba217247b140c7802a126406381e1038e133c167861b03b23b2203ec35b01a2020c12c8015093201f4063c4fd1ecd01f600a849903c2071c2e884cf059e186c37e8ec10322361a032c06500fa031c7b840ed859a09ea063c00900ca01f401484991f4616140788fa71ca6004427e407d8052002424c807d1f0a065427e407d80be3f1c1308dd5001a181a032c02900ca3e9c6e48415001a254a03ac0090106022c014816706ee05347d38499082a271c33d85bc80cb03440048065010604e427285d108d215a41ee81291e8501960148009093201946df805d1d610196032817f1d59019624c805d00ca020c6d880c70755019627e8dd880bb00342b88a150d7d00a6004802900ea01741a1859701060cda02ec0090052020c03e8009005201d402e80650f0101761e7808301da017406e8f4881db043c1e780831eda3d2420d80e680eb0024014808301da01d47c4410ba1a610f203ac075002a165c04182aa81db002401480831f12042c07680748217006c04183bc81db020c3c0807d9eda019c7c74075806e01562cb806900fa01d2014c055002a00a400480830786370a06fc4cf08d603b40ab405580120154014800901be020c7c88083021600346e0410b810629341d38f6c81bf0344004808301be042c7c98037046e020c0868dc282170b84875817b05ea042c0a781310259053e041814b07c63db206fc009010600a41e7808b02ce01740a6824501063e4c0418413138e037c0068dc281bf038438386790cf6037a014c00900520152049c2391b85015604180251d0900a600480831f1200a402a8065801a00fa02ac037010600fc103861d1f2500fe0418dc2806f020c7a44029810607840e385d102f6133c16780290c360034003801b1a1d00a60418eb6801300fc709803f1f720e240148037002a) (ReplayFast.packedGroup 6 0x31c02e80150702041c00a82fe820f041c0f18015062e181c0d68dd905de3742083c24103c6375206fc0df1a5101760638107021600b40d0805d0751042e01683a9005a05840fb82ef06363bfa083c0ff005a031c083802d052207dc1a08ef6820f3bc41478d9281b70e0c6e640c781b6031c01680291c060d5400881431c99031e06d804f005a00a40638355047235ca06dc0db0806036c0858106821b19546b381491bb5042e085804f0d4e00441c0410b809e0ee417f410781b603fe07c802d028903e60168efa800b34dc0028e3281b7035406d80dd01fd03961b684d904f1036e06d80e5019a03e206ec481053207c406580e9002e037207ccdbf060a3df206dc0f9005a068402e80da81ff00b406dc0ab01b503e6072802d0342017405580f9005a02ac10e8f7c81f30bbc3c08f8081e3173401940e5805a3ba206fc2ef1a4903760a8866681b7080c7c240d9805a0e5c00d80cd8afa025a063c3ab05cd0316208877f0f1a061432740bd801621a2056c90b02f101f603e83148153173c41f40a18266119c235846d099e02f436e9052812f173441f408b8f9a0b7c270812e810f003c0058e4681033e6c7d783a103e901fe1e686e680fb1a14810407794b21f5c22a862e80eb003c2a44067a0a2400c00783eb034a1b22032c0170151018e075862e80bb03a416040558106018a026c03d1da500260c08008807b008400640299be600a41d440338ac60e5a014c02902d900c676d82ef1db900a60b0802901060e5c2c783731dc100a6014816101060f1a014c00d01063bbc018858f005201dc77b403181060e5a014ced5082200f2006c0290012020c006801b82c20f1a006c01b009a003200dc067001b00340048df2801b00240068efb003600240b6401b80123ba4004801b004a39b200dc00902c200a40188075003601742e6806500aa3b7c74f86070b861dfc382803280bb017476c407582c2037477040318062006c03281e902c23bdc2e68ea30c0e170c3bf87051e1600ce2cb81930a82102414e828300da0c8413382e2803701942088607003600ca018c03100cb006c0664031803600c4208860700671dfc10f81931a7500c60b080d91ded00a60048efb001b0514004c009001a0194014803101ba37e40198e031c1a09040b78e1a806300240068065005200cc70180310077383470f82d51ae500ce041819680530034019800900ca003401d802900ea01f42cb80e50c0e1e041fd81ad037101f6706821b026a0c5c70f40758012020c00680651bf6020c70281e31ad900a6004803b00ca003401480751bf23834303807d1c0606b409b83c31add01f6303878d0ee60ffc7014075801a03fa01dc00d00ca03fc00480830076172470486fd1c060c6c70b403b8076003403280ff0f02386a01dc009001a019401480ff1bf2174437e86070efe00ec700831b1c2900ee0c986570932380c1318e16806700946f4403180120034014c0831c1100360198031004a01d403e8075001200c401d8033005205bc06c807f023600440068015062101fe06c807f03361e047bf81e31ba501fe1ae82b080eb0024018803b00cf0364012806701060f4484787af09c212ac2b3813b080a08d201dc033006200ec03a802500fb0f4c0b7828880eb0024018804d804a0fb4041804c807700240198031005200ec03e837702de01d424c808100fd01d603a81e90b2e1afc3c0904d053a1cbc13f828300da0a1416782e30bd6093c0dd81bd11ae36e203ec07d093202040b7807e81030054139407f8f023f2203ec16f00fa01fc00a81f880ff1e04762407d83d2022c03ac015000e006c6a7403b806600c4014800900ce00ec03a848b0932119c235847f099e01f40088e6080fb185c0cd407581ce006c12880750dce0e6c11240758022001c691403b87da00c2019c031004a00cc06e8e75006200cc06e800901b200a401d848b0932119c2358f4f08da133c20883d70f0a3fcc3d78f41002a0bc407e8f5b05de3d8201dc0310066037400480d9005200ec03a864f0bd21dd42678ff308d211b47a180151fc20fa203ac0310066037400480d91ea100ee1b78f50806700240188025006600ec73a805d8b2e009404182470b9e0174150846701ea2554299817280bb020c23582bd057100ee0198031004a015473a4033806200a4004805d06ee00ec245849908ce11ac07a84cf12aa14cc0b980331e9d00ee01d80751ea20e144ba40759ea225d42f48011099e41bc722403b8076065403a403b8b2e173c2bc857f00760eac03ac597048e042c35f8939053a1024141806d037606c416e818e80bb00c4014800907ce015402e807509161264233846b1d56133c1a8861a80eb00c4004805500ba022c756405d87ce162419440338822044482d4031804a01740048033006200a408780751d3601f4245846b099e08dc74481ed0cf23a7203ec237082a143c1be80c1059e1de414090810e8e1ee4142807f01021e843138615089209a4296831902be081c1728727039605da03ac08309ca11ac15c848b01ee04bc167837d1d350176012805c80cb0354004405d806200a4004803300ba01d42458e7508d61384233850505c243ac03282f480eb39d40638e8880bb04e42e882ca809b423c15087ae806700cc018805d004a08dc0868d82806700c402e8009005200c4019804d002a)) (q (ReplayFast.packedGroup 6 0xb844ef8215064e0eda01cc03900ff01fc082403980720d1c02c80390132026e0f081c7099e0b3c8298dc2813300e414b8eb681271a3c0904091886a0262029c61b20a608746c040398122071c16c810503aa00e416e85d102f6016401681610022014c7588227022a3b040498d3280a702440f084d9099e071c16c810503aa00e412982dd059e17440bd8059005a058400890531b7e089c08a809b1bb234646e880530afa159c14380a3025a00ec388867d09f9026e082802d02c201640088039038e0b3c04881e1099e414c6df8115044e0b640ea82dd1a2e373c049c0530afa159c143824b003202da048c03900b2024432a830701b611bc2a68fc8812317440bd802d02c21bac06d840301b23eca044c2d9038d014e0f084d9005a101c0488a590112024a01cc059007203547d9809b0ba20354082802d02c2083c0298d5f0ece0cba029c5890ba203540bd801700a60f9405e86ea8137035406d4039870617440bd8059038e0b3c0168161002219547659053099e117c01c40598216010602080d51cbe393472980831ca20b546be4041823a041408d802d0082174409481e109ca136426f812b1cb2397c691857d038e0b7416c812f054a040c6be80470122192c051812d007601641fc82150c0101660418e5103aa396c10783f100b211b4233866909160a1404d80c080b3105400a8059061904be0418e51020a38a413780171bc504ae0418e4f1cba00b402081e10252047469084e5002a04ac00c8e26825b08fc0648108825738ac0828543002e378208ec0d5005a01040418e510672393208dc11b005a0eac020411b8216041401680410386046c0d39045023904a606a8e4c8237397c082802d0082070c50a818b053a0a0c13f872d0cde046c11d8129051a378c0db8e5b0c6e169c33886a71ca904a6082802d008228540e1818b206a047606a80831c9a06b4728411b8386415c1964105805a00f402240978c0e028202dc5d100ca016a025c55f08ee012c09f809708ce0b2408e40ef810605f419a80ee814f161401a404b88ee199c25f8466806b0a5c2e8803507fa079c07885610a0a1a7c0868a4100950116022812c81430fac3c687730d9221f4053404582363c8402280a1020e38f40958da2814304a408d8f21025a005482680a11c7a06046d1810501ce0f940aa8297038e133c1c88ea6820b0414096c02d1da90416007810504723c5a082c35b001e04b41b383630746350423687511e66005c6fa80a11c7a04142be80a908ce088c79b412d8e621dca095c00f0ed63cac1f5835b014e0a3c08240a19e7219540838f2e80bb0dec02e400b8016028203bc5cf00ed01862e7806080e701cc01441299e4a020c022411b81aa01160228f2e822b17441c740898112146a088c005210503ee002859a819f0c4c78d82090baa060437f829b0902074c14c80fb019d0416797846f1e41013602680831d9d0026010800882033cac0638f4481ff031c7a440e79e2e046c76a40a58afa02a2043c03b0841015626481af054e029201dc0d501ce15f408080a900aa020c701803b1c11015608081e1099e071c16780e701fe01542e8845b0426021a07fc1051bea020c080802d0052382468e81c10672380c00387af02fe122c07f828503161cb47ee87c5044903fe17a818681cf020c07f810101ce382207fc0ff1bea0416006810103a2132207fc0831c12380c01680ff0051039e0bf85890f5e11f414a869b01ce0c2487582e108e1040608281011be90416016800c8203031c6fc40ff844e385a07ac31d04da096a05ac115027a092204ec4c30911018e204894301e9018609481fb03fa0864075405b82fa137c0e382d900d200bc2b3841f0256018422b845500b6027405b810500c5027616c810100c71f24031402f82fa00bc048809380d204ec411805a810f384c09c8dec80f3021c0db821900f20452043c7d9013a1a02040c2ef035a3c4a03fc0930102070400e807e8103007404184231abd01fe1a98011002a001c6a7804f1a45001601683a9000a01fc008821d010100162c780050caa3f1202ec02d00ba38ba03fc07f000a013c35340818b2e3ce432a8005822200b41d4858f000a08747d7400580fe013c01683b90052005c002407f8806163c0968faf00fe03fc0968595010e1bcc7c680b50b2a04b403f80ff1f1a070c2c7828b0102036a096c02d0caa04b400a83ac825b1954096802d1e1504b603f86550b1e08747e2412985b20b741a4407f8222165c1898111025a163c2cb86551e620e84094860700fd04b608885950b2e19547914129801e3682088c5971e5d02d600a83a10aee02d203bc7d90c5e09dc03b410d87c225741ef40f1882e0f82022c6551e7100d6022803481b30fc410780bc818f021c06380d9003a043206cc087003a021c06380d90106052406d40d981060eec11c8d10818f021c049c02d01060ea2043c05d068e031c02e8087002a024a043c0c700ba00b41ad8d8f020e021c06c83c31dd5017606380f102220172093cfaf019a3eda088c3610236036c1b0811b002a089c088411b8e921cbc0f74111855a03346e840f1805a01740788160820f423414c81d3090241e40f280ce80bb041c1b8810700ba031c0888015023608e46e2411b844e37241388fa705de3e7a088c0150561043e68982ef1a29042e3538e56820f) (ReplayFast.packedGroup 6 0x36b46bb840f009100ce0168009000203cc16a83eb02d6351a004c03f0012004a018c05500790026004808300aa3bba017c55907e9007e00f8028801b00b400680d5004a00bc79080d5005e00040638f42805f000400680250106116c01781010062031c020804c8063000401b402f800200bc7a88047005e000406a8107001a0094019805100ba0b4c02181ad006101460178107000239140ce80a11b61011e0178001001a009478b402f801a00940638f2b005e078c6d1402f818e00940008d8900ce039a006c00d018e0412006c02d00023b84016801b001a011400080d5020e00cc01780831e92011c0008f16808f00041138f5d1cea00041e8857d05de01441428303009619842368053037a011a029c28b036a03f414f8f6080a30b6c13f80d704f9011e177857d07a20c0c0258661017e0ba423b8643008d012e04186890cb6119c23484e10955011e028808b0245011606a80011e8500be0008f510036031c795401b805a00f2009c0831e49003601680d500260034022801b018e37d4795826b020e0a6a00dc0450026003406a8001020e00ec0198607005e3c34040801a805f000401740458002020c7a48013001a00ae06380448037000479583411e29004e06a800100260bbc01e801b00563d0c06380cf1e3900ae76680c71dad008600080831e5604040638ed90672350a00dc01305de006c236803d020e0ddc00080211e56031c72083c11db100860fb802100560d0400080971b5500ae06381e30482367a010c00107aa0d9c3b786771b2e38e477083311e09006e04181988027008408380d501560004023802b0096181c00d80131d99012e06a80ab0002031c2e186071fa6012c76b8f3f1e821b04739404b800206b41478da8808f00040418101007e0004041845b009a3c3c78c804183c6366a01fc001010603fa019c113018e0a6a015c00101063cac1cb80c71e76089c7a5401b851e06b46ce40139e1a08e46cc4001820a00b400d8033007e035408380010b9e02940158013016239ea015c02b006b007c01d40018002041c06a803f006a006c0208011008d00ae0158001006a012c00d402b807e0354015403f820a00d400d833900ae089c00a803300020b4c18b8341018a00ec029801f007d015e08280350036089c0838059014a3962025c19d018900fe06f8d26806b000404180d51eda0a3c6e1403380660414068801b00020f3c0168083006a041c02c85c30d9603841a98fd30cee1a140258377033211b423b803f00164084099848b09560a140c1806b01ee14dc13f8281011e0a7416781a9023208ac046803a8097006c019810501a20c8a01fc033006a00fc06a8001010636cc18b8dba808f0c5c7c24035807e0354019801b006a02947be403f80660414068801b00020f3c01f8227009618242e783930c0e0d0419c904d00c60314050872f00760934529837f05f20b741d281ff011a063400b8275050a011c13f82c30696043c061404b8096014e000803f0066181c0628038809700fc019801b00020ce418b8d64807f0004147803e806b0874082403381aa006c00880150057041c726401b805a020c00d802d01063bbc06a802d005209341c98a5301ba02ac01580350c5e00cc195403594a60b742e7824d05f20dfc01682770452011c1e5836b0be61ae2019c62f0a72236a015c001079e018a000c0010ba205f426c84df038e022416e87c90066009c01582a500c2011c07587d900ee09dc0b2839f009500ae082802700ca0684041805b005500ce06580e9104603ba000c035005a020c00081610b9e00ca000c1071ca6035408280351ee23ea411383391f3e35542be80a91b923e9c0008e8904de00e600b803a8003035408280351ee20ce46aa82271f3e041c1e4802d054a014c1bb8133062a0b4c00086850efe1ba4005833f09163e8c060803880a7040c17082f521d6007c1e8830105260aa427083b702460144071824a80730bb401d403581063e2408385d102f6020c75b80831ca2020c04d402f818e09ac7a84027805a0de401c802705a2008e0178039004e01e41a2834d067a041401185d10342160c0bd89e9051a0f2c14380350b360b0c34f822f01e2122404e8153012500d61a2834d015a4342017c03900be029a013c10503420b1c01c85d10132009c0e382dd005e01a408680350b0608542fd8286806b009c0178105034200e44f480fb0ba20264034810d0122155c05c83e50b0600d40e3805300b200443ec85ff045603d4051829d04fe196405a805702420e6c05b84cf20f610243d6904d11ca1ce473b87a51ed502de01387d90456028c14e802f0132174401c8069012202d40868557017209fc02b81c7059e016400886eb0842186c36f40b58a7e0492051c027005e041402c816301b501a62b083f901e100be0e3803913d2160c029810503420b1c2e880d504a6166c017802b054a02d40f9860104ae208c09d849d08ee068a017c5d1005e00e400c856707f2296403480b708a20bf2029c05307f2047a029c5d1020a0684086815b0bea19243ec868105ba096a013c0a30d020b3c01c8083013201642e886a913d2009c1ca907b099e108437581050022014a051c039020a020c04c81a1058e174410a80a3016a0cf42c182870d3e045c07840a38072085408281a12172096a04cc10503420b1c01c85d1148e))) (q (q (ReplayFast.packedGroup 5 0xb400b80290ba200740078777003e3a3c7098543024d007e0008017084219542e88105005a01cc8268729003e02947e2401f8002041401680730046007410b8019001e0a74388807b1d350036211800c8037006c016801f0289006e00d801f86b2041200dc00101f1004e00086f2800b00040278027000a02ba007c33b00023e32006c0011abd002e005800d0002005c6ae400d802e108a005c0010caa005c6af400980ca009a000c00901aa000408280c7001a3d0c6d8800b1ec5003600d800101063d2406380128017007c23680950042002c0008031001a007c00783f108da0d9c3b68fdd00420d6c0198001019a3d9c066846b091615f423d84770012000404180c1007603241ee80d301760bec20384570cb6156401783bf004a0a040b48108801b003c1f8801f08da0d9c3b787890042000401583cf0d920ec4267846b091600341318f58805700840008f5d0042002c0008191091600c4235401f8042002c00f8469099e08c401a401f803e1a4c1d0839b00420fc400080370bc6083c12a802b079e00e40168eda807300240008039001a174a01cc001007900ae1f88693006e177c31a85e3041e11a40058001005600e401ec5790b1e00b40794039801600ac00482bf0aee16ec32c8280806f11a4267800b0f6a400c364803508d1007e010801f2006002c23484cf0d9200d600080319d5a00042728f50803f00841d080011eba11a4233852f0e5e020c2be86610cd212fc14284ab04ca00b400f402b80023d2c2728ea880430fc4005800f041a153401080710d5e1ed40ed84fb0e9206ac2d9830b05d61a62010c00f0042076c82687b4804301d410887e50c061b6c1f881eb001e0e741d0802110ce01ba010d04f041a06ac12f809f209a1e843da89730bc1002e00d802b005a0004770800b07e2003c000820f017a06fc722400b801200047b14009803600ac004800100623c5a004c00b0b3a00b40048001010603541cb82271e85002e00080211eba0a74016800900020bbc07980d5020e3d9c01c80351ea200dc2368477001500e600480011b620b547a1400b805a000419485c907de36c47a18e451d5a0c5434287110f82002c01d83e5010a039201bc00105de3d9c14e800908ce122c0598038806b00240008d4b01aa0ce47a1402180023d7401080011b620a0c167827f050a00040838ead1c8a0e3403e4021806e0a0c16f806d04fe0a14177804507de041c01081df005a002400080f3002a0f441e58649006a0e6c09d83c50566067a01ac57b001216fc09085770cb2012c2fe83e506d200d201bc3ef006700047a84021805a0684010802d0012000407980331a16) (ReplayFast.packedGroup 3 0x4082802d0052013c2c4801500b2004400282cd01da0bd48758285053a09740438fb71f363ecc7d784150476408c11987370e5a1e1c1da4007805a00a420e804f00b2004400783f3009e003c02c80110c0e1dfc7d383b31f51000e009800b001a013c0078589002a000c0078009005a058400380011b9237340ae8dd880070414016801502c207040018352802b0004088400d8002100c009802d0036003400e8015002e00a200ec00d003e0074007401f803e002c00080211f36384c0008dcd07d61792010c02d0caa08b41bb83931f5205747e5401f801a00b400b8029002a003400085d102f61bac0008019020a)) (q (ReplayFast.packedGroup 1 0x162400a80590022001c0048377033a1ef400580011c25002e000904d0e72002c20a823b0a86408c27e8615071619fc6ae80191d19002e0008fb68013) (ReplayFast.packedGroup 0 0x414063807f00260414016800f000600a4006804f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29677 : (runProg 6 (evenMask 217) (s29677,get4 s29677 0) p29677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h67 h70 h73 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s29677 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4737,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1096,Z5381,Z1096,Z1096⟩,⟨Z1971,(R (R Z6290 u61 61) u125 125),Z1971,Z1971⟩,⟨Z2783,(R Z7135 u123 123),Z2783,Z2783⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4880,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5603,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u122 Z2172 122),(R Z6486 u123 123),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R Z3074 u58 58),Z7363,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z599,Z5071,Z599,Z599⟩,⟨(R u96 Z1557 96),Z5832,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6710 u61 61) u123 123) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3412,Z7557,Z3412,Z3412⟩⟩,⟨⟨Z883,Z5229,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6076 u70 70),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),(R Z6926 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3656,(R (R Z7762 u61 61) u125 125),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4762,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1143,Z5425,Z1143,Z1143⟩,⟨Z2007,(R (R Z6348 u61 61) u125 125),Z2007,Z2007⟩,⟨Z2828,(R (R (R Z7172 u61 61) u123 123) u125 125),Z2828,Z2828⟩⟩,⟨⟨Z379,Z4926,Z379,Z379⟩,⟨(R Z1383 u25 25),Z5696,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2228,Z6570,Z2228,Z2228⟩,⟨(R Z3208 u125 125),(R Z7409 u123 123),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z647,Z5122,Z647,Z647⟩,⟨(R u96 Z1602 96),(R Z5879 u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),(R Z6762 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3456,(R (R Z7596 u61 61) u125 125),Z3456,Z3456⟩⟩,⟨⟨Z936,Z5260,Z936,Z936⟩,⟨Z1821,Z6122,Z1821,Z1821⟩,⟨Z2646,(R (R Z6969 u70 70) u123 123),Z2646,Z2646⟩,⟨Z3756,(R Z7810 u123 123),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z161,Z4783,Z161,Z161⟩,⟨Z1178,Z5487,Z1178,Z1178⟩,⟨(R u48 Z2044 48),(R Z6396 u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2867,Z7230,Z2867,Z2867⟩⟩,⟨⟨Z498,Z4961,Z498,Z498⟩,⟨(R u96 Z1445 96),Z5746,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z6612,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7478 u61 61) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z695,Z5160,Z695,Z695⟩,⟨(R u96 Z1646 96),Z5990,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R (R Z6817 u61 61) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3514,(R Z7650 u123 123),Z3514,Z3514⟩⟩,⟨⟨Z992,Z5287,Z992,Z992⟩,⟨Z1856,Z6176,Z1856,Z1856⟩,⟨Z2678,(R (R Z7007 u70 70) u123 123),Z2678,Z2678⟩,⟨Z3827,(R Z7838 u123 123),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z261,Z4825,Z261,Z261⟩,⟨(R u32 Z1215 32),Z5551,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6436,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R (R (R Z7292 u61 61) u123 123) u125 125),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R u67 Z543 67),Z5046,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u89 Z1509 89),Z5792,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2334,Z6656,Z2334,Z2334⟩,⟨Z3341,(R (R Z7511 u61 61) u125 125),Z3341,Z3341⟩⟩,⟨⟨Z748,Z5198,Z748,Z748⟩,⟨(R Z1734 u33 33),(R Z6032 u70 70),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2478 112),(R Z6876 u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3616,(R Z7680 u123 123),Z3616,Z3616⟩⟩,⟨⟨Z1036,Z5318,Z1036,Z1036⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6226 u123 123),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7051 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4743,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,Z5391,Z1102,Z1102⟩,⟨Z1977,Z6302,Z1977,Z1977⟩,⟨Z2787,(R (R Z7144 u61 61) u125 125),Z2787,Z2787⟩⟩,⟨⟨Z336,Z4903,Z336,Z336⟩,⟨(R Z1333 u58 58),Z5666,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2184,Z6534,Z2184,Z2184⟩,⟨(R u122 Z3092 122),(R (R Z7376 u61 61) u125 125),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z614,Z5091,Z614,Z614⟩,⟨(R u96 Z1561 96),Z5837,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z6718 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3430,(R (R Z7563 u61 61) u125 125),Z3430,Z3430⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5233,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u67 Z1798 67),(R Z6086 u70 70),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6946 u70 70),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3665,(R (R Z7775 u61 61) u125 125),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4770,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R Z1147 u70 70),Z5453,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2018,Z6356,Z2018,Z2018⟩,⟨Z2834,(R (R Z7187 u61 61) u125 125),Z2834,Z2834⟩⟩,⟨⟨(R Z405 u70 70),Z4931,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u89 Z1398 89),Z5706,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2238 u123 123),Z6578,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3258 u123 123) u125 125),Z7428,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5138,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5938,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),Z6775,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,(R Z7610 u123 123),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5264,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z6140,Z1828,Z1828⟩,⟨Z2662,(R Z6976 u70 70),Z2662,Z2662⟩,⟨Z3761,(R (R (R Z7817 u61 61) u123 123) u125 125),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4796,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1188,Z5508,Z1188,Z1188⟩,⟨(R u48 Z2050 48),Z6404,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2879,Z7249,Z2879,Z2879⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4992,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1452 96),Z5762,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R Z6624 u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3320,(R (R Z7485 u61 61) u125 125),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u70 70),Z5178,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1650 96),Z5998,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R Z6827 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3524,(R (R Z7659 u61 61) u125 125),Z3524,Z3524⟩⟩,⟨⟨Z999,Z5293,Z999,Z999⟩,⟨Z1866,Z6186,Z1866,Z1866⟩,⟨(R u113 Z2713 113),(R (R (R Z7015 u61 61) u70 70) u125 125),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3831,(R (R (R Z7848 u61 61) u123 123) u125 125),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z267,Z4848,Z267,Z267⟩,⟨(R u32 Z1221 32),Z5562,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6448 u61 61) u125 125),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7310,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z548,Z5058,Z548,Z548⟩,⟨(R u32 Z1522 32),Z5811,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2343,(R Z6668 u123 123),Z2343,Z2343⟩,⟨Z3372,(R (R Z7530 u61 61) u125 125),Z3372,Z3372⟩⟩,⟨⟨Z773,Z5205,Z773,Z773⟩,⟨Z1749,(R Z6040 u70 70),Z1749,Z1749⟩,⟨(R u112 Z2482 112),(R Z6887 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3620,(R (R (R Z7687 u61 61) u123 123) u125 125),Z3620,Z3620⟩⟩,⟨⟨Z1042,Z5336,Z1042,Z1042⟩,⟨Z1930,Z6240,Z1930,Z1930⟩,⟨Z2769,(R (R Z7067 u61 61) u125 125),Z2769,Z2769⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4749,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,Z5404,Z1121,Z1121⟩,⟨Z1990,Z6318,Z1990,Z1990⟩,⟨Z2807,(R Z7156 u123 123),Z2807,Z2807⟩⟩,⟨⟨Z354,Z4907,Z354,Z354⟩,⟨(R u89 Z1339 89),Z5679,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2203,Z6548,Z2203,Z2203⟩,⟨(R Z3103 u123 123),(R Z7386 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z621,Z5097,Z621,Z621⟩,⟨(R u32 Z1578 32),Z5857,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),(R Z6724 u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3436,Z7570,Z3436,Z3436⟩⟩,⟨⟨Z922,Z5242,Z922,Z922⟩,⟨Z1808,Z6102,Z1808,Z1808⟩,⟨(R u113 Z2604 113),(R Z6951 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3675,(R Z7792 u123 123),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z153,Z4774,Z153,Z153⟩,⟨Z1160,Z5473,Z1160,Z1160⟩,⟨Z2026,Z6370,Z2026,Z2026⟩,⟨Z2838,Z7205,Z2838,Z2838⟩⟩,⟨⟨Z472,Z4937,Z472,Z472⟩,⟨(R u32 Z1420 32),Z5720,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),Z6586,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,(R (R Z7452 u61 61) u125 125),Z3264,Z3264⟩⟩,⟨⟨Z671,Z5143,Z671,Z671⟩,⟨(R u32 Z1632 32),Z5958,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),(R Z6791 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3496,(R Z7621 u123 123),Z3496,Z3496⟩⟩,⟨⟨Z971,Z5269,Z971,Z971⟩,⟨Z1844,Z6148,Z1844,Z1844⟩,⟨Z2670,(R (R (R Z6981 u61 61) u70 70) u125 125),Z2670,Z2670⟩,⟨Z3794,(R Z7825 u123 123),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4805,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1193,Z5529,Z1193,Z1193⟩,⟨(R u112 Z2065 112),Z6416,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,(R (R Z7264 u61 61) u125 125),Z2891,Z2891⟩⟩,⟨⟨Z512,Z4999,Z512,Z512⟩,⟨Z1474,Z5775,Z1474,Z1474⟩,⟨Z2302,Z6632,Z2302,Z2302⟩,⟨Z3326,Z7493,Z3326,Z3326⟩⟩,⟨⟨Z737,Z5186,Z737,Z737⟩,⟨(R u96 Z1654 96),Z6008,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2468 48),Z6849,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3566,(R (R Z7666 u61 61) u125 125),Z3566,Z3566⟩⟩,⟨⟨Z1016,Z5303,Z1016,Z1016⟩,⟨(R (R Z1893 u5 5) u33 33),Z6200,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2726 113),(R (R (R Z7026 u61 61) u70 70) u125 125),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4860,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1236 96),Z5573,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2159 u58 58),Z6462,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3003 57),(R (R Z7331 u61 61) u125 125),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z561 u73 73),Z5063,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1533 32),Z5815,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2347 u125 125),Z6676,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7541,Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5214,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1759 u97 97),(R Z6050 u70 70),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2487 112),(R (R Z6899 u70 70) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3639,(R (R Z7747 u61 61) u125 125),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5357,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1943,Z6262,Z1943,Z1943⟩,⟨Z2774,Z7087,Z2774,Z2774⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4754,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1130,Z5416,Z1130,Z1130⟩,⟨Z1999,Z6328,Z1999,Z1999⟩,⟨Z2821,(R Z7165 u123 123),Z2821,Z2821⟩⟩,⟨⟨Z365,Z4916,Z365,Z365⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5692,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2209,(R Z6562 u123 123),Z2209,Z2209⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z7393 u123 123),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5107,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5865,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,(R (R (R Z6730 u61 61) u70 70) u125 125),Z2401,Z2401⟩,⟨Z3445,Z7588,Z3445,Z3445⟩⟩,⟨⟨(R Z931 u81 81),Z5255,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1812 u97 97),Z6110,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2617 113),(R Z6961 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3708,(R Z7801 u123 123),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z157,Z4779,Z157,Z157⟩,⟨Z1165,Z5480,Z1165,Z1165⟩,⟨(R u48 Z2035 48),Z6380,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2843,(R (R Z7214 u61 61) u125 125),Z2843,Z2843⟩⟩,⟨⟨(R Z480 u9 9),Z4947,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1431 32),Z5733,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),(R (R Z6600 u61 61) u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7467 u61 61) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z679,Z5147,Z679,Z679⟩,⟨(R u32 Z1642 32),Z5970,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),Z6802,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3505,(R (R (R Z7632 u61 61) u123 123) u125 125),Z3505,Z3505⟩⟩,⟨⟨(R u67 Z981 67),Z5279,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨Z1848,(R Z6162 u123 123),Z1848,Z1848⟩,⟨Z2674,(R Z6996 u70 70),Z2674,Z2674⟩,⟨Z3821,(R (R (R Z7832 u61 61) u123 123) u125 125),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z187,Z4818,Z187,Z187⟩,⟨Z1198,Z5545,Z1198,Z1198⟩,⟨Z2079,Z6426,Z2079,Z2079⟩,⟨(R u122 Z2985 122),(R (R Z7282 u61 61) u125 125),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z531,Z5023,Z531,Z531⟩,⟨(R u89 Z1497 89),Z5785,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2326,(R Z6646 u123 123),Z2326,Z2326⟩,⟨Z3333,Z7504,Z3333,Z3333⟩⟩,⟨⟨Z741,Z5193,Z741,Z741⟩,⟨(R u96 Z1658 96),Z6016,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z6864,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3595,Z7674,Z3595,Z3595⟩⟩,⟨⟨Z1025,Z5307,Z1025,Z1025⟩,⟨Z1899,Z6210,Z1899,Z1899⟩,⟨Z2749,(R (R (R Z7033 u61 61) u70 70) u125 125),Z2749,Z2749⟩,Z3866⟩⟩,⟨⟨⟨Z310,Z4870,Z310,Z310⟩,⟨(R u96 Z1244 96),Z5584,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2167,Z6472,Z2167,Z2167⟩,⟨(R u57 Z3011 57),Z7355,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z588,Z5067,Z588,Z588⟩,⟨(R u96 Z1547 96),Z5825,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),(R Z6694 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,Z7546,Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5223,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6064 u70 70),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z6907 u70 70),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3645,(R (R Z7753 u61 61) u125 125),Z3645,Z3645⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5368,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1953,Z6276,Z1953,Z1953⟩,⟨Z2779,(R (R Z7117 u61 61) u125 125),Z2779,Z2779⟩,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,Z5386,Z1098,Z1098⟩,⟨(R Z1972 u70 70),(R (R Z6292 u61 61) u125 125),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2784,(R (R Z7136 u61 61) u125 125),Z2784,Z2784⟩⟩,⟨⟨(R u67 Z332 67),Z4882,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5621,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u122 Z2176 122),(R Z6488 u123 123),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3075 u58 58),(R Z7368 u123 123),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z600,Z5072,Z600,Z600⟩,⟨(R u96 Z1558 96),Z5833,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z6712 u61 61) u123 123) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3417,(R Z7559 u123 123),Z3417,Z3417⟩⟩,⟨⟨Z894,Z5230,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6078 u70 70),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R (R Z6931 u61 61) u70 70) u125 125),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3658,(R Z7764 u123 123),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4763,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z1144 u70 70),Z5427,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2015,Z6350,Z2015,Z2015⟩,⟨Z2830,Z7174,Z2830,Z2830⟩⟩,⟨⟨Z398,Z4927,Z398,Z398⟩,⟨(R u89 Z1388 89),Z5697,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2230,Z6572,Z2230,Z2230⟩,⟨Z3228,(R (R Z7410 u61 61) u125 125),Z3228,Z3228⟩⟩,⟨⟨Z654,Z5132,Z654,Z654⟩,⟨(R u96 Z1603 96),Z5883,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),(R (R Z6763 u61 61) u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3460,(R Z7603 u123 123),Z3460,Z3460⟩⟩,⟨⟨Z941,Z5261,Z941,Z941⟩,⟨Z1822,Z6130,Z1822,Z1822⟩,⟨Z2647,(R (R (R Z6970 u61 61) u70 70) u125 125),Z2647,Z2647⟩,⟨Z3758,(R (R Z7811 u61 61) u125 125),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4789,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1185,Z5494,Z1185,Z1185⟩,⟨(R u48 Z2045 48),(R (R Z6398 u61 61) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2872,(R Z7236 u123 123),Z2872,Z2872⟩⟩,⟨⟨Z501,Z4965,Z501,Z501⟩,⟨(R u96 Z1446 96),Z5749,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),Z6614,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,(R Z7481 u123 123),Z3317,Z3317⟩⟩,⟨⟨Z697,Z5164,Z697,Z697⟩,⟨(R u96 Z1647 96),Z5992,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),Z6821,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3517,(R (R Z7651 u61 61) u125 125),Z3517,Z3517⟩⟩,⟨⟨Z993,Z5288,Z993,Z993⟩,⟨Z1860,Z6178,Z1860,Z1860⟩,⟨Z2679,(R (R (R Z7008 u61 61) u70 70) u125 125),Z2679,Z2679⟩,⟨Z3828,(R (R Z7839 u61 61) u125 125),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z262,Z4839,Z262,Z262⟩,⟨(R u32 Z1216 32),Z5555,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,(R Z6442 u123 123),Z2110,Z2110⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7295,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z544,Z5053,Z544,Z544⟩,⟨(R Z1516 u125 125),Z5794,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2336,Z6658,Z2336,Z2336⟩,⟨Z3351,Z7523,Z3351,Z3351⟩⟩,⟨⟨Z749,Z5202,Z749,Z749⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6034 u70 70),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6879 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3617,(R (R Z7681 u61 61) u125 125),Z3617,Z3617⟩⟩,⟨⟨Z1037,Z5330,Z1037,Z1037⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6228 u123 123),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7052 u61 61) u125 125),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z5393,Z1103,Z1103⟩,⟨Z1984,Z6310,Z1984,Z1984⟩,⟨Z2795,(R Z7150 u123 123),Z2795,Z2795⟩⟩,⟨⟨(R u67 Z345 67),Z4904,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u89 Z1335 89),Z5668,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨(R u122 Z3093 122),Z7378,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z616,Z5092,Z616,Z616⟩,⟨(R u32 Z1574 32),Z5849,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),(R Z6719 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3432,(R (R (R Z7566 u61 61) u123 123) u125 125),Z3432,Z3432⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5234,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1799,(R (R Z6094 u70 70) u123 123),Z1799,Z1799⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6947 u70 70),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3668,Z7777,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4771,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1148,Z5455,Z1148,Z1148⟩,⟨Z2019,Z6362,Z2019,Z2019⟩,⟨Z2835,(R Z7200 u123 123),Z2835,Z2835⟩⟩,⟨⟨Z459,Z4932,Z459,Z459⟩,⟨(R u89 Z1400 89),Z5707,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2240 u123 123),Z6580,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7432 u123 123),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R Z667 u73 73),Z5139,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1608 96),(R (R Z5951 u61 61) u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R Z6777 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3488,(R (R Z7611 u61 61) u125 125),Z3488,Z3488⟩⟩,⟨⟨Z967,Z5265,Z967,Z967⟩,⟨Z1834,Z6142,Z1834,Z1834⟩,⟨Z2663,(R Z6977 u70 70),Z2663,Z2663⟩,⟨Z3762,Z7818,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4799,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1189,Z5522,Z1189,Z1189⟩,⟨(R u112 Z2058 112),Z6410,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2885,Z7250,Z2885,Z2885⟩⟩,⟨⟨(R Z508 u73 73),Z4993,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1457 96),Z5764,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R (R Z6626 u61 61) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3321,(R (R (R Z7488 u61 61) u123 123) u125 125),Z3321,Z3321⟩⟩,⟨⟨(R Z723 u70 70),Z5183,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1651 96),Z6002,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R (R Z6828 u61 61) u125 125),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3525,Z7661,Z3525,Z3525⟩⟩,⟨⟨Z1005,Z5298,Z1005,Z1005⟩,⟨Z1869,Z6194,Z1869,Z1869⟩,⟨(R u113 Z2714 113),(R Z7018 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3854,(R (R (R Z7851 u61 61) u123 123) u125 125),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4853,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1229 96),Z5563,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6454,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u122 Z2998 122),Z7312,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u67 Z555 67),Z5059,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1523 32),Z5812,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2344 u125 125),(R (R Z6670 u61 61) u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3375,Z7531,Z3375,Z3375⟩⟩,⟨⟨Z774,Z5207,Z774,Z774⟩,⟨Z1750,(R Z6042 u70 70),Z1750,Z1750⟩,⟨(R u112 Z2483 112),(R Z6891 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3632,(R Z7739 u123 123),Z3632,Z3632⟩⟩,⟨⟨Z1044,Z5337,Z1044,Z1044⟩,⟨Z1931,Z6246,Z1931,Z1931⟩,⟨Z2770,(R Z7080 u123 123),Z2770,Z2770⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1122,Z5405,Z1122,Z1122⟩,⟨Z1993,Z6322,Z1993,Z1993⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7157 u61 61) u125 125),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z357,Z4910,Z357,Z357⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5681,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2204,Z6550,Z2204,Z2204⟩,⟨Z3158,(R (R Z7387 u61 61) u125 125),Z3158,Z3158⟩⟩,⟨⟨Z622,Z5100,Z622,Z622⟩,⟨(R u32 Z1579 32),Z5859,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),(R Z6725 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3437,Z7572,Z3437,Z3437⟩⟩,⟨⟨Z924,Z5248,Z924,Z924⟩,⟨(R u67 Z1809 67),Z6104,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2605 113),(R Z6954 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3677,(R (R Z7793 u61 61) u125 125),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z154,Z4775,Z154,Z154⟩,⟨Z1161,Z5476,Z1161,Z1161⟩,⟨Z2027,Z6374,Z2027,Z2027⟩,⟨Z2839,Z7208,Z2839,Z2839⟩⟩,⟨⟨Z473,Z4938,Z473,Z473⟩,⟨(R u32 Z1425 32),Z5724,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z6588,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7454,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z676,Z5144,Z676,Z676⟩,⟨(R u32 Z1633 32),Z5960,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),(R (R Z6792 u61 61) u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3498,(R (R Z7622 u61 61) u125 125),Z3498,Z3498⟩⟩,⟨⟨(R u67 Z972 67),Z5271,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1845,Z6150,Z1845,Z1845⟩,⟨Z2671,(R Z6992 u70 70),Z2671,Z2671⟩,⟨Z3813,(R (R Z7826 u61 61) u125 125),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z184,Z4807,Z184,Z184⟩,⟨Z1195,Z5531,Z1195,Z1195⟩,⟨(R u112 Z2067 112),Z6418,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2892,(R (R Z7271 u61 61) u125 125),Z2892,Z2892⟩⟩,⟨⟨Z518,Z5001,Z518,Z518⟩,⟨Z1480,Z5776,Z1480,Z1480⟩,⟨Z2304,Z6636,Z2304,Z2304⟩,⟨Z3327,Z7494,Z3327,Z3327⟩⟩,⟨⟨Z738,Z5189,Z738,Z738⟩,⟨(R u96 Z1655 96),Z6010,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),(R Z6861 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3579,Z7667,Z3579,Z3579⟩⟩,⟨⟨Z1018,Z5304,Z1018,Z1018⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6202,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2731 u125 125),(R (R Z7029 u70 70) u123 123),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3862⟩⟩,⟨⟨⟨Z300,Z4862,Z300,Z300⟩,⟨(R u96 Z1238 96),Z5574,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2162 u58 58),Z6466,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3005,Z7333,Z3005,Z3005⟩⟩,⟨⟨Z567,Z5064,Z567,Z567⟩,⟨(R u32 Z1534 32),Z5816,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),(R Z6684 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,Z7542,Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5217,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6054 u70 70),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2506 113),(R (R (R Z6900 u61 61) u70 70) u125 125),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3641,Z7748,Z3641,Z3641⟩⟩,⟨⟨Z1070,Z5359,Z1070,Z1070⟩,⟨Z1948,Z6266,Z1948,Z1948⟩,⟨Z2775,(R (R Z7094 u61 61) u125 125),Z2775,Z2775⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4757,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1134,Z5417,Z1134,Z1134⟩,⟨Z2002,Z6334,Z2002,Z2002⟩,⟨Z2822,(R (R Z7166 u61 61) u125 125),Z2822,Z2822⟩⟩,⟨⟨Z366,Z4921,Z366,Z366⟩,⟨(R u122 Z1353 122),Z5693,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2217,(R Z6564 u123 123),Z2217,Z2217⟩,⟨(R Z3182 u61 61),(R (R Z7394 u61 61) u125 125),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5109,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5870,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z6741,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3446,Z7590,Z3446,Z3446⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5257,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1818,Z6114,Z1818,Z1818⟩,⟨(R Z2626 u123 123),(R Z6962 u70 70),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3710,(R (R Z7802 u61 61) u125 125),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,Z4780,Z158,Z158⟩,⟨Z1167,Z5482,Z1167,Z1167⟩,⟨(R u48 Z2038 48),Z6384,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2864,Z7217,Z2864,Z2864⟩⟩,⟨⟨(R Z481 u9 9),Z4952,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1432 32),Z5743,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z6602,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7472 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z680,Z5148,Z680,Z680⟩,⟨(R u96 Z1643 96),Z5974,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),(R Z6804 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3506,Z7644,Z3506,Z3506⟩⟩,⟨⟨(R Z984 u81 81),Z5280,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1850,(R Z6164 u123 123),Z1850,Z1850⟩,⟨Z2675,(R Z6997 u70 70),Z2675,Z2675⟩,⟨Z3823,Z7833,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4820,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1199,Z5547,Z1199,Z1199⟩,⟨Z2083,Z6428,Z2083,Z2083⟩,⟨(R u122 Z2988 122),(R (R Z7286 u61 61) u125 125),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5030,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1498 89),Z5787,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2328,(R Z6648 u123 123),Z2328,Z2328⟩,⟨Z3335,Z7506,Z3335,Z3335⟩⟩,⟨⟨Z742,Z5194,Z742,Z742⟩,⟨Z1712,(R Z6022 u123 123),Z1712,Z1712⟩,⟨(R u112 Z2475 112),Z6865,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3613,(R Z7676 u123 123),Z3613,Z3613⟩⟩,⟨⟨Z1029,Z5309,Z1029,Z1029⟩,⟨(R Z1918 u97 97),Z6212,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2750,(R (R (R (R Z7036 u61 61) u70 70) u123 123) u125 125),Z2750,Z2750⟩,Z3868⟩⟩,⟨⟨⟨Z320,Z4874,Z320,Z320⟩,⟨(R u96 Z1245 96),Z5585,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u122 Z2168 122),Z6476,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u57 Z3012 57),Z7356,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z590,Z5068,Z590,Z590⟩,⟨(R u96 Z1548 96),Z5826,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R Z6696 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R (R Z7551 u61 61) u125 125),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5224,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,(R Z6066 u70 70),Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R Z6910 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3647,(R Z7757 u123 123),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5374,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1955,Z6280,Z1955,Z1955⟩,⟨Z2780,Z7128,Z2780,Z2780⟩,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4740,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1100,Z5388,Z1100,Z1100⟩,⟨(R Z1974 u70 70),Z6294,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2785,Z7137,Z2785,Z2785⟩⟩,⟨⟨(R u67 Z333 67),Z4889,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1307,Z5638,Z1307,Z1307⟩,⟨(R u122 Z2179 122),(R (R Z6490 u61 61) u125 125),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3077,(R (R Z7369 u61 61) u125 125),Z3077,Z3077⟩⟩,⟨⟨Z605,Z5077,Z605,Z605⟩,⟨(R u96 Z1559 96),Z5834,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R Z6714 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3424,(R (R Z7560 u61 61) u125 125),Z3424,Z3424⟩⟩,⟨⟨(R Z904 u17 17),Z5231,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1796,(R Z6080 u70 70),Z1796,Z1796⟩,⟨(R u113 Z2554 113),(R Z6936 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3661,(R (R Z7765 u61 61) u125 125),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4768,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1145 u70 70),Z5430,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2016,Z6352,Z2016,Z2016⟩,⟨Z2832,Z7178,Z2832,Z2832⟩⟩,⟨⟨(R Z403 u70 70),Z4928,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u89 Z1389 89),Z5702,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2236 u123 123),Z6574,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3234 u61 61),(R Z7421 u123 123),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z660,Z5133,Z660,Z660⟩,⟨(R u96 Z1604 96),Z5903,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),Z6773,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3462,(R (R Z7604 u61 61) u125 125),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5262,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1825,Z6134,Z1825,Z1825⟩,⟨Z2648,(R Z6972 u70 70),Z2648,Z2648⟩,⟨Z3759,(R Z7813 u123 123),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4792,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1186,Z5503,Z1186,Z1186⟩,⟨(R u48 Z2047 48),(R (R Z6400 u61 61) u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2873,(R (R Z7237 u61 61) u125 125),Z2873,Z2873⟩⟩,⟨⟨Z504,Z4971,Z504,Z504⟩,⟨(R u96 Z1450 96),Z5759,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),Z6616,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3318,(R (R Z7482 u61 61) u125 125),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u70 70),Z5167,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1648 96),Z5994,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),Z6822,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3519,Z7652,Z3519,Z3519⟩⟩,⟨⟨Z995,Z5289,Z995,Z995⟩,⟨Z1863,Z6182,Z1863,Z1863⟩,⟨Z2680,(R Z7009 u70 70),Z2680,Z2680⟩,⟨Z3829,(R (R (R Z7842 u61 61) u123 123) u125 125),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z263,Z4843,Z263,Z263⟩,⟨(R u32 Z1218 32),Z5557,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6444 u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7302,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R u67 Z546 67),Z5056,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1520 32),Z5798,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2339,Z6660,Z2339,Z2339⟩,⟨Z3352,Z7524,Z3352,Z3352⟩⟩,⟨⟨Z761,Z5203,Z761,Z761⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6036 u70 70),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z6880 u61 61) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3618,(R Z7683 u123 123),Z3618,Z3618⟩⟩,⟨⟨Z1040,Z5332,Z1040,Z1040⟩,⟨Z1924,(R (R Z6230 u61 61) u125 125),Z1924,Z1924⟩,⟨Z2763,Z7061,Z2763,Z2763⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5394,Z1105,Z1105⟩,⟨Z1988,Z6314,Z1988,Z1988⟩,⟨Z2796,(R (R Z7151 u61 61) u125 125),Z2796,Z2796⟩⟩,⟨⟨(R Z350 u69 69),Z4905,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5669,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2193,Z6538,Z2193,Z2193⟩,⟨(R u122 Z3094 122),(R Z7381 u123 123),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z617,Z5093,Z617,Z617⟩,⟨(R u32 Z1575 32),Z5851,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),(R Z6721 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3433,Z7568,Z3433,Z3433⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5236,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u67 Z1800 67),(R (R (R Z6098 u61 61) u70 70) u125 125),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2558 113),(R Z6949 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3670,(R (R Z7781 u61 61) u125 125),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z4772,Z141,Z141⟩,⟨Z1151,Z5459,Z1151,Z1151⟩,⟨Z2024,Z6366,Z2024,Z2024⟩,⟨Z2836,Z7202,Z2836,Z2836⟩⟩,⟨⟨Z470,Z4933,Z470,Z470⟩,⟨(R Z1411 u123 123),Z5711,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2248 48),Z6582,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3261 u125 125),(R (R Z7433 u61 61) u125 125),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5141,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),(R Z5954 u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),(R (R Z6778 u61 61) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3489,Z7612,Z3489,Z3489⟩⟩,⟨⟨Z969,Z5266,Z969,Z969⟩,⟨Z1839,Z6144,Z1839,Z1839⟩,⟨Z2664,(R Z6978 u70 70),Z2664,Z2664⟩,⟨Z3763,Z7819,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4801,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1190,Z5524,Z1190,Z1190⟩,⟨(R u112 Z2061 112),Z6412,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2887,(R (R Z7256 u61 61) u125 125),Z2887,Z2887⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4996,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1458 96),Z5765,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2292,(R (R Z6628 u61 61) u125 125),Z2292,Z2292⟩,⟨Z3323,Z7491,Z3323,Z3323⟩⟩,⟨⟨Z735,Z5184,Z735,Z735⟩,⟨(R u96 Z1652 96),Z6004,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z6841,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3531,Z7662,Z3531,Z3531⟩⟩,⟨⟨Z1014,Z5299,Z1014,Z1014⟩,⟨Z1870,Z6196,Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R (R (R Z7021 u61 61) u70 70) u125 125),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3859⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4854,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1232 96),Z5564,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,Z6458,Z2136,Z2136⟩,⟨(R u57 Z3000 57),(R (R Z7319 u61 61) u125 125),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z557,Z5060,Z557,Z557⟩,⟨(R u32 Z1531 32),Z5813,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2345 u125 125),(R (R Z6672 u61 61) u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,Z7535,Z3378,Z3378⟩⟩,⟨⟨Z775,Z5211,Z775,Z775⟩,⟨Z1752,(R Z6046 u70 70),Z1752,Z1752⟩,⟨(R u112 Z2484 112),(R Z6892 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3633,(R (R Z7740 u61 61) u125 125),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5339,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1933,Z6248,Z1933,Z1933⟩,⟨Z2772,(R (R Z7081 u61 61) u125 125),Z2772,Z2772⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4751,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,Z5407,Z1125,Z1125⟩,⟨Z1996,Z6324,Z1996,Z1996⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7161 u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z359,Z4912,Z359,Z359⟩,⟨(R u89 Z1341 89),Z5684,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2205,Z6552,Z2205,Z2205⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z7390 u123 123),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z628,Z5104,Z628,Z628⟩,⟨(R u32 Z1580 32),Z5861,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R Z6727 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3439,Z7573,Z3439,Z3439⟩⟩,⟨⟨Z927,Z5252,Z927,Z927⟩,⟨(R u67 Z1810 67),Z6106,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u113 Z2613 113),(R (R Z6957 u70 70) u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3680,(R (R (R Z7796 u61 61) u123 123) u125 125),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z155,Z4776,Z155,Z155⟩,⟨Z1162,Z5477,Z1162,Z1162⟩,⟨Z2028,Z6376,Z2028,Z2028⟩,⟨Z2840,Z7211,Z2840,Z2840⟩⟩,⟨⟨Z475,Z4940,Z475,Z475⟩,⟨(R u32 Z1426 32),Z5727,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R Z6596 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7459 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z677,Z5145,Z677,Z677⟩,⟨(R u32 Z1636 32),Z5962,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z6796,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3500,(R (R Z7626 u61 61) u125 125),Z3500,Z3500⟩⟩,⟨⟨(R u67 Z979 67),Z5272,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1846,Z6152,Z1846,Z1846⟩,⟨Z2672,(R Z6993 u70 70),Z2672,Z2672⟩,⟨Z3816,(R Z7828 u123 123),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z185,Z4816,Z185,Z185⟩,⟨Z1196,Z5537,Z1196,Z1196⟩,⟨(R u112 Z2070 112),Z6422,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7276 u123 123),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z519,Z5007,Z519,Z519⟩,⟨(R Z1487 u25 25),Z5777,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨Z2313,Z6638,Z2313,Z2313⟩,⟨Z3328,(R (R Z7500 u61 61) u125 125),Z3328,Z3328⟩⟩,⟨⟨Z739,Z5191,Z739,Z739⟩,⟨(R u96 Z1656 96),Z6012,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),(R (R Z6862 u61 61) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3589,Z7669,Z3589,Z3589⟩⟩,⟨⟨Z1019,Z5305,Z1019,Z1019⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6206,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2734,(R (R (R Z7030 u61 61) u70 70) u125 125),Z2734,Z2734⟩,Z3863⟩⟩,⟨⟨⟨Z308,Z4863,Z308,Z308⟩,⟨(R u96 Z1241 96),Z5576,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2164,Z6468,Z2164,Z2164⟩,⟨Z3006,(R (R Z7342 u61 61) u125 125),Z3006,Z3006⟩⟩,⟨⟨Z568,Z5065,Z568,Z568⟩,⟨(R u32 Z1535 32),Z5823,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),(R (R Z6686 u61 61) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3388,(R Z7544 u123 123),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5218,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6056 u70 70),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2507 113),(R Z6903 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3642,Z7749,Z3642,Z3642⟩⟩,⟨⟨Z1077,Z5360,Z1077,Z1077⟩,⟨Z1950,Z6268,Z1950,Z1950⟩,⟨Z2776,(R (R Z7106 u61 61) u125 125),Z2776,Z2776⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4758,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1139,Z5422,Z1139,Z1139⟩,⟨Z2004,(R Z6344 u123 123),Z2004,Z2004⟩,⟨Z2823,(R Z7168 u123 123),Z2823,Z2823⟩⟩,⟨⟨Z377,Z4922,Z377,Z377⟩,⟨Z1360,Z5694,Z1360,Z1360⟩,⟨Z2219,(R (R Z6566 u61 61) u125 125),Z2219,Z2219⟩,⟨(R Z3184 u58 58),(R (R (R Z7397 u61 61) u123 123) u125 125),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5110,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5871,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R (R Z6747 u61 61) u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,Z7592,Z3452,Z3452⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5258,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1819,Z6116,Z1819,Z1819⟩,⟨Z2628,(R Z6965 u70 70),Z2628,Z2628⟩,⟨Z3715,(R Z7806 u123 123),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z159,Z4781,Z159,Z159⟩,⟨Z1175,Z5484,Z1175,Z1175⟩,⟨(R u48 Z2039 48),Z6386,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2865,(R (R Z7226 u61 61) u125 125),Z2865,Z2865⟩⟩,⟨⟨(R Z484 u9 9),Z4957,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1440 96),Z5744,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z6606,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7473 u61 61) u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z689,Z5152,Z689,Z689⟩,⟨(R u96 Z1644 96),Z5978,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),(R (R Z6805 u61 61) u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3510,Z7645,Z3510,Z3510⟩⟩,⟨⟨Z989,Z5284,Z989,Z989⟩,⟨Z1852,(R (R Z6166 u61 61) u125 125),Z1852,Z1852⟩,⟨Z2676,(R (R Z6999 u70 70) u123 123),Z2676,Z2676⟩,⟨Z3825,(R Z7835 u123 123),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z258,Z4822,Z258,Z258⟩,⟨Z1200,Z5548,Z1200,Z1200⟩,⟨(R u57 Z2086 57),Z6432,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 Z2991 122),(R Z7288 u123 123),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5042,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1503 89),Z5788,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2330,(R (R Z6650 u61 61) u125 125),Z2330,Z2330⟩,⟨Z3337,Z7507,Z3337,Z3337⟩⟩,⟨⟨Z746,Z5196,Z746,Z746⟩,⟨Z1723,(R (R Z6026 u61 61) u125 125),Z1723,Z1723⟩,⟨(R u112 Z2476 112),(R Z6867 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3614,(R (R Z7677 u61 61) u125 125),Z3614,Z3614⟩⟩,⟨⟨Z1031,Z5311,Z1031,Z1031⟩,⟨(R (R Z1919 u69 69) u97 97),Z6216,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2754,Z7039,Z2754,Z2754⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4875,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1281 89),Z5586,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u122 Z2170 122),Z6478,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u57 Z3015 57),(R Z7360 u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z591,Z5069,Z591,Z591⟩,⟨(R u96 Z1549 96),Z5827,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R (R Z6698 u61 61) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,Z7553,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5225,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6070 u70 70),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R (R Z6916 u61 61) u70 70) u125 125),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3649,(R (R Z7758 u61 61) u125 125),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5376,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1956,(R Z6286 u123 123),Z1956,Z1956⟩,⟨Z2781,Z7130,Z2781,Z2781⟩,Z4735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4742,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,Z5389,Z1101,Z1101⟩,⟨(R Z1976 u70 70),Z6298,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2786,Z7138,Z2786,Z2786⟩⟩,⟨⟨Z335,Z4900,Z335,Z335⟩,⟨(R (R Z1330 u25 25) u58 58),Z5649,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u122 Z2182 122),(R (R Z6492 u61 61) u125 125),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3078 u58 58),(R Z7375 u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z613,Z5083,Z613,Z613⟩,⟨(R u96 Z1560 96),Z5836,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R Z6717 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3427,(R Z7562 u123 123),Z3427,Z3427⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5232,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1797,(R Z6084 u70 70),Z1797,Z1797⟩,⟨(R u113 Z2555 113),(R (R (R Z6945 u61 61) u70 70) u125 125),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3663,(R (R (R Z7768 u61 61) u123 123) u125 125),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4769,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R Z1146 u70 70),Z5448,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2017,Z6354,Z2017,Z2017⟩,⟨Z2833,(R Z7186 u123 123),Z2833,Z2833⟩⟩,⟨⟨Z404,Z4929,Z404,Z404⟩,⟨(R u89 Z1397 89),Z5704,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2237,Z6576,Z2237,Z2237⟩,⟨(R Z3235 u61 61),(R (R Z7422 u61 61) u125 125),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5137,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z5934,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z6774,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3464,Z7607,Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5263,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z6138,Z1827,Z1827⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6974 u70 70),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3760,(R (R Z7814 u61 61) u125 125),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4794,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1187,Z5505,Z1187,Z1187⟩,⟨(R u48 Z2048 48),Z6402,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2878,Z7248,Z2878,Z2878⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4974,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),Z5760,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),(R Z6622 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3319,(R Z7484 u123 123),Z3319,Z3319⟩⟩,⟨⟨Z720,Z5173,Z720,Z720⟩,⟨(R u96 Z1649 96),Z5996,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),Z6825,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3521,Z7653,Z3521,Z3521⟩⟩,⟨⟨Z997,Z5291,Z997,Z997⟩,⟨Z1865,Z6184,Z1865,Z1865⟩,⟨(R u113 Z2708 113),(R (R Z7014 u70 70) u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3830,(R (R Z7845 u61 61) u125 125),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z265,Z4846,Z265,Z265⟩,⟨(R u32 Z1219 32),Z5560,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6446 u61 61) u125 125),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R (R Z7306 u61 61) u125 125),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R u67 Z547 67),Z5057,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1521 32),Z5805,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2342 u125 125),(R Z6666 u123 123),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,(R Z7529 u123 123),Z3357,Z3357⟩⟩,⟨⟨Z771,Z5204,Z771,Z771⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6038 u70 70),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R (R Z6883 u61 61) u123 123) u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3619,(R (R Z7684 u61 61) u125 125),Z3619,Z3619⟩⟩,⟨⟨Z1041,Z5334,Z1041,Z1041⟩,⟨Z1928,(R (R Z6232 u61 61) u125 125),Z1928,Z1928⟩,⟨Z2764,(R Z7066 u123 123),Z2764,Z2764⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5396,Z1114,Z1114⟩,⟨Z1989,Z6316,Z1989,Z1989⟩,⟨Z2797,Z7152,Z2797,Z2797⟩⟩,⟨⟨Z353,Z4906,Z353,Z353⟩,⟨(R u89 Z1338 89),Z5671,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2202,Z6546,Z2202,Z2202⟩,⟨Z3098,(R (R Z7382 u61 61) u125 125),Z3098,Z3098⟩⟩,⟨⟨Z618,Z5094,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5852,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),(R Z6722 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3434,Z7569,Z3434,Z3434⟩⟩,⟨⟨Z920,Z5239,Z920,Z920⟩,⟨(R u67 Z1801 67),(R (R (R Z6100 u61 61) u70 70) u125 125),(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u113 Z2602 113),(R Z6950 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3672,(R (R Z7790 u61 61) u125 125),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z152,Z4773,Z152,Z152⟩,⟨Z1154,Z5464,Z1154,Z1154⟩,⟨Z2025,Z6368,Z2025,Z2025⟩,⟨Z2837,Z7203,Z2837,Z2837⟩⟩,⟨⟨Z471,Z4936,Z471,Z471⟩,⟨(R u32 Z1419 32),Z5712,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z6584,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3262 u123 123),(R Z7451 u123 123),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5142,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1629 32),(R Z5956 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),Z6788,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3495,(R (R Z7617 u61 61) u125 125),Z3495,Z3495⟩⟩,⟨⟨(R u67 Z970 67),Z5267,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1843,Z6146,Z1843,Z1843⟩,⟨Z2666,(R (R Z6980 u70 70) u123 123),Z2666,Z2666⟩,⟨Z3764,(R (R Z7822 u61 61) u125 125),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4803,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1192,Z5526,Z1192,Z1192⟩,⟨(R u112 Z2064 112),Z6414,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2890,(R Z7263 u123 123),Z2890,Z2890⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4998,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1466,Z5767,Z1466,Z1466⟩,⟨Z2295,Z6630,Z2295,Z2295⟩,⟨Z3325,Z7492,Z3325,Z3325⟩⟩,⟨⟨Z736,Z5185,Z736,Z736⟩,⟨(R u96 Z1653 96),Z6006,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),(R (R Z6847 u61 61) u125 125),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3533,(R Z7665 u123 123),Z3533,Z3533⟩⟩,⟨⟨Z1015,Z5302,Z1015,Z1015⟩,⟨Z1871,Z6198,Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R (R Z7025 u70 70) u123 123),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3860⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4859,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1235 96),Z5565,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2145,Z6460,Z2145,Z2145⟩,⟨(R u57 Z3002 57),(R Z7330 u123 123),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u67 Z558 67),Z5062,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1532 32),Z5814,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2346 u125 125),Z6674,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,(R (R Z7538 u61 61) u125 125),Z3380,Z3380⟩⟩,⟨⟨Z777,Z5213,Z777,Z777⟩,⟨Z1755,(R Z6048 u70 70),Z1755,Z1755⟩,⟨(R u112 Z2485 112),(R Z6895 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3635,(R Z7746 u123 123),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5353,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1934,Z6260,Z1934,Z1934⟩,⟨Z2773,Z7085,Z2773,Z2773⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4752,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1128,Z5414,Z1128,Z1128⟩,⟨Z1997,Z6326,Z1997,Z1997⟩,⟨Z2819,(R (R Z7162 u61 61) u125 125),Z2819,Z2819⟩⟩,⟨⟨Z360,Z4915,Z360,Z360⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5686,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2208,Z6554,Z2208,Z2208⟩,⟨(R (R Z3180 u58 58) u61 61),(R (R Z7391 u61 61) u125 125),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z634,Z5106,Z634,Z634⟩,⟨(R u32 Z1581 32),Z5862,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),(R (R Z6729 u70 70) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3443,(R (R Z7577 u61 61) u125 125),Z3443,Z3443⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5254,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u67 Z1811 67),Z6108,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u113 Z2614 113),(R (R (R Z6958 u61 61) u70 70) u125 125),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3703,Z7799,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z156,Z4778,Z156,Z156⟩,⟨Z1164,Z5478,Z1164,Z1164⟩,⟨Z2029,Z6378,Z2029,Z2029⟩,⟨Z2841,(R Z7213 u123 123),Z2841,Z2841⟩⟩,⟨⟨Z478,Z4946,Z478,Z478⟩,⟨(R u32 Z1430 32),Z5728,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),(R (R Z6598 u61 61) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7460 u61 61) u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z678,Z5146,Z678,Z678⟩,⟨(R u32 Z1638 32),Z5964,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),Z6799,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3501,(R (R Z7629 u61 61) u125 125),Z3501,Z3501⟩⟩,⟨⟨Z980,Z5277,Z980,Z980⟩,⟨Z1847,Z6154,Z1847,Z1847⟩,⟨Z2673,(R Z6994 u70 70),Z2673,Z2673⟩,⟨Z3820,(R (R Z7829 u61 61) u125 125),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z186,Z4817,Z186,Z186⟩,⟨Z1197,Z5543,Z1197,Z1197⟩,⟨(R u112 Z2071 112),Z6424,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2984 122),(R (R Z7277 u61 61) u125 125),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z522,Z5015,Z522,Z522⟩,⟨(R (R Z1489 u25 25) u61 61),Z5778,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R Z2319 u61 61),Z6640,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3331,Z7502,Z3331,Z3331⟩⟩,⟨⟨Z740,Z5192,Z740,Z740⟩,⟨(R u96 Z1657 96),Z6014,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z6863,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3594,(R (R Z7672 u61 61) u125 125),Z3594,Z3594⟩⟩,⟨⟨Z1024,Z5306,Z1024,Z1024⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6208,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2748,(R (R Z7032 u70 70) u123 123),Z2748,Z2748⟩,Z3864⟩⟩,⟨⟨⟨Z309,Z4868,Z309,Z309⟩,⟨(R u96 Z1242 96),Z5581,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u122 Z2165 122),Z6470,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3009,Z7353,Z3009,Z3009⟩⟩,⟨⟨Z569,Z5066,Z569,Z569⟩,⟨(R u96 Z1546 96),Z5824,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),(R (R Z6688 u61 61) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,(R (R Z7545 u61 61) u125 125),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5221,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6062 u70 70),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2511 113),(R Z6905 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3644,(R Z7752 u123 123),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5362,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1951,Z6272,Z1951,Z1951⟩,⟨Z2778,(R Z7116 u123 123),Z2778,Z2778⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4760,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1142 u70 70),Z5423,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2006,(R (R Z6346 u61 61) u125 125),Z2006,Z2006⟩,⟨Z2827,(R (R Z7169 u61 61) u125 125),Z2827,Z2827⟩⟩,⟨⟨Z378,Z4923,Z378,Z378⟩,⟨Z1380,Z5695,Z1380,Z1380⟩,⟨Z2226,(R (R Z6568 u61 61) u125 125),Z2226,Z2226⟩,⟨(R u122 Z3201 122),Z7399,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5116,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z5872,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),Z6750,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,(R Z7595 u123 123),Z3454,Z3454⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5259,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1820,Z6118,Z1820,Z1820⟩,⟨Z2645,(R Z6966 u70 70),Z2645,Z2645⟩,⟨Z3733,(R (R Z7807 u61 61) u125 125),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z160,Z4782,Z160,Z160⟩,⟨Z1177,Z5486,Z1177,Z1177⟩,⟨(R u48 Z2041 48),(R Z6394 u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2866,Z7228,Z2866,Z2866⟩⟩,⟨⟨Z497,Z4960,Z497,Z497⟩,⟨(R u96 Z1444 96),Z5745,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z6608,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7477 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z694,Z5157,Z694,Z694⟩,⟨(R u96 Z1645 96),Z5982,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z6811,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3512,Z7646,Z3512,Z3512⟩⟩,⟨⟨Z991,Z5286,Z991,Z991⟩,⟨Z1854,(R (R Z6168 u61 61) u125 125),Z1854,Z1854⟩,⟨Z2677,(R (R (R Z7000 u61 61) u70 70) u125 125),Z2677,Z2677⟩,⟨Z3826,(R (R Z7836 u61 61) u125 125),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z260,Z4823,Z260,Z260⟩,⟨(R u32 Z1209 32),Z5550,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u57 Z2095 57),Z6434,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 Z2992 122),(R (R Z7289 u61 61) u125 125),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5043,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1504 89),Z5791,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2332,(R (R Z6652 u61 61) u125 125),Z2332,Z2332⟩,⟨Z3339,(R Z7510 u123 123),Z3339,Z3339⟩⟩,⟨⟨Z747,Z5197,Z747,Z747⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6030 u70 70),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z6868 u61 61) u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3615,Z7678,Z3615,Z3615⟩⟩,⟨⟨Z1034,Z5312,Z1034,Z1034⟩,⟨(R (R Z1920 u69 69) u97 97),Z6218,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7043,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4877,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5597,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2171,Z6480,Z2171,Z2171⟩,⟨Z3018,(R (R Z7361 u61 61) u125 125),Z3018,Z3018⟩⟩,⟨⟨Z593,Z5070,Z593,Z593⟩,⟨(R u96 Z1556 96),Z5828,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R (R Z6700 u61 61) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,(R (R Z7556 u61 61) u125 125),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5227,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6074 u70 70),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2551 113),(R Z6922 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3651,(R Z7761 u123 123),Z3651,Z3651⟩⟩,⟨⟨Z1095,Z5379,Z1095,Z1095⟩,⟨Z1958,(R Z6288 u123 123),Z1958,Z1958⟩,⟨Z2782,Z7132,Z2782,Z2782⟩,Z4736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29677 ok29677)
