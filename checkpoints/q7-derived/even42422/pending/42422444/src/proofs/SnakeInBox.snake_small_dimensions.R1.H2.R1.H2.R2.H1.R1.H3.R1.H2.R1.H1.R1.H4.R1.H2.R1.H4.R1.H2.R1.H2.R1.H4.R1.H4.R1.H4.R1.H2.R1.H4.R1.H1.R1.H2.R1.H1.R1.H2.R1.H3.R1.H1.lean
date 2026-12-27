import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37251 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3473761) (lf 7305676347593705472022) (lf 2113540)) (node (lf 98967322140804) (lf 7379517370382741323804) (lf 98967322140804) (lf 98967322140804)) (node (lf 630857) (lf 9298140911126400680014) (lf 630857) (lf 630857)) (node (lf 106390194915959185433296928) (lf 137455329034273) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 10403045515) (lf 7526956208386795044880) (lf 909835987386449990) (lf 10403045515)) (node (lf 11879686315) (lf 9371729702649489375262) (lf 11879686315) (lf 11879686315)) (node (lf 13758980237) (lf 1157533965281181708) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 9224263824355973709832) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 7600896307069098344464) (lf 134151827996714) (lf 82209907429036952849072140)) (node (lf 1387141674337476628) (lf 8855401018067335692328) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 6241820755) (lf 1157518572789252118) (lf 6241820755) (lf 6241820755)) (node (lf 140204578693311) (lf 9224263826554996965388) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 102815008792731) (lf 7379508360984463310872) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 9298059833138968330294) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 134151558971425) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490079) (lf 134150485098516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 891802896508174362) (lf 11074084997)) (node (lf 1035923583082487942) (lf 9371783744745506291740) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113812943986823) (lf 9298239996915272777818) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 9224002615577585745928) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743115) (lf 7895909104260166680592) (lf 11006820462) (lf 95117487743115)) (node (lf 34637770743847) (lf 7896107270340352737310) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 1157509776159227918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440148023) (lf 90169348882444) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46732801187861) (lf 8043708236831480463376) (lf 1098993771355979850) (lf 46732801187861)) (node (lf 12416639127) (lf 9372080991117006307372) (lf 12416639127) (lf 12416639127)) (node (lf 65426780905495) (lf 747686059164614682) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 738672811790483470) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 8855364980474223640600) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 9298239977124063477814) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956382669815962) (lf 134151828414506) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326251) (lf 765703198936973332) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 7453250302382673575962) (lf 22541666164741)) (node (lf 11342766217) (lf 7896161312436369653788) (lf 11342766217) (lf 11342766217)) (node (lf 114912455614601) (lf 141296371138568) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711753897) (lf 6125012661583527231496) (lf 16711753897) (lf 16711753897))) (node (node (lf 7527046280383705464964) (lf 9150296708473952649232) (lf 891803993603883046) (lf 7527046280383705464964)) (node (lf 855780697969082510) (lf 9372026940224896368670) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5436465229) (lf 141303619895310) (lf 5436465229) (lf 5436465229)) (node (lf 68727731871803) (lf 6272586616372495335436) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100615985488007) (lf 6862891440528599253016) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639145) (lf 8855337970971087274030) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 1125988427864424474) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 891802895702867982) (lf 3211529) (lf 3211529))) (node (node (lf 52228882915343) (lf 7600770212876601507868) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325175) (lf 8855419042361449857082) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 141300532691014) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 108859033698324) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110511187370117) (lf 3506559) (lf 1126034057596977178) (lf 110511187370117)) (node (lf 96218878664843) (lf 7600815249972386922526) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410416439435) (lf 88519813808136) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980517037) (lf 7453232278088559411208) (lf 16980517037) (lf 16980517037))) (node (node (lf 96217938911371) (lf 7527055287578597376016) (lf 1125991174495977510) (lf 96217938911371)) (node (lf 11879702673) (lf 8043618178033072422952) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 115459526115348) (lf 16174948553) (lf 16174948553)) (node (lf 1711438235534573628) (lf 747674511339733004) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 84628054252200188107194376) (lf 8043492068447412797464) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107355) (lf 9150548926545760272430) (lf 12685107355) (lf 12685107355)) (node (lf 16711885001) (lf 11006820385) (lf 16711885001) (lf 16711885001)) (node (lf 3326231) (lf 1098971777096564750) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843072142) (lf 9371702679952213475356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 8043708269816829296716) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 134154512121889) (lf 14967070927) (lf 14967070927)) (node (lf 3195219) (lf 747687708163620886) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3211631) (lf 1098971777633435670) (lf 1138823)) (node (lf 1324087980348211239) (lf 7896026204447548293148) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 696397) (lf 9372026966613175435342) (lf 696397) (lf 696397)) (node (lf 2105567) (lf 141304022384758) (lf 2105567) (lf 2105567))) (node (node (lf 13624369291) (lf 8043465042451602014224) (lf 108862657970246) (lf 13624369291)) (node (lf 11611234445) (lf 8043591150937750011934) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 88520082178060) (lf 1695823) (lf 1695823)) (node (lf 1974449) (lf 134149546295304) (lf 1974449) (lf 1974449))) (node (node (lf 97316511015053) (lf 7600959357463881646096) (lf 1125993373519233066) (lf 97316511015053)) (node (lf 16443220149) (lf 9372026945722454507560) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206611) (lf 1157536164975558678) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754602934462) (lf 9224281840953506480140) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 120409073901723) (lf 7379535382582227583000) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107765) (lf 8855364996966898057270) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 91270270599206) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227943) (lf 909811792090447892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3277175) (lf 134151425703962) (lf 10134560903)) (node (lf 26940786663433) (lf 7896107269240841109532) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023109831) (lf 9372063014101892137072) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892551) (lf 7453124191697502322696) (lf 1892551) (lf 1892551))) (node (node (lf 86321394720901) (lf 9371648630159615164432) (lf 137449960325238) (lf 86321394720901)) (node (lf 34637770711055) (lf 7822347315643144585246) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 1157516373229092878) (lf 114912858267791) (lf 114912858267791)) (node (lf 1684412239320891446) (lf 909804095509004300) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10182981059645553156100) (lf 7896161305839299887120) (lf 1126034060818202698) (lf 10182981059645553156100)) (node (lf 12282290327) (lf 7600878309163263246382) (lf 12282290327) (lf 12282290327)) (node (lf 119311441649815) (lf 891801247240732698) (lf 119311441649815) (lf 119311441649815)) (node (lf 3285391) (lf 675618016813301774) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 9298122867041077215256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309039) (lf 8043681238323460374586) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 1125993376136511530) (lf 6241869853) (lf 6241869853)) (node (lf 3359031) (lf 91266847391764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3342715) (lf 765696606967513114) (lf 40134926082057)) (node (lf 12416524453) (lf 8855401011470265925660) (lf 12416524453) (lf 12416524453)) (node (lf 14564270217) (lf 90170759118856) (lf 14564270217) (lf 14564270217)) (node (lf 136354878521512) (lf 1098962980600758280) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 1171471) (lf 7379454313390888255504) (lf 1098989370893484070) (lf 1171471)) (node (lf 3288719405) (lf 7600842277067709333544) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 1157562552718147598) (lf 7583965261) (lf 7583965261)) (node (lf 1702429936633724986) (lf 747687707492532236) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 819742003801809030) (lf 7895909108658213191704) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416622745) (lf 8043699246124900122670) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 93469495533610) (lf 8120901717) (lf 8120901717)) (node (lf 3244303) (lf 134151425605646) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798350) (lf 8855148809891132719132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516145) (lf 9298239979323086733370) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 1157540566511796298) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 134153975185428) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110512261177481) (lf 1144021519950659638) (lf 945847192219435046) (lf 110512261177481)) (node (lf 129205167055019) (lf 8855193846986918133790) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 88520081440780) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 138554573144236) (lf 747672312853348360) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 113811198828687) (lf 8043564121643404345360) (lf 1098987172138631210) (lf 113811198828687)) (node (lf 16174686381) (lf 8855337967672552390696) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 16375881748) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599029) (lf 7305676342096147333132) (lf 16980599029) (lf 16980599029))) (node (node (lf 972878685320454294) (lf 7379454317788934766616) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325099) (lf 9298140893534214635566) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 137449960644730) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 909805197436993550) (lf 3522841) (lf 3522841))) (node (node (lf 270361) (lf 9297933718055750565916) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 9371927886321861476428) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 115459526410322) (lf 17114587351) (lf 17114587351)) (node (lf 3342675) (lf 945846091768283158) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1098987170796453910) (lf 1089541)) (node (lf 100617059377319) (lf 7527109337371195686940) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 9298239993616737894484) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 738667313829609480) (lf 2105565) (lf 2105565))) (node (node (lf 24740957921293) (lf 5829873768000938803216) (lf 134153975922762) (lf 24740957921293)) (node (lf 103915460010125) (lf 7822257243650597011486) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 88520082243596) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664330421) (lf 5534662810227242549260) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252850316) (lf 8855337954478412857360) (lf 9224281872839343685702) (lf 7674638256168252850316)) (node (lf 1098981675520925860) (lf 7895990184446622285868) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184308437) (lf 141297311399958) (lf 134155184308437) (lf 134155184308437)) (node (lf 1056889) (lf 134149814796300) (lf 1056889) (lf 1056889))) (node (node (lf 981886983952629915) (lf 7896107267041817853976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 8855392018564662329398) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 891806195512819754) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 93469494558740) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 7305658335394219212826) (lf 11208351879)) (node (lf 97318121824421) (lf 7600977378459460927516) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 91270270689318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175128777) (lf 765686706262409224) (lf 16175128777) (lf 16175128777))) (node (node (lf 112710479126669) (lf 6641539514444890226704) (lf 765703203500408870) (lf 112710479126669)) (node (lf 97318524477583) (lf 9150512888952648220702) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 1157533965415399438) (lf 122609439662223) (lf 122609439662223)) (node (lf 1693423836756377656) (lf 76973732954124) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 47832447000599) (lf 9298122862643030704144) (lf 1126034061355073618) (lf 47832447000599)) (node (lf 3825655833) (lf 9371765740242601426990) (lf 3825655833) (lf 3825655833)) (node (lf 122609976533143) (lf 945844442769276954) (lf 122609976533143) (lf 122609976533143)) (node (lf 3350935) (lf 738675010813771790) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084556) (lf 9372080980121890029592) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 945864784204152902) (lf 8389369933) (lf 8389369933)) (node (lf 3440961) (lf 891806189405683732) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152083657170948) (lf 3441021) (lf 7748542322750639390746) (lf 9740205152083657170948)) (node (lf 1400875) (lf 9371927859933582409756) (lf 1400875) (lf 1400875)) (node (lf 181424653697099) (lf 891801246032773128) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925291) (lf 909817293809729544) (lf 1925291) (lf 1925291))) (node (node (lf 43433863667727) (lf 8855193839290336739344) (lf 1098993768940060710) (lf 43433863667727)) (node (lf 3288703017) (lf 7379508369780556333096) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 11007172628) (lf 7583965201) (lf 7583965201)) (node (lf 1144052860663447770) (lf 945846091097194508) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 963870386419851398) (lf 9371648634557661675544) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622809) (lf 8043708253324154880046) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 111061681578058) (lf 8120901657) (lf 8120901657)) (node (lf 3457297) (lf 7305658328797149446158) (lf 3457297) (lf 3457297))) (node (node (lf 105014032031887) (lf 6715371533333206204444) (lf 105014032031887) (lf 105014032031887)) (node (lf 466993) (lf 8855365006862502707272) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 134153975898186) (lf 6376087583) (lf 6376087583)) (node (lf 3162443) (lf 7919747092) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7379454313395251101828) (lf 1144046259834699888) (lf 1125991177314582566) (lf 7379454313395251101828)) (node (lf 1053944578930204810) (lf 8043555122140730982430) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 44535388921869) (lf 725164211797442572) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574799) (lf 7748398197666958622728) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600842271574581174410) (lf 9371729694952907980816) (lf 909820590599782442) (lf 7600842271574581174410)) (node (lf 12550856885) (lf 7896134297435675148328) (lf 12550856885) (lf 12550856885)) (node (lf 185823505596499) (lf 141304022384660) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445872513900345000124) (lf 1098971776962347020) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 32437673631771) (lf 8855193843688383250456) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610971) (lf 9372026949020989390894) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694859) (lf 891803996489564198) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293467) (lf 1098993767329447950) (lf 3293467) (lf 3293467))) (node (node (lf 1319065) (lf 7822203199355556839452) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 8855392031758801862734) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 16375881838) (lf 17114587295) (lf 17114587295)) (node (lf 3490133) (lf 1125990076863430678) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1409392645) (lf 3441009) (lf 134150485884950) (lf 1409392645)) (node (lf 100617059360903) (lf 8043618171436002656284) (lf 100617059360903) (lf 100617059360903)) (node (lf 179225630408775) (lf 9371927891819419615318) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 7453115184498247565320) (lf 1777825) (lf 1777825))) (node (node (lf 9887652997286160605188) (lf 6862891436130552741904) (lf 134154512793682) (lf 9887652997286160605188)) (node (lf 6936768500368374268044) (lf 9150422816960100646942) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 43435743043599) (lf 141296773791758) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554908508340) (lf 7305550241306580729868) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 29139004497941) (lf 7896125277042280857616) (lf 108859570896966) (lf 29139004497941)) (node (lf 11437260579666835849238) (lf 9371846803936382615596) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426915254295) (lf 141297311465494) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105593) (lf 765690004797292558) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 9371846792941266337816) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 8855401025763917086774) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 945849391041364010) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195179) (lf 11006754836) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 1098969578878582810) (lf 13356032135)) (node (lf 97318121824393) (lf 7822347314543632957468) (lf 97318121824393) (lf 97318121824393)) (node (lf 5973286983) (lf 1157502079175065608) (lf 5973286983) (lf 5973286983)) (node (lf 15503794345) (lf 74774709698568) (lf 15503794345) (lf 15503794345))) (node (node (lf 112711552835717) (lf 7526983229984559317008) (lf 7453376409769309945894) (lf 112711552835717)) (node (lf 105015105872015) (lf 9150566932148176764958) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480378728590) (lf 1157540562485264398) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153058410180837560) (lf 675616917301673996) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1252047979033116695) (lf 9372062961325334003728) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825541145) (lf 8855274920576303972398) (lf 3825541145) (lf 3825541145)) (node (lf 972895731106496662) (lf 134151224377370) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3514795) (lf 693632415322816526) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 6641539521041959993372) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 8043735281518988918842) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 134153706717217) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 134151827439636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432581) (lf 3359103) (lf 1098993768134754330) (lf 84122371432581)) (node (lf 163830319906859) (lf 9372080982320913285148) (lf 163830319906859) (lf 163830319906859)) (node (lf 113813212455051) (lf 88519813742600) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175161517) (lf 90169081249800) (lf 16175161517) (lf 16175161517))) (node (node (lf 96216999387271) (lf 7379472327789397770256) (lf 91267384852518) (lf 96216999387271)) (node (lf 7583703081) (lf 8855256902879259574312) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 141298653020180) (lf 14027448465) (lf 14027448465)) (node (lf 1135045110511911098) (lf 6272640659568023879692) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 31337759285257) (lf 7379409281792660979736) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576050203) (lf 9371873826633658515502) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384921) (lf 11007172718) (lf 14564384921) (lf 14564384921)) (node (lf 3277077) (lf 1098969578073276430) (lf 3277077) (lf 3277077))) (node (node (lf 122608365592719) (lf 7822176177757792567324) (lf 122608365592719) (lf 122608365592719)) (node (lf 96718788214909369626001440) (lf 9298113886230101524552) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 141300801126474) (lf 8523604047) (lf 8523604047)) (node (lf 3293515) (lf 738675011350642710) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9597722763) (lf 6420151563962208682000) (lf 93469495115818) (lf 9597722763)) (node (lf 33538124898317) (lf 8043564129339985739806) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027432139) (lf 747686058225090572) (lf 14027432139) (lf 14027432139)) (node (lf 1648386740367253582) (lf 9224137723566407106568) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 9346855575561) (lf 7379517363785671557136) (lf 945849387618811946) (lf 9346855575561)) (node (lf 1523892) (lf 7896161319033439420456) (lf 1523892) (lf 1523892)) (node (lf 119860996235458) (lf 141298251251734) (lf 119860996235458) (lf 119860996235458)) (node (lf 69826975227999) (lf 7748524300655548481548) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1270046982769180699) (lf 7379481339386699038744) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 138001260044443) (lf 7822320306140008218676) (lf 138001260044443) (lf 138001260044443)) (node (lf 104576584825608357357961242) (lf 945847192018108454) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473693) (lf 1126034056791670798) (lf 3473693) (lf 3473693))) (node (node (lf 99517145063557) (lf 9371729701549977747484) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445588753034933305504) (lf 9298122896727891165262) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 137449758998638) (lf 761937) (lf 761937)) (node (lf 3318163) (lf 747680008897871894) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 7453250300183650320406) (lf 1106053)) (node (lf 98967590576260) (lf 7527091322972686172188) (lf 98967590576260) (lf 98967590576260)) (node (lf 5167980549) (lf 9371927887421373104206) (lf 5167980549) (lf 5167980549)) (node (lf 1827037) (lf 137455329353850) (lf 1827037) (lf 1827037))) (node (node (lf 11476787339) (lf 7600743184681767469072) (lf 945864784405479494) (lf 11476787339)) (node (lf 103915460059301) (lf 6862999530218191224862) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432077) (lf 909815644810723340) (lf 14027432077) (lf 14027432077)) (node (lf 13577380161132323012656) (lf 1098989368880218120) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072136) (lf 7896044212248988041232) (lf 93466408108074) (lf 82209907429036952849072136)) (node (lf 12416622757) (lf 9298122875837170237480) (lf 12416622757) (lf 12416622757)) (node (lf 5704933397) (lf 891801246972297238) (lf 5704933397) (lf 5704933397)) (node (lf 140754603163870) (lf 909804097925365772) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 120407194837147) (lf 7379517368183718068248) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 9371846809433940754486) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 134151559979046) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522847) (lf 82471291109396) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3211639) (lf 909817295017689114) (lf 11074117765)) (node (lf 1035927981128999046) (lf 7527172387765978988572) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127008023060679) (lf 9372026973210245202010) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 738668413341253640) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787531) (lf 8043483056850111528976) (lf 137449960325230) (lf 112709673787531)) (node (lf 25841409253391) (lf 8855337962174994251806) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 90170759168014) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826975031351) (lf 747674506507747340) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182836931263069331460) (lf 9150512881256066826256) (lf 134153975480394) (lf 10182836931263069331460)) (node (lf 101717107859607) (lf 7379508373079091216430) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 1157516374034399258) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227907) (lf 6124994650483552600078) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 9371873814539030609944) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341807) (lf 9372026953419035902006) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 141303620124714) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 891803990382395412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666230281) (lf 3244411) (lf 7748398207562563272730) (lf 22541666230281)) (node (lf 97318121808009) (lf 8043735265026314502172) (lf 97318121808009) (lf 97318121808009)) (node (lf 14564270279) (lf 725162012505718792) (lf 14564270279) (lf 14564270279)) (node (lf 136355549855944) (lf 6272586614173472079880) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 7527046286980976582794) (lf 9297870661063897497616) (lf 9224263840848648126502) (lf 7527046286980976582794)) (node (lf 855780697969049742) (lf 9372080983420424912926) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465225) (lf 88520216461326) (lf 5436465225) (lf 5436465225)) (node (lf 69827243499579) (lf 7453178237092054122508) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118208171532423) (lf 7379400274593406222360) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639129) (lf 9298059828740921819182) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 1157562553523453978) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 909817294212382734) (lf 3178765) (lf 3178765))) (node (node (lf 52231030431771) (lf 7822131141761518780444) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 9150566947541339553850) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 1126008769299300422) (lf 16980353229) (lf 16980353229)) (node (lf 3211591) (lf 134153706717204) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 765703207124287526) (lf 110512261111941)) (node (lf 102815948431499) (lf 7822176178857304195102) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634058124478226456770) (lf 141296371941384) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16174915757) (lf 7748380183268449107976) (lf 16174915757) (lf 16174915757))) (node (node (lf 113810124955787) (lf 7600842263873569800208) (lf 7453376411968333201450) (lf 113810124955787)) (node (lf 16174686383) (lf 7600959370658021179432) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 10805428244) (lf 14027399313) (lf 14027399313)) (node (lf 14020102025499227422780) (lf 1098969577939058700) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 119307280507017) (lf 9297870665461944008728) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845873339) (lf 9298122879135705120814) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 11007172726) (lf 14564270233) (lf 14564270233)) (node (lf 3408153) (lf 891790798927478798) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 6862963500321660567580) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 8855365009061525962828) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 134154512769106) (lf 17114587355) (lf 17114587355)) (node (lf 3227987) (lf 765702106673135638) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 765694407944257558) (lf 1597575)) (node (lf 161631296618535) (lf 8855256896282189807644) (lf 161631296618535) (lf 161631296618535)) (node (lf 630789) (lf 9372062995410194464846) (lf 630789) (lf 630789)) (node (lf 1826977) (lf 5239505895649074839560) (lf 1826977) (lf 1826977))) (node (node (lf 13624500363) (lf 8855121781696298680336) (lf 1126008769500627014) (lf 13624500363)) (node (lf 97318390243469) (lf 7896026205547059920926) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139655) (lf 141296640311308) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028053) (lf 134149546360840) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316510998665) (lf 7822320286348798918672) (lf 909835983762571334) (lf 97316510998665)) (node (lf 16443154597) (lf 9372062974519473537064) (lf 16443154597) (lf 16443154597)) (node (lf 120960776315090) (lf 945844442500841494) (lf 120960776315090) (lf 120960776315090)) (node (lf 2105473) (lf 1098993767195230220) (lf 2105473) (lf 2105473))) (node (node (lf 120409073868939) (lf 8043618169236979400728) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094009373) (lf 9150512902146787754038) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 141298385207334) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 84669777526804) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208302727) (lf 3309943) (lf 90170289209370) (lf 11208302727)) (node (lf 31338833174537) (lf 8855337961075482624028) (lf 31338833174537) (lf 31338833174537)) (node (lf 118211393151111) (lf 9372081028500401651824) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892519) (lf 1098956383530893320) (lf 1892519) (lf 1892519))) (node (node (lf 95117487743109) (lf 6198817656675055681552) (lf 7305676356389798494246) (lf 95117487743109)) (node (lf 61026049777679) (lf 7896134291938117009438) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439695047) (lf 765700456868823054) (lf 122609439695047) (lf 122609439695047)) (node (lf 1684415537855774774) (lf 945832893064839180) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1237015) (lf 8855391997673941401616) (lf 134154512351314) (lf 1237015)) (node (lf 105015642742935) (lf 7896026214343152943150) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 1157533966220705818) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 1098960781980123150) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 9298140881439586730008) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228309023) (lf 8043699252721969889338) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 1157562554597195818) (lf 6241820749) (lf 6241820749)) (node (lf 3522871) (lf 134151558971412) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061028098951421956) (lf 3375485) (lf 7453376403172240179226) (lf 9740061028098951421956)) (node (lf 11342749833) (lf 8855419025868775440412) (lf 11342749833) (lf 11342749833)) (node (lf 972891882211819656) (lf 141298251137032) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136355549610152) (lf 747687707224096776) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 25840603766799) (lf 7600815242275805528080) (lf 909818392113397798) (lf 25840603766799)) (node (lf 3288719401) (lf 7822203205952626606120) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 88520752545812) (lf 5436448785) (lf 5436448785)) (node (lf 139105067032763) (lf 765702106002046988) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 963857191877664902) (lf 8043483061248158040088) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16711622837) (lf 9371864819434403758126) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 141298654019626) (lf 5973385241) (lf 5973385241)) (node (lf 3293455) (lf 90169483902990) (lf 3293455) (lf 3293455))) (node (node (lf 86441664369572614550765582) (lf 9150296715071022415900) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516129) (lf 9372026955618059157562) (lf 516129) (lf 516129)) (node (lf 6376087639) (lf 111061479833674) (lf 6376087639) (lf 6376087639)) (node (lf 3342663) (lf 115456103563284) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261243017) (lf 963883583041880142) (lf 91270471860262) (lf 110512261243017)) (node (lf 837765199746654346) (lf 9297915704756752678942) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8634058124478159274122) (lf 141296639574028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957100478636) (lf 9224119709167897591816) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 6420178585566483398790) (lf 8855220860888101011472) (lf 891806192627138602) (lf 6420178585566483398790)) (node (lf 11879653521) (lf 9298059825442386935848) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 17248976916) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067245789) (lf 7453250294686092181516) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7969822190145161576584) (lf 7822176175558769311768) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325083) (lf 9371927869829187059758) (lf 12819325083) (lf 12819325083)) (node (lf 51133398278219) (lf 141304022728826) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162395) (lf 1098989369282871310) (lf 3162395) (lf 3162395))) (node (node (lf 270353) (lf 7379481341585722294300) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 9372026965513663807564) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 141301337997394) (lf 14967038111) (lf 14967038111)) (node (lf 3391829) (lf 90170020708374) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 872488965) (lf 3342703) (lf 1098989369819742230) (lf 872488965)) (node (lf 96218610196615) (lf 7600896313666168111132) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 9372026969911710318676) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 6124949611188743929864) (lf 1810593) (lf 1810593))) (node (node (lf 42333143965709) (lf 6198808649475800924176) (lf 111061681225802) (lf 42333143965709)) (node (lf 12684992677) (lf 7896044219945569435678) (lf 12684992677) (lf 12684992677)) (node (lf 61028331806735) (lf 1125988426924900364) (lf 61028331806735) (lf 61028331806735)) (node (lf 138555110105300) (lf 738668413609689100) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 7674638256168252850312) (lf 9298059812248247402512) (lf 945864780781600838) (lf 7674638256168252850312)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 134151224344598) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 1126034056657453068) (lf 1056881) (lf 1056881))) (node (node (lf 981886983818403978) (lf 8043681219631762702360) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107373) (lf 9298113876334496874550) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 1157533967294447658) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457321) (lf 108862657576980) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 7453232287984164061210) (lf 13355835527)) (node (lf 101716168335525) (lf 7896125283639350624284) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 111061479989322) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175128745) (lf 891787497707831304) (lf 16175128745) (lf 16175128745))) (node (node (lf 112711552868493) (lf 6715326490739862650896) (lf 1098971778707177510) (lf 112711552868493)) (node (lf 105015105904807) (lf 9371873817837565493278) (lf 105015105904807) (lf 105015105904807)) (node (lf 999913480378728646) (lf 909815644944941070) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16712114393) (lf 1125976880844013580) (lf 16712114393) (lf 16712114393))) (node (node (lf 47832447049751) (lf 9371909838938003128336) (lf 16375529582) (lf 47832447049751)) (node (lf 8120639543) (lf 7600896323561772761134) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176198) (lf 1157540563290570778) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3416479) (lf 6125012664882062114830) (lf 3416479) (lf 3416479))) (node (node (lf 990895282853224602) (lf 6198817663272125448220) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8523341855) (lf 8855364999165921312826) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 1157540566243360838) (lf 8389369885) (lf 8389369885)) (node (lf 3473729) (lf 909820588183601172) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92918464454791) (lf 3473789) (lf 909811794506760218) (lf 92918464454791)) (node (lf 32438747504683) (lf 9298239962830412316700) (lf 32438747504683) (lf 32438747504683)) (node (lf 181425459003467) (lf 1157533965012746248) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846250187) (lf 945846090828759048) (lf 16846250187) (lf 16846250187))) (node (node (lf 1216014783430656015) (lf 9150341744470226436112) (lf 945847189132427302) (lf 1216014783430656015)) (node (lf 3288702993) (lf 7379517376979811090472) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 17248321556) (lf 14027448525) (lf 14027448525)) (node (lf 1144052860663447738) (lf 90169349619724) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1253401) (lf 6198817661073102192664) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8855364992568851546158) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 141300801503306) (lf 14564384981) (lf 14564384981)) (node (lf 3490065) (lf 7453232281387094294542) (lf 3490065) (lf 3490065))) (node (node (lf 122606218076303) (lf 6862945485923151052828) (lf 122606218076303) (lf 122606218076303)) (node (lf 1056825) (lf 9298086864632337252424) (lf 1056825) (lf 1056825)) (node (lf 6376054863) (lf 134153975636042) (lf 6376054863) (lf 6376054863)) (node (lf 3195211) (lf 16375529492) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7379454317793297612932) (lf 1144052856904466556) (lf 891806195714146346) (lf 7379454317793297612932)) (node (lf 1053944579064422538) (lf 7379481342685233922078) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5167996941) (lf 1157509776025010188) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574767) (lf 765686710825992200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574581174406) (lf 7379508356586416799760) (lf 1098989371161919530) (lf 7600842271574581174406)) (node (lf 12483739828) (lf 8855364989270316662824) (lf 12483739828) (lf 12483739828)) (node (lf 120410953392339) (lf 725164212468531222) (lf 120410953392339) (lf 120410953392339)) (node (lf 2089087) (lf 765688910386118668) (lf 2089087) (lf 2089087))) (node (node (lf 50029859676187) (lf 9297915701458217795608) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550758555) (lf 9372062977818008420398) (lf 12550758555) (lf 12550758555)) (node (lf 50033349713947) (lf 1157533967026012198) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326235) (lf 134149948948494) (lf 3326235) (lf 3326235))) (node (node (lf 1319057) (lf 7895990175650529263644) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 8043744299713359953998) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 17248977006) (lf 778333) (lf 778333)) (node (lf 3539285) (lf 7305658333195195957270) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 106501) (lf 3457393) (lf 1126034057328541718) (lf 106501)) (node (lf 127005875364007) (lf 8855274910680699322396) (lf 127005875364007) (lf 127005875364007)) (node (lf 179226167279687) (lf 9298239994716249522262) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 630578722004631560) (lf 2105553) (lf 2105553))) (node (node (lf 9887797112474236461060) (lf 7379400270195359711248) (lf 115459727736914) (lf 9887797112474236461060)) (node (lf 1433647) (lf 9297996769550045495326) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 725162012908371982) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135043461982617780) (lf 7453124193896525578252) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 46731190542357) (lf 9371864802941729341456) (lf 1126008766681956422) (lf 46731190542357)) (node (lf 11437512784544570728470) (lf 7600977387255553949740) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426781003847) (lf 1125988427595989014) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105585) (lf 909805195020632078) (lf 2105585) (lf 2105585))) (node (node (lf 51129237069845) (lf 8043699234030272217112) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058205) (lf 9150548930943806783542) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 1157540564364312618) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 16375906324) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 747682208457998362) (lf 7305658333200028598407)) (node (lf 11879653543) (lf 7896134290838605381660) (lf 11879653543) (lf 11879653543)) (node (lf 4899528713) (lf 725157614459142152) (lf 4899528713) (lf 4899528713)) (node (lf 16712081609) (lf 738672811387830280) (lf 16712081609) (lf 16712081609))) (node (node (lf 112711552966797) (lf 7895918111459421437968) (lf 7748524314949199642662) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 9298140884738121613342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 999913480378695822) (lf 88520216395790) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2056315) (lf 1098960781845905420) (lf 2056315) (lf 2056315))) (node (node (lf 118208171548823) (lf 9372080975723843518480) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639529) (lf 9297996778346138517550) (lf 8120639529) (lf 8120639529)) (node (lf 999917878962077846) (lf 141303619993626) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3547567) (lf 1098962981003411470) (lf 3547567) (lf 3547567))) (node (node (lf 17044242358287) (lf 6862900449926877265948) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 134153707200582) (lf 14832853149) (lf 14832853149)) (node (lf 3178821) (lf 93466407550996) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92918464454789) (lf 3383707) (lf 134150754254874) (lf 92918464454789)) (node (lf 163831125213227) (lf 6420223629252828135454) (lf 163831125213227) (lf 163831125213227)) (node (lf 129207314784459) (lf 141296371875848) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980467885) (lf 1125990075923906568) (lf 16980467885) (lf 16980467885))) (node (node (lf 113809185431687) (lf 7600833256674315042832) (lf 1125991174495911974) (lf 113809185431687)) (node (lf 7583703057) (lf 9297978760649094119464) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 108862456250388) (lf 14027432137) (lf 14027432137)) (node (lf 1144052309766652090) (lf 7305658327697637818380) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 48929945329673) (lf 7526983234382605828120) (lf 48929945329673) (lf 48929945329673)) (node (lf 67624193450027) (lf 8855392014166615818286) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564368585) (lf 17248321646) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 747675611388231694) (lf 3211543) (lf 3211543))) (node (node (lf 7010483411371519295630) (lf 7895963154052764991516) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564861) (lf 9298239987019668127816) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 1126010968322555978) (lf 6375989279) (lf 6375989279)) (node (lf 3342667) (lf 7453178242589612261398) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10403029131) (lf 6715299469142098378768) (lf 134151828439082) (lf 10403029131)) (node (lf 11068316686594672508940) (lf 8855220868584682405918) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912724082829) (lf 765700456734605324) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740367253550) (lf 7453376393276635529224) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 26939175854093) (lf 7896026197850478526480) (lf 1098993769208496170) (lf 26939175854093)) (node (lf 1523894) (lf 8855392010868080934952) (lf 1523894) (lf 1523894)) (node (lf 119861130453186) (lf 747686058896179222) (lf 119861130453186) (lf 119861130453186)) (node (lf 115457138711704186634616894) (lf 891789699415851020) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1270064574955225115) (lf 7600842268271616311320) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9224227824150619963546) (lf 9371864822732938641460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 1157540564095877158) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490077) (lf 90170019987476) (lf 3490077) (lf 3490077))) (node (node (lf 99517413499013) (lf 6862999529118679597084) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 9371909873022863589454) (lf 1630403) (lf 1630403)) (node (lf 729169) (lf 141304022384750) (lf 729169) (lf 729169)) (node (lf 3375457) (lf 1098969578610147350) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1138821) (lf 3514795) (lf 7748398205363540017174) (lf 1138821)) (node (lf 1368103) (lf 7600878299267658596380) (lf 1368103) (lf 1368103)) (node (lf 696393) (lf 9150666037728258162766) (lf 696393) (lf 696393)) (node (lf 1827033) (lf 137455329091706) (lf 1827033) (lf 1827033))) (node (node (lf 13624270987) (lf 7822104113566684741648) (lf 108862657904710) (lf 13624270987)) (node (lf 95119232770189) (lf 7379508364282998194206) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738445) (lf 945844441829752844) (lf 14832738445) (lf 14832738445)) (node (lf 1657395039200477232) (lf 945830695921139720) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907429036952849055752) (lf 8043618164838932889616) (lf 134151828062250) (lf 82209907429036952849055752)) (node (lf 16443187381) (lf 9371909852132142661672) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731860) (lf 1157533965952270358) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140754603163838) (lf 1098989369148653580) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 120409073885339) (lf 8855256894083166552088) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074925) (lf 9371864823832450269238) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 134151559716902) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162407) (lf 90170288455700) (lf 3162407) (lf 3162407)))) (node (node (node (lf 90169349832837) (lf 3228023) (lf 945846092036718618) (lf 90169349832837)) (node (lf 1035927981531652230) (lf 7600959364060951412764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118210990497927) (lf 9372063002007264231514) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 6124958618387998687240) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049483) (lf 8855139796094808195088) (lf 16375906422) (lf 95118293049483)) (node (lf 61026049810471) (lf 7600977379558972555294) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300615) (lf 141298251186190) (lf 114912858300615) (lf 114912858300615)) (node (lf 1684415537923154006) (lf 765688905285664780) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10182981046451145187332) (lf 9298086833846011674640) (lf 111058594152522) (lf 10182981046451145187332)) (node (lf 12819292327) (lf 7600869301964008489006) (lf 12819292327) (lf 12819292327)) (node (lf 119311441748167) (lf 765700457674129434) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 6272568603073497448462) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 8043735262827291246616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341791) (lf 9372062982216054931510) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 93469293854762) (lf 6241869901) (lf 6241869901)) (node (lf 3457325) (lf 909818389160312852) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852274697) (lf 3277179) (lf 765696606430642202) (lf 40133852274697)) (node (lf 11879653541) (lf 8855392004271011168284) (lf 11879653541) (lf 11879653541)) (node (lf 13490512009) (lf 1157507576733286408) (lf 13490512009) (lf 13490512009)) (node (lf 136355549855912) (lf 7453178234893030866952) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 7527046286980775231620) (lf 9371657637358869921808) (lf 7748542329347709157414) (lf 7527046286980775231620)) (node (lf 855780147877691534) (lf 6715398561528040243240) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965263) (lf 141296774594574) (lf 7583965263) (lf 7583965263)) (node (lf 1702429936701104186) (lf 693631315811188748) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 118209782210711) (lf 7526974227183351070744) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 9371846805035894243374) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 91270472278054) (lf 5973401625) (lf 5973401625)) (node (lf 3244301) (lf 945846091231412238) (lf 3244301) (lf 3244301))) (node (node (lf 52228882882575) (lf 7895918118056491204636) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 9298140900131284402234) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 1157562556476244038) (lf 14832738461) (lf 14832738461)) (node (lf 3227975) (lf 1126008766681628692) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92919001391241) (lf 918841536836894748) (lf 891803996690890790) (lf 92919001391241)) (node (lf 129205167038635) (lf 7895963155152276619294) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043708269824413548682) (lf 1125988426656464904) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980222125) (lf 747672312316477448) (lf 16980222125) (lf 16980222125))) (node (node (lf 96217938911367) (lf 7822203192758487072784) (lf 7748524317148222898218) (lf 96217938911367)) (node (lf 11879686313) (lf 7822320299542938452008) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 17247879188) (lf 16174948497) (lf 16174948497)) (node (lf 14020102025499227422780) (lf 747674511876603916) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 828750302635278472) (lf 6715371531134182948888) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916399583387) (lf 9371909855430677545006) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711884953) (lf 11006910582) (lf 16711884953) (lf 16711884953)) (node (lf 3424537) (lf 1098987170259582990) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 7379472334386467536924) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 9298086866831360507980) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 134154512506962) (lf 14967070879) (lf 14967070879)) (node (lf 3277139) (lf 891802896239738902) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597579) (lf 3260783) (lf 7453376400973216923670) (lf 1597579)) (node (lf 161631833489447) (lf 9297978754052024352796) (lf 161631833489447) (lf 161631833489447)) (node (lf 696325) (lf 9372081009808703979598) (lf 696325) (lf 696325)) (node (lf 1810649) (lf 630578715964833800) (lf 1810649) (lf 1810649))) (node (node (lf 7453250302387237781643) (lf 9297843639466133225488) (lf 945866983428735050) (lf 7453250302387237781643)) (node (lf 11879686309) (lf 8855256897381701435422) (lf 11879686309) (lf 11879686309)) (node (lf 61028331806795) (lf 134151224262668) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028021) (lf 1126034056389017608) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697043081) (lf 7896107262643771342864) (lf 1098989373040967750) (lf 114908697043081)) (node (lf 134702591025317) (lf 9372080988917983051816) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154915848402) (lf 1157540563022135318) (lf 134154915848402) (lf 134154915848402)) (node (lf 1056895) (lf 134149814730764) (lf 1056895) (lf 1056895))) (node (node (lf 837756402579759242) (lf 9371783742546483036184) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107757) (lf 9298086854736732602422) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 1125991177113255974) (lf 138003676356763) (lf 138003676356763)) (node (lf 3309863) (lf 134150753566740) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3342711) (lf 1125990077131866138) (lf 13355786375)) (node (lf 10920724719606218145800) (lf 9298059818845317169180) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466157489772093634) (lf 9372081032898448162936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 90169080446984) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 6346391609265000529936) (lf 7453250308979743342630) (lf 112709673787525)) (node (lf 97318524510375) (lf 8043708244528061857822) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 1157518572252381198) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 76973196083212) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 9298113855443775946768) (lf 115456640663634) (lf 30238650343447)) (node (lf 855785096552431766) (lf 8855256906177794457646) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976631447) (lf 909815645750247450) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 675618017350172686) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730843) (lf 9298239960631389061144) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341879) (lf 9371864826031473524794) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 909835987185123398) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 91267384262676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277828) (lf 3391869) (lf 891797395997245466) (lf 9740205143287027277828)) (node (lf 11879653513) (lf 9150566931048665137180) (lf 11879653513) (lf 11879653513)) (node (lf 1663051) (lf 747686057956655112) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 765702105733611528) (lf 2056427) (lf 2056427))) (node (node (lf 43432789811215) (lf 7822176171160722800656) (lf 9224281855247157641254) (lf 43432789811215)) (node (lf 3288719377) (lf 9297942731852075089960) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 88521021014036) (lf 7583965257) (lf 7583965257)) (node (lf 140204578660539) (lf 891802895568650252) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 963870386419859607) (lf 8855139800492854706200) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416524441) (lf 7822347324439237607470) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 108862658322502) (lf 8120901705) (lf 8120901705)) (node (lf 3408145) (lf 1125990076326559758) (lf 3408145) (lf 3408145))) (node (node (lf 87421577519247) (lf 9297870667660967264284) (lf 87421577519247) (lf 87421577519247)) (node (lf 499769) (lf 9372062984415078187066) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 141300801060938) (lf 6376087631) (lf 6376087631)) (node (lf 3490121) (lf 134154512121876) (lf 3490121) (lf 3490121)))) (node (node (node (lf 6198790635083801870468) (lf 981902379597906006) (lf 134151560003622) (lf 6198790635083801870468)) (node (lf 1053944579064430763) (lf 6862963501421172195358) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1679437) (lf 725162012774154252) (lf 1679437) (lf 1679437)) (node (lf 138554170245292) (lf 7305676339897124077576) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 7600770206283894702214) (lf 9150368766067990708240) (lf 9224263843047671382058) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 9371846801737359360040) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 10805493780) (lf 185823237144659) (lf 185823237144659)) (node (lf 16980598973) (lf 7748398199865981878284) (lf 16980598973) (lf 16980598973))) (node (node (lf 972878685320454280) (lf 7895963151853741735960) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845889723) (lf 9150666020136072118318) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978075) (lf 765703206922960934) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244315) (lf 909805197973864462) (lf 3244315) (lf 3244315))) (node (node (lf 1319071) (lf 7527055294175667142684) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 9372062994310682837068) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 1126015366369067090) (lf 17114587343) (lf 17114587343)) (node (lf 3424597) (lf 134151425671190) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1409359877) (lf 3375473) (lf 945838392502534166) (lf 1409359877)) (node (lf 100616656707719) (lf 7822257242551085383708) (lf 100616656707719) (lf 100616656707719)) (node (lf 1468220762757857351) (lf 9372081013107238862932) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 6272523563778688778248) (lf 1777873) (lf 1777873))) (node (node (lf 42334217707533) (lf 6420169578360718196752) (lf 1126010968523882570) (lf 42334217707533)) (node (lf 11611185293) (lf 8043618172535514284062) (lf 11611185293) (lf 11611185293)) (node (lf 52232104534087) (lf 1157562552583929868) (lf 52232104534087) (lf 52232104534087)) (node (lf 138555110105268) (lf 6124958620587021942796) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 7674638256168252833928) (lf 9371846788543219826704) (lf 1098993771087544390) (lf 7674638256168252833928)) (node (lf 65424767508503) (lf 8043618180232095678508) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587207) (lf 141303619960854) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105599) (lf 90169483100174) (lf 2105599) (lf 2105599))) (node (node (lf 981886983952621706) (lf 8855337958876459368472) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107357) (lf 9371900852629469298742) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 909820594022334506) (lf 138003407790235) (lf 138003407790235)) (node (lf 3506473) (lf 111061680865300) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 7748380193164053757978) (lf 11208417415)) (node (lf 92919941079177) (lf 8043699236229295472668) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 17247879201) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711999689) (lf 945830694041583624) (lf 16711999689) (lf 16711999689))) (node (node (lf 95118293049477) (lf 6862900443329807499280) (lf 765703204037279782) (lf 95118293049477)) (node (lf 96218744414351) (lf 8855392005370522796062) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 1157536164438687758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114361) (lf 738672811656265740) (lf 16712114361) (lf 16712114361))) (node (node (lf 1252047977422454807) (lf 9298239956233342550032) (lf 137455329034350) (lf 1252047977422454807)) (node (lf 3825639449) (lf 7896044228741662457902) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 88521021702170) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3449251) (lf 7305604285601620901902) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615939724) (lf 6346391615862070296604) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 9298086856935755857978) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 108862456578118) (lf 14832853205) (lf 14832853205)) (node (lf 3506497) (lf 945849385739436052) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 1098989370088177690) (lf 110510650499207)) (node (lf 1342104577880981547) (lf 9372026939125384740892) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459019851) (lf 909815644542287880) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846250155) (lf 90169081184264) (lf 16846250155) (lf 16846250155))) (node (node (lf 1216014783430770703) (lf 9297915697060171284496) (lf 9224317884044176670758) (lf 1216014783430770703)) (node (lf 7583703085) (lf 7822239234749645635624) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 91270269943828) (lf 14027448521) (lf 14027448521)) (node (lf 1144052860663316666) (lf 90169349685260) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 13745439023113) (lf 6420178589958019465240) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232299) (lf 9150512897748741242926) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384969) (lf 115459728089170) (lf 14564384969) (lf 14564384969)) (node (lf 3522833) (lf 7748380186566983991310) (lf 3522833) (lf 3522833))) (node (node (lf 105014031999119) (lf 7379454319987958022172) (lf 105014031999119) (lf 105014031999119)) (node (lf 401441) (lf 9371873840927309676616) (lf 401441) (lf 401441)) (node (lf 8523604055) (lf 141303620386890) (lf 8523604055) (lf 8523604055)) (node (lf 3244363) (lf 137455329034260) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7379454317793767399558) (lf 5756068777307456864272) (lf 909820594223661098) (lf 7379454317793767399558)) (node (lf 1417261) (lf 7600842271570151194654) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 90170759151628) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856700463) (lf 1098971776693911560) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7600842271574514024582) (lf 7600869285471334072336) (lf 909820591136653354) (lf 7600842271574514024582)) (node (lf 12483739828) (lf 9298086847040151207976) (lf 12483739828) (lf 12483739828)) (node (lf 981902380739748034) (lf 1157509776696098838) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827243729007) (lf 9224137725765430362124) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 50031738724379) (lf 7895981166252251250712) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845856939) (lf 9372080992216517935150) (lf 16845856939) (lf 16845856939)) (node (lf 67626072694811) (lf 909818394999078950) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375389) (lf 78073245319182) (lf 3375389) (lf 3375389))) (node (node (lf 99517413531813) (lf 8855220867485170778140) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105521) (lf 8855401038958056620110) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 10805493870) (lf 778329) (lf 778329)) (node (lf 3359063) (lf 7453232285785140805654) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 172037) (lf 3482023) (lf 747687708432056346) (lf 172037)) (node (lf 819750800968704134) (lf 9150422815860589019164) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 179226167328839) (lf 9372026971011221946454) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 1098955284019249160) (lf 1712289) (lf 1712289))) (node (node (lf 9887797121270329483268) (lf 7600761199080276983824) (lf 1126015366570393682) (lf 9887797121270329483268)) (node (lf 26941189349415) (lf 9371783745845017919518) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 1157507577135939598) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511255) (lf 639588120282644492) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46732801155093) (lf 7822347307946563190800) (lf 134153707110470) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 8043708252224643252268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 90170759266330) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 78072707710990) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025421) (lf 9371864807339775852568) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091061) (lf 9298122883533751631926) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 93469293789226) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260715) (lf 11006820372) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3187075) (lf 9224119719063502241818) (lf 1122313)) (node (lf 101716168335497) (lf 8043708243428550230044) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101460473106039095304) (lf 1157503178686709768) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712081577) (lf 675614718278418440) (lf 16712081577) (lf 16712081577))) (node (node (lf 6346382602072256233604) (lf 8043492064049366286352) (lf 891803993067012134) (lf 6346382602072256233604)) (node (lf 855780697969082534) (lf 9371927861033094037534) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 999912930287337614) (lf 141296774529038) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69827377979483) (lf 738675010679554060) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118207768879239) (lf 5829873772398985314328) (lf 118207768879239) (lf 118207768879239)) (node (lf 8120639513) (lf 9371783754641110941742) (lf 8120639513) (lf 8120639513)) (node (lf 999917328870719638) (lf 88521021767706) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3383707) (lf 747687707626749966) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915351) (lf 7379409283991684235292) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292335) (lf 9298122885732774887482) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 141303620354118) (lf 14832804045) (lf 14832804045)) (node (lf 3293509) (lf 1125993373518610452) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110510650499205) (lf 3408255) (lf 84670315085850) (lf 110510650499205)) (node (lf 163831125229611) (lf 6715371534432717832222) (lf 163831125229611) (lf 163831125229611)) (node (lf 120410282221707) (lf 134151224229896) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772262573) (lf 6272640657369000624136) (lf 15772262573) (lf 15772262573))) (node (node (lf 113810124972175) (lf 7895981161854204739600) (lf 134151559626790) (lf 113810124972175)) (node (lf 11879702701) (lf 9371765736944066543656) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 141300532297748) (lf 16174948557) (lf 16174948557)) (node (lf 2072701) (lf 7453232280287582666764) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 7600770210677578252312) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924883483) (lf 9298113871936450363438) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885013) (lf 16375906465) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 9224119712466432475150) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843104918) (lf 8043537106642709839900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564857) (lf 9372026963314640552008) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 1157562556744679498) (lf 8523603999) (lf 8523603999)) (node (lf 3391821) (lf 693636813369327638) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11476770955) (lf 6862873421732043227152) (lf 93469495181354) (lf 11476770955)) (node (lf 1351112876781576204) (lf 9150368773764572102686) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14832738507) (lf 1157518572118163468) (lf 14832738507) (lf 14832738507)) (node (lf 1648379043718479918) (lf 891787500392595464) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 26939175854089) (lf 9297978747454954586128) (lf 945849388155682858) (lf 26939175854089)) (node (lf 1482805) (lf 9298113868637915480104) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1157516373765963798) (lf 1744981) (lf 1744981)) (node (lf 115457138711704186097745982) (lf 1098987170125365260) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1270064576834273307) (lf 8855220865286147522584) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094124085) (lf 9372026952319524274228) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 91270270533670) (lf 138003542139091) (lf 138003542139091)) (node (lf 3359007) (lf 891795194289242132) (lf 3359007) (lf 3359007))) (node (node (lf 98967590600869) (lf 7379508363183486566428) (lf 98967590600869) (lf 98967590600869)) (node (lf 1663171) (lf 8855419053356566134862) (lf 1663171) (lf 1663171)) (node (lf 1056849) (lf 16375881846) (lf 1056849) (lf 1056849)) (node (lf 3408225) (lf 747680009434742806) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1597573) (lf 3539297) (lf 765694407407386646) (lf 1597573)) (node (lf 30239724216359) (lf 7822239228152575868956) (lf 30239724216359) (lf 30239724216359)) (node (lf 598021) (lf 9298239990318203011150) (lf 598021) (lf 598021)) (node (lf 1827025) (lf 141304023384186) (lf 1827025) (lf 1827025))) (node (node (lf 11476885643) (lf 7895891089861657165840) (lf 134153707487302) (lf 11476885643)) (node (lf 11611234469) (lf 7600869293167915466782) (lf 11611234469) (lf 11611234469)) (node (lf 990906280989769868) (lf 1157540562351046668) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974481) (lf 1098993766926794760) (lf 1974481) (lf 1974481))) (node (node (lf 79724190736521) (lf 7527172381168909221904) (lf 1126034058670719018) (lf 79724190736521)) (node (lf 12685058213) (lf 9298239969427482083368) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771155) (lf 909815645481811990) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153061709118423230) (lf 909804098462236684) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120407194820747) (lf 9371765728147973521432) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094074909) (lf 7896134305132256542774) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 141303620091942) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 747682203089190932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 90170289143834) (lf 9597689991)) (node (lf 1384489) (lf 7822320292945868685340) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 9372081016405773746266) (lf 127007083520135) (lf 127007083520135)) (node (lf 15705358530) (lf 7305550239107557474312) (lf 15705358530) (lf 15705358530))) (node (node (lf 112711552835723) (lf 9297861653864642740240) (lf 137455329378426) (lf 112711552835723)) (node (lf 61026049810447) (lf 8043699237328807100446) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 747686058359308302) (lf 114912858300559) (lf 114912858300559)) (node (lf 1684415537923153974) (lf 891789696731086860) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10182981059645284720644) (lf 9371873810140984098832) (lf 134153975545930) (lf 10182981059645284720644)) (node (lf 12819292311) (lf 9371756733043346669614) (lf 12819292311) (lf 12819292311)) (node (lf 119311441748119) (lf 1157518573057687578) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 7453160223793056235534) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280076) (lf 8855401009271242670104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341883) (lf 9372080996614564446262) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 141298653642794) (lf 8389369947) (lf 8389369947)) (node (lf 3391797) (lf 945847186716147732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40134926016521) (lf 3309947) (lf 1098971777901871130) (lf 40134926016521)) (node (lf 101716168319113) (lf 9371900838335818137628) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399305) (lf 725164211529007112) (lf 14027399305) (lf 14027399305)) (node (lf 131956832010408) (lf 693629116787933192) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 7527046286980976582788) (lf 6641584550441164013584) (lf 909818391576526886) (lf 7527046286980976582788)) (node (lf 1450033) (lf 7379481348182792060968) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 1125988427059118094) (lf 5436465169) (lf 5436465169)) (node (lf 1702428837122097210) (lf 1098962980869193740) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 118209782145159) (lf 7822122132363240767512) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622761) (lf 7600977388355065577518) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 141298385584166) (lf 5973385289) (lf 5973385289)) (node (lf 3211535) (lf 90169483837454) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798358) (lf 8043492070646436053020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 9371927876426256826426) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 945866983227408458) (lf 16980353181) (lf 16980353181)) (node (lf 3260743) (lf 111058056986644) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110511187435657) (lf 927848737299611694) (lf 909818395200405542) (lf 110511187435657)) (node (lf 102816082649227) (lf 8043537107742221467678) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634004080183119200394) (lf 725157614727577612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 138554573144268) (lf 1098969577670623240) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 113810124955783) (lf 7895990169053459496976) (lf 891806192090267690) (lf 113810124955783)) (node (lf 11879686289) (lf 7896107275837910876200) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 16374833172) (lf 1728595) (lf 1728595)) (node (lf 1711438235534327868) (lf 9224119711366920847372) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 972865490711134344) (lf 6862945483724127797272) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001394393243) (lf 8855419035764380090414) (lf 138001394393243) (lf 138001394393243)) (node (lf 9150562459341049888920) (lf 17248321654) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3490073) (lf 891790799464349710) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 8043555121041219354652) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 9371873843126332932172) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 141303620452434) (lf 14967038159) (lf 14967038159)) (node (lf 3293523) (lf 909817294749253654) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 106661890015364) (lf 3285391) (lf 891795196973989910) (lf 106661890015364)) (node (lf 161631833538599) (lf 9371765730346996776988) (lf 161631833538599) (lf 161631833538599)) (node (lf 1459212463857270788) (lf 9371927890719907987540) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1810641) (lf 5682227753418909384712) (lf 1810641) (lf 1810641))) (node (node (lf 1155085) (lf 9371630615761105649680) (lf 111061681160266) (lf 1155085)) (node (lf 11879686285) (lf 7527109338470707314718) (lf 11879686285) (lf 11879686285)) (node (lf 61028331806791) (lf 141303619878924) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905641074869) (lf 639588114242846732) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674566190327676371080) (lf 8043681215233716191248) (lf 909835984299442246) (lf 7674566190327676371080)) (node (lf 134702859460773) (lf 7527055302971760164908) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184283858) (lf 88520753266710) (lf 134155184283858) (lf 134155184283858)) (node (lf 1056893) (lf 76973733691404) (lf 1056893) (lf 1056893))) (node (node (lf 981871590655615114) (lf 7822320290746845429784) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107741) (lf 9371873831031705026614) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 1157562554328760358) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326247) (lf 91270471270420) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3375481) (lf 6272640667264605274138) (lf 10134610055)) (node (lf 1333096279248805896) (lf 9371846795140289593372) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 7896134315035445444742) (lf 88520216551438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712081639) (lf 747672307484491784) (lf 16712081639) (lf 16712081639))) (node (node (lf 95118293082253) (lf 6420178585559972954128) (lf 7748398214159633039398) (lf 95118293082253)) (node (lf 97318524510351) (lf 8855364983772758523934) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 891801246435426318) (lf 122609439694991) (lf 122609439694991)) (node (lf 1693423836756623416) (lf 134149813993484) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 47830836387863) (lf 9371900831738748370960) (lf 134154512416850) (lf 47830836387863)) (node (lf 3825655849) (lf 9150404811357684154414) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 1157536165243994138) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 9224047654872394416142) (lf 3326211) (lf 3326211))) (node (node (lf 846764701413228684) (lf 9372026936926361485336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228243487) (lf 7896134307331279798330) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1157536168196784198) (lf 6241820701) (lf 6241820701)) (node (lf 3408193) (lf 1125991174495322132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152083120300036) (lf 3416479) (lf 1098987171064889370) (lf 9740205152083120300036)) (node (lf 6789194545579406164104) (lf 9298140883638609985564) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290627659) (lf 765700456466169864) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925323) (lf 891802895300214792) (lf 1925323) (lf 1925323))) (node (node (lf 43433863553039) (lf 7895963147455695224848) (lf 945847188595556390) (lf 43433863553039)) (node (lf 7583703087) (lf 9371729708147047514152) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 141297579147284) (lf 5436416017) (lf 5436416017)) (node (lf 138004481663163) (lf 909817294078165004) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 963870386017198214) (lf 9297861658262689251352) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16711622825) (lf 7896134300734210031662) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 141300533067846) (lf 5973286937) (lf 5973286937)) (node (lf 3440913) (lf 6272640660667535507470) (lf 3440913) (lf 3440913))) (node (node (lf 105014032031895) (lf 9371657643955939688476) (lf 105014032031895) (lf 105014032031895)) (node (lf 499761) (lf 9372080998813587701818) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 134153975185441) (lf 8523604059) (lf 8523604059)) (node (lf 3539273) (lf 16375463956) (lf 3539273) (lf 3539273)))) (node (node (node (lf 7379382255801213173892) (lf 1144034165206794330) (lf 91270471925798) (lf 7379382255801213173892)) (node (lf 1053937981860438154) (lf 7527046288075924013086) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436448843) (lf 1157507577001721868) (lf 5436448843) (lf 5436448843)) (node (lf 138554572898476) (lf 7453250292487068925960) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7600842263877932630150) (lf 9297942718657935556624) (lf 7748542331546732412970) (lf 7600842263877932630150)) (node (lf 16174686353) (lf 7822347321140702724136) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 137449758998548) (lf 185823505580115) (lf 185823505580115)) (node (lf 16980549821) (lf 765688909849247756) (lf 16980549821) (lf 16980549821))) (node (node (lf 1269787) (lf 8043537104443686584344) (lf 1269787) (lf 1269787)) (node (lf 138001528610987) (lf 9298239972726016966702) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626341195803) (lf 1157518573862993958) (lf 67626341195803) (lf 67626341195803)) (node (lf 3277083) (lf 9224281842053018107918) (lf 3277083) (lf 3277083))) (node (node (lf 1319069) (lf 7600842270470639566876) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 9372081008709192351820) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 1157562557281550418) (lf 14966972575) (lf 14966972575)) (node (lf 3473749) (lf 90170020773910) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 73733) (lf 3408241) (lf 134150485819414) (lf 73733)) (node (lf 127005875314855) (lf 7896044218846057807900) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468220762757857351) (lf 9298140915524447191126) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 7305541231908302716936) (lf 2105561) (lf 2105561))) (node (node (lf 42334217805837) (lf 6641530507245635469328) (lf 115459727671378) (lf 42334217805837)) (node (lf 12684992653) (lf 8855274911780210950174) (lf 12684992653) (lf 12684992653)) (node (lf 61028197556295) (lf 88520215658510) (lf 61028197556295) (lf 61028197556295)) (node (lf 136355885252788) (lf 6272532573176966791180) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 15944596496389) (lf 7600977371862391160848) (lf 134153707044934) (lf 15944596496389)) (node (lf 65424633159703) (lf 7527172396562072010796) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 88520753332246) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105597) (lf 747675606019375118) (lf 2105597) (lf 2105597))) (node (node (lf 1286173) (lf 9298059816646293913624) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 8043744286519220420662) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1157536166317735978) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522857) (lf 115459727441940) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 747682207921127450) (lf 13355901063)) (node (lf 11342766245) (lf 9371864809538799108124) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 725156514947497992) (lf 1646665) (lf 1646665)) (node (lf 16711999657) (lf 134149545558024) (lf 16711999657) (lf 16711999657))) (node (node (lf 112710479093893) (lf 7379409277394614468624) (lf 9224137740059081523238) (lf 112710479093893)) (node (lf 105015105904783) (lf 8855419026968287068190) (lf 105015105904783) (lf 105015105904783)) (node (lf 936862535504150670) (lf 945844441963970574) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641107641) (lf 7305586270103599759372) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1252047979033067543) (lf 9372026932528314974224) (lf 137455329034358) (lf 1252047979033067543)) (node (lf 8120639541) (lf 8043618181331607306286) (lf 8120639541) (lf 8120639541)) (node (lf 999917878962176150) (lf 141297579835418) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3482023) (lf 7453178238191565750286) (lf 3482023) (lf 3482023))) (node (node (lf 990895282853224588) (lf 6420178592157042720796) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325103) (lf 9371873833230728282170) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 141300532625478) (lf 14832853197) (lf 14832853197)) (node (lf 3522881) (lf 93465870680084) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261111943) (lf 3539325) (lf 909811795043631130) (lf 110512261111943)) (node (lf 1342104577880981547) (lf 9372062967922403770396) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410416455883) (lf 945844441561317384) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 134151425556488) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431691) (lf 6420241635954756255760) (lf 134151559561254) (lf 113809185431691)) (node (lf 3288670225) (lf 7896026211044618059816) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 93469293232148) (lf 16174948559) (lf 16174948559)) (node (lf 9372081034554964132026) (lf 1125990076192342028) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 31337759301653) (lf 6862900447727854010392) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624059232283) (lf 9298086850338686091310) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885015) (lf 141301338374226) (lf 16711885015) (lf 16711885015)) (node (lf 3178773) (lf 747675610851360782) (lf 3178773) (lf 3178773))) (node (node (lf 122606218043535) (lf 7600815248872875294748) (lf 122606218043535) (lf 122606218043535)) (node (lf 1056817) (lf 8855392028460266979400) (lf 1056817) (lf 1056817)) (node (lf 6376054815) (lf 111061479899210) (lf 6376054815) (lf 6376054815)) (node (lf 3260747) (lf 137447141720084) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7379454317793767399556) (lf 5829855753602429288464) (lf 945849391242690602) (lf 7379454317793767399556)) (node (lf 26941055131661) (lf 7895990176750040891422) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052440094493458444) (lf 141298251169804) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826438094895) (lf 765686711362863112) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 9371756716550672252944) (lf 9224281857446180896810) (lf 1187857)) (node (lf 1491124) (lf 9371873823335123632168) (lf 1491124) (lf 1491124)) (node (lf 117661972979906) (lf 90170759233558) (lf 117661972979906) (lf 117661972979906)) (node (lf 69827243728991) (lf 7453376395475658784780) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 50031738740763) (lf 9371720692151699734552) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845856923) (lf 8043618184630142189620) (lf 16845856923) (lf 16845856923)) (node (lf 67626072629275) (lf 1157536166049300518) (lf 67626072629275) (lf 67626072629275)) (node (lf 3391773) (lf 134149949014030) (lf 3391773) (lf 3391773))) (node (node (lf 95119098552453) (lf 9297942725255005323292) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105505) (lf 9150548944137946316878) (lf 2105505) (lf 2105505)) (node (lf 778273) (lf 17247944814) (lf 778273) (lf 778273)) (node (lf 3473755) (lf 7748380190965030502422) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 9463472261) (lf 3506545) (lf 765702106941571098) (lf 9463472261)) (node (lf 1035927981531660455) (lf 9297996768450533867548) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118211393167559) (lf 9372081014206750490710) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 630578722541502472) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 9887797121271134789636) (lf 7822122127965194256400) (lf 16375906414) (lf 9887797121271134789636)) (node (lf 26941189316623) (lf 7600959365160463040542) (lf 26941189316623) (lf 26941189316623)) (node (lf 61029271330831) (lf 725164211931660302) (lf 61029271330831) (lf 61029271330831)) (node (lf 69827109511223) (lf 1098956383799328780) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46731190509573) (lf 7896134284241535614992) (lf 1126034060549767238) (lf 46731190509573)) (node (lf 12416639143) (lf 9372026947921477763116) (lf 12416639143) (lf 12416639143)) (node (lf 65426781003799) (lf 141298251284506) (lf 65426781003799) (lf 65426781003799)) (node (lf 3195139) (lf 134149948211214) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069837) (lf 7896134288639582126104) (lf 51129237069837) (lf 51129237069837)) (node (lf 12684992669) (lf 9371927874227233570870) (lf 12684992669) (lf 12684992669)) (node (lf 9224362949183415074970) (lf 141298653577258) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309867) (lf 137449960325140) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541129293829) (lf 3195259) (lf 7305676349792728727578) (lf 22541129293829)) (node (lf 12416524455) (lf 8855364982673246896156) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 88519813005320) (lf 14027399367) (lf 14027399367)) (node (lf 16174882985) (lf 738675010411118600) (lf 16174882985) (lf 16174882985))) (node (node (lf 7526974222789667537028) (lf 8855148803294062952464) (lf 1098987171870195750) (lf 7526974222789667537028)) (node (lf 792729753094504590) (lf 9298239963929923944478) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1712209) (lf 134151224279054) (lf 1712209) (lf 1712209)) (node (lf 69827377979451) (lf 6125012663782550487052) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782161559) (lf 6198808653873847435288) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 7600959373956556062766) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 141297579900954) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 765702106136264718) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870927) (lf 7526983236581629083676) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 9371909862027747311674) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 108862456643654) (lf 16980353237) (lf 16980353237)) (node (lf 3342661) (lf 909835981346619412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92919001325701) (lf 3473791) (lf 134150754320410) (lf 92919001325701)) (node (lf 102816082665643) (lf 7379454321087469649950) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206375243915) (lf 141303619846152) (lf 129206375243915) (lf 129206375243915)) (node (lf 16980517069) (lf 7305658325498614562824) (lf 16980517069) (lf 16980517069))) (node (node (lf 113811198713999) (lf 7379481334988652527632) (lf 1126034058402283558) (lf 113811198713999)) (node (lf 11879702697) (lf 7379535391378320605224) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 111061479538708) (lf 14027432081) (lf 14027432081)) (node (lf 1711438235534573660) (lf 7748380185467472363532) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 84628054252200188107210760) (lf 7895918115857467949080) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107371) (lf 8855401021365870575662) (lf 12685107371) (lf 12685107371)) (node (lf 14564368537) (lf 17248977060) (lf 14564368537) (lf 14564368537)) (node (lf 3293463) (lf 7453250295785603809294) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104910) (lf 9297915703657241051164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564849) (lf 9372081006510169096264) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 141301337931858) (lf 14967070935) (lf 14967070935)) (node (lf 3359055) (lf 1098962981540282390) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624254603) (lf 7379382255796850196496) (lf 1125993376337838122) (lf 13624254603)) (node (lf 97318390292645) (lf 9297942726354516951070) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 891801246301208588) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648386740299874350) (lf 1098987169856929800) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 44531361882121) (lf 9371765723749927010320) (lf 9224317886243199926314) (lf 44531361882121)) (node (lf 169328817668149) (lf 9371900844932887904296) (lf 169328817668149) (lf 169328817668149)) (node (lf 5973385299) (lf 765700457405693974) (lf 5973385299) (lf 5973385299)) (node (lf 115457138711701987074490430) (lf 891789699952721932) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1270064576834289691) (lf 9371729699350954491928) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124077) (lf 9372080995515052818484) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439131) (lf 141298385141798) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408159) (lf 945838390622994452) (lf 3408159) (lf 3408159))) (node (node (lf 94569275629700) (lf 8043591149838238384156) (lf 94569275629700) (lf 94569275629700)) (node (lf 1728707) (lf 9150566958536455831630) (lf 1728707) (lf 1728707)) (node (lf 663585) (lf 17248977014) (lf 663585) (lf 663585)) (node (lf 3440993) (lf 9224119716864478986262) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p37251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c541f5861107ee06dc50788690c3618246478ceb033234ec6af92a90e4a4a9c0078dbd0102022466084b51baa12645c7472599d61c541f5861107ee06dc50792b11abe4aa46478da30032186c1fa80010e461c9417d879b06a6096c13a809103fe23fc0298114a5631c541f5861107ee06dc5078c8f19d6066469d92af86e60bea956c61707ee0fc40b4802902d94aae30883f707d606da953c71510d218441fb83eb19d606dc50792a7001e357c954c7150c2e0fdc1f8919b00422e540b6811b130d4a9e64787150c360fdc1fa83eb2552021c040862d02224a9c11188ff046a024414c8b12a553361c38a83f507c6021c0408da319820aec1518b30a54f330438a861b07ee0fd462f811301f223fa952c37705f54a8e6e284971bf54a860408194a53f13c494ec0010fca203c393529b86ee063294cc1cd031d4a5e8ab87e2a52b013c3c2c7850e7f20f439f5293800a18441fb83eb031e4a4605481b6a2ff1c5c38a917f0da147763c791dd08354a3e2979280a51b00dc940528b8102003a944c57109dd4a1e6f9917b1ab54a1638d87170ca2199a941c7150bda187a4f4c2e503ea093a4f1c9e307060dfc4f449e393c60e3450f45cb8e22150c2e58600a5030fec21a527f89b6112a93ec3e30c12077a93dc07b018149e60f781b2a4ef13dc2cc4955819e03344aa52758f86106a939c5bd090d334e6698cd107f149c64ae80cb12f549be3d783d8953f2a7c06780cd14e52a7e54f80cb167d49b63158224a4d70fec210800ea4d308ec196526780f602f2932c73b100d498e39a8832958b2b741d88ac4a4c307bc2e280bb03691fae42787ea90071ce4401860090b3216c42c475b90821d6a92fd09d0ae6425292ec84f0f4d496e3f1876d904e1db292cc64d0cd9495e1b69255864a0bea929c2e5073207d463bcc7718ea0fe2928c2e5073207d414c524f9ad235ac1fc524d83e248e430b83f8a497195431352498c5a189a923c39905ca0fe20b2c1f102c9491624c8418a48735b46b783f8a48318ac31351cba3961d6a91fc76f101e1e7291ec46d08a548ee00a8f9499b3335c66c83f8a2eb11448ba825aa47307c40b541db83da0ee40ed47478e8e21043e95237a3961e1a91ac45324671f543f152318ee248be3fc8846a45b0354915d2210f8948a600a80131d61489e8a287d2a39f14748e7841aa44b195c313522381aa1e24910c8270e91487e19f832ca43b0a6c90b521b87fa195c23546ff8e1a175437f521988321f0c39087d308a1485e32a837504e548563a487250f12082a216c3fb0859484e38686fea4231c4c341920f87b2206c40e87b2a41b213c40b520b8fc6210e4138842a41301f414280bc8feb216c3fa5207902a1f7e42d87dea40b45d422952038f161d76407875ca4031c6c38b8715181a19cc60351ff854a0aac65651fd8aea474a8fdc61b07ee0fd40598110a3af475c20c51f98ff21f22398c78f09e21cc43f451f7854609728fac02701d947ce00c91f1a37a00048f7d18b0ed947b60dc817ea3d71cc43d051e98f3e1cb6000872d0e55479e22a91e5a2ea09728f1d16908314786398878ea3bf1e3c20e91dd8e621f2a8edc8410e8d476638d87190c86191421b82270832082c8ebc7c90ff21e328eac7c30e421f4c22a51d38a36474620e91cf89e247363e191cb90821f823eac8270fa946e638b87150c9a1b448dc86110c1245fc2cc91c987fa470e3268626a37345fc8dc91c31bcd46e632687170e2a1b4c1ba861122fe1c6430b91b90a161a4a8e3c2990cd146e66f983530ad2368c89f879b0e4a1f8c8dc84f0a38b066400c809ea3631c6c38b91b0a3871c5c38c86932383185c308850a8ed7066400c817d02521dac8dfc83d0ead46f60cc817ca37719dc3398b88a37337fc28d86291b7946de3fc87e6a36b097c33451b3901e1f928d8c2870cd146be38d8717235b115c33351ab844e08328d4c2a504b1469e155820ea34b37dc24b8dc0a347066400c8128a2ff19342c787170e2a1b4c1ba917ea3430474675519f8e361c6430d86170c524676225864aa337185c3088510a333003c1318202a32f066409451958c5212ca8c9c83d0e85464638d87170ccd463e229918d80021f548c5c8270e45461e02a8112a2ff0d4c2b4871b0e2e45fc6cf91870ccd4626083802700f203ba8c3cdcd0e361c5c23684530fb21cb43cf825b230709d4334517fa2ee1c6c38b866708da15a41a983e3040a0fd415e917f0e4a1e243e291830ad211b489f879f0e5a1f6422986291bb20a9438d87190e2a36bc8a6820b044e192c21b841b0d4246163518b72a3070d4c8bf87250f8a1e2430d86091b2e18a42598d93092e107420c84370e361c6438a8da70c96089c10686a323031a84605517f8f361f5489f84531b2d45f603c9170a2f71c6438b830b0d2945e68b98454a2ef0ffc31351758f3e45ce3fc87d8a2e300cc007516f892e45b622a916b883a45a68ac87d28f7720f43dd516784ea09628b2c06102d9458e017800ea2c301e48afc027001d457603c800ea2b7451c12e515990821f0a8abc8270f35455669b8dcd0ae6377a8a9c20f0e4a1e228a8cc030ce62ff28a7c52f09f54536152914ba27e452610791478f3245164208786a287125c20e51419a220a94680513f854a097289ec2a5041d44ee6ef82a51af544e626682d90d05) (ReplayFast.packedGroup 6 0x9c014802d005631141618b70988b1c5438d860907c60fdc0f08ac1037e26bc06587751939109638a871b126e06fc4d7842524d62f740228c45187a314c38d87150c36182425d8c5b093a3022622c02f00621dd4622526b8e2a1c6c0df89af126e109469dc6170c36112a3f8c3f507c6084e10982c2884b0024001871b0e2a1c6430483f707c600dc01981e1158218a42128643183a49ac0978c09019a32723bec765106a1d3a3bac71b0e2a185c30483f107c614ec1968c1d0262015a215c7390fe1109638d87150c360fdc1fa842b005a1094604811317ba24dc02280cd187906fe95681be838f1cec3d541bfa5ca4b8c095808f0e361c5443887190e2e0fdc007807d00f201ec03f92b924fa295456081bf1a76015c09f8c1d0bae071c0b88bcb05e21a52371c2a71afd071e38b87150e3630ac1c785b303ce1c2c1f583e3034e1dd43bd873d0e721df442a81c70dc60e9435d837b179534ee38b87150e3630ac1c785b303ce1c2c3088609075634ec0d387750ef61cf439c877d10aa071c37185d10d7616746114d3b87561c5438c871b18520ccc38b8c2b071e16cc38586110c1205cc611859d0d7646e437183191096216e42d87a8837f1c5c38a871b18560e3c2d983f724fa2b04095871918521c2c30886091a7633040b981bf1846167435d91b90dc6361c42583290e7a015c3d4833306314b9630b83f707e2007c0b652b98c220fdc1f592b8a5c70fdc1f8861702d14b864028766a5bf0b3c34252dd9ae6364c1528db6a5b3021496c52db8b66180296cc031001d4b5e38c87170d254b5638d87170cd137fe38d87191bfd4b4e30081010e6e2002968ca370ff51d463b288350ffd1cde39b8750a59f1cf43be81c8a59b205451bc85b0ef906a60b08a370351208e4208822a59701ec93e52c98142003a963c7190e2e1c5461686a1183d4b1630086b124c61ffa961cb750cea3032926c3f507e20fac1f1802b006a49328ced2bf0e361c6430b861b23394b0638d87190c954afe38d87190c36185c1fa83f1049e112c31586428f4f0e2418086b10f4e213c41852bd8e361c6431582410c894aee02d805d0c95483639d8754871b0b541c6827d0d0a1e8e90687a2a57301ec0d952b787b21ec495ac73510661ac2953c70b10621ac24cec71b0e3218ac11b86449237267448d87170e3619bc38c8beb03ea2fb633386210c89267648d899d0e2e1c6c3378bad17d60a1c10082371be6368c38a83f507c60af46c382a516952fae38b871b254e19ba5d6c7190e2e1a5251bc777109e1d8a48dc7170e3619bc144808f0e2a2fac385861b0c120fd41f186670c9a193c5d68a37015e246c0f582db09a21a1440f87390ea6040406482c109722d2c0678be6975b1c5438b8bef0e16184430483eb07c6079c2d9838f0dce215439c877b034e05bc1bd859d175a05d45f44b7b8e6e206a4cec7170e3619bc38c871517da2fbc385861707ee0fc45bd80b5146e007c0b6899d2567154419e886896f71c6438a8bed0e2e2fbc38586170c220fdc1f883eb254e00840fd8b7b02da06dc19b899d146e154443452a787ea0fac94282989bff190c5d2c71b0e2e2e7e3108668972b014c0074b8f8e761e5a5c2d2ad001d2e0e297814e95bb022400747218c2e0fdc1f8816c8a930b6c268810480af1c5438c8ba50c2e184439080570a92142c5ca4a0f8aee37224c3c2db09a21a1247fc3890dcd015e38d871700ae199c33487150c220fdc1f588ff141e02ec0db48ff8e2a1c645d2871b17461c5c5d3870b0c2e0fdc1f885b3071e1b9c434884d07a20cec19e873315ba261c40b816d0d0a01ac2668b8290d30e3c2d986b10dce20c43c9c84f10991c8638a871b17461c8456e82d90e322e9419d870b0c2e0fdc1f887930d6217ec2a88685130e20640b68735007a1e4411747298c360fdc1fa87288f37467c32247938e2a1c6c5d182d90e322e9419d871700ae199c334870b0c360fdc1fa8833106e1cd439b88190f261a1411784d1007a23fc394c0b302291c8638d871700ae19a438a88690e32089c39486950c4e07d417d83530c560fd41f883eb07c6351c6b3917f0e42493a3b4c7f90f791ca638a822700ae21a431382fb06a618ac6c38dff22fe381c390c20d0f0e1e2c3908729107e20a436486ab0ad2144c27d47258c72189a1e7c73b0ed1015e3cd87250e321c5c328864d1abe1a4c310871b0c2e184432286430a16023c38a886907d60f8c17d837b00f60f3c02b806380c6003a1e7c16f0e2a1c645d28717174e1c2c30d861707ee0fc40b6844b130e07a419e85510d6220c441987330e6a1ddc4268819079e06145078b138b660e3c0d343cf8e2a1c6c5d18717174e21a43858b9f09f6169c20f86e7171e0f3c26286848f3719443cd87258e4a1c5438d8ba30e2e2e9c385808f052a2c4c16a838d04fa1e8c3d287330e6e205c42986e70bf21a12392d2a70c9e1c5438c871b17461c5c5d3870b0c3618441fb83eb036e283c2d9838f0dce213439988170e4a1a4c939866f170a07d42648add25630b6434252a78e321c5c34a92a70e494aa60ba86c11a854a9e04787150e362e8c38b8ba70e16185c3088d5f052a2c4c16a838d04fa1e942888737172a214c6eac5ad0dcd1e6e38b871b0c3618441fa83eb05321e6a647c71b0e2e186c308879b8cd219bc32784868e4b)) (q (ReplayFast.packedGroup 6 0x20cc41a87ff03d221cc02a861107d62f2c0508beb083e303426286930a1613cc613800f0b9a01ec30081b30b5229625f5cbcb01421c5438b88730c36182421a800f00fe01e425c4bcb9a762e0e38b871907e21c6c32586430c561a544f48dfe96fb14ec3bd4b0b86760cf4586806b1361215612782648f5f1dec5d347a98a5e052a050c0a1191d1dee38b8715258e1ebc60f40a181421ea222dc4fd0d2510960f4833d0aa210940ae41a58b660e3c37381a510aa20143bd443587f618a421a42658e361c6462240a184ca0284143845a8f5f04c468c445b87d618441fb81b707f62fac32e924907ea0fc41f18373031a0bec139832d039a0b0a132c3fb07d60f8c22d8b1f06f618a4132473380aa1c6438b87150e162c2c4f08b0d159e079c2d9838f059e1ccc37387930f5d2c7e1fd8a9d8c52470a132cabd04ca189a4e7ca9d14a228840bb89ce953b213454e8173178d116e22d8b138ca21e0e1fd86d58c52189a22dc6d50e2e1c543c1845a905f017408a445b87d60fd48bd82990c221c6c38b86090b3a19bc22d92d48dab18441f583f7036a1c5430b860907c61b548bd8d1f105e2f1c5108173153a077496b845f0a1520be1f5917b0c220fdc0da80a10e2a186c5898a51109a06fc93e882f090d2c4e1f583f50e2e1c541f883e302ea2964360924e8dab1c5c38a86d4905f0fec256864f08d5117e1fd914e81430284042882f08bd2b060bb8d4290e31c5c38a86110c1216743c1c64d0da51cee39d878288bf028404286110e361c5c30d8187890e19ba050c0a10e361c5c4388ac1030e117c3344ac1811a2af638d87170ca219a24fcc33b135f483c34248718f52022c417484d82ea05c455e482f8e361c6431486450c3618442438beb03ea2eb23d4c3eb07ea1e6e8bd82988e9b1c543a689f88eef363c6918d6f0ec70d7412d474d8e2e1c545ba8b6b25522cf239ec1751a851cd61ae8b3c81431c6c38c8717010e02845d6866f24a22fb2050c0890c22186c24340558e361c5430883f707d6015405081b714a91b5e32686d681431c5c38a871b18561c64614870b01424acc4d7473386660ea41ec40a1814204ac97145cb89e614da1e4c4f30a1506fe1f583f50532061e38d87170cdd03f601380fc827b022c00740fd8106003a050c71b0e2a0284399884d0e2e30ac1c785b30e161b9a050c7150e361c64614870b106202844d78551067a1ac2050c61707ee0fc40b480550e2a1c6438d861b07ee0fd40508937022a0194033864a81431c5438c871b185203f460e80a116fa04f40df833b030e2c220dfc7150e3603f460e87150e361c2c41887191852150c358418787ee0fc430b816d007a4ab438a87190e3630a42a187fd0e9a1c5c61585b303ce21c4385806b00be2f7426786010b96040c2eb8c2301922b0493e8187001d04f602a871b0e2a21c430b83f707e20b5c16982cd16122c7c5b8925104c205b402f8b8481fb1c5438d87af0e2e30ac1c781e70e3230a4385813b027e04f4560805706660eac1ec87150e3602845be87190c2e0fdc1f8816d01fa06fc49b80650c9506fe02a871b0e2a21c416b82d3059a2c2458f8b7100be4944130800e81fb1c6c38a806700d624dc16b8b0881431ebc3bf87630e2e1c5438d8c2b071e079c02a871918521c2c30d83f707ea0cdc05089af037e17d42a1854d183a2f74971813b027e2b0402b83ab07b2072c0648111126e03f438d87150c2e0fc41e482d701f62c240e5806b158204ec91c40fd8e2a1c6c38c8c29037e15345ee8543183a17d43b180a1135e0cdc3d7877f0e2e30ac1c781e700aa1c2c637813b027e2b0402b83ab07b2072c16b80fd161201ac61c41bf8e2a1c6c38c8c29066e4a9a050c33703ce154408c815c80ab028402a87150e321c6c61481bf135e0cf42a88717185621c4385861107ee0fac007807b036621a452a41a983d206a2164c07b001d060641a876481431c5438c871b185206fc4d780230eee0cf42a8870b0f361ac441987350f6220bc39e87a9175a060456080a1040a0b2402b812d07560c623bbc7150e36185c30883f107d6304a0c0cc0900aa1c5438d8871001e008c0df89af0c2e18441f883eb18262eb48bd80550e2a1c6438d8c29037e26bc19e85510e2e1c2c30b86110c120fdc1f1801f0f361ac434992bf106220cc28587330e6a1ddc3d882c905f606045c181dc83031c5438d81bf135e07a40478717185605bc0c08b1314a90b2605087150e321c6c61481bf135e0cf40f4871718561c2c178821117962dc41c183a307b20b34164893701562c7a3cdc01f0e361c643cd4c53816a02dc3374c0987ee01e496540a38046359a050c0550e361c544388c53001e1c6c38b871507ee0fd41f1807d00f201ec60482bb24fa2dc456080cb126e028c050866e98a71c6c38c861b0c2e0fd41f88023003e093c960844b188b18a43224c138a220c4460991a116f9302638b87150e3630ac308860907d60f8c03e807900f601fc65491b906f616746648bcb0d82308a3bac70b0d611ce60af84258ece1ce441c86b080ab1c5438d8871001210940298033005e00c406c80db16e2302402a8d0519fa34448a084971a12195c13780b308cd015638a871b084a06fc4d78053006600c4017877480a71c6438d861b07ee0fd4089805500a6192a212c7150e360fd41f18937084a) (q (ReplayFast.packedGroup 6 0x1c6461680651616019410985f90e2a1c5c033893b007a036441087b90f2e206c40e88370e3230b438580b1161a01ac4d885510d61036602a870b0d0902c611682050345019e0328213007a1c5c38a8719185a0fdc30d83f5022201a40338b0d13620cec0f485510162036460a81a9164202bc52c811b02c21d9c4028795045d06a638b871b04ea19ba06cc0a1233502c638b87150e3230b42a8808f0142185c30880b301622c8452c838b01b2046c2d781a88bf300f405087170e2a1c64616805507ee186c30b861107ea17ec2fc84d1099224ec5f7811100d2019c05980b1011e2c344d88b2114b20cec1c581a90b9b046c06c421380aa1c5c38a82d905b62c34034893a80cb1c5438b821313621c6438d864b0482019449d81a38c3618241fa83e30345084e109812b0e2e1c5438c8c2d17be153401e870b03d20cf439c44218b2214ca109c71b0e32192c12587150e2e4b8c4d8860907c60fdc0f08ac319f21c5c38a86170c121dea06cc5111829014e38b87150c120f8c06c802b005a186c1fa80531276068e25d82c30345036638b871501b22f7c1fb861b0c2e18241fa83f107c6044c49d8213007200dc0b581e113622b0c0228c3d01960b0c5ba42138e2a1c5c30d83f507ee044c49d80d90e361c6430483e30c9612ec10981a38e2e1c54606805516ea19d43cd40d988421c5438b81a312760fd41f18c0d01b2173401a82c30f371c5c38a8c0d16ea033c65e45cd8e2e1c5460680d9034624ec1fb860907c6078456180cd1979152640f8219900a1d4a0d1c3f70c360fd48c340d98e2e1c5402a86170c120fd41f1867516ea0b0c9268219006a00e44d88b7d174d028638b87150e3230b402a870b01424ab44d881e9067a15443588833106a1d3c40c81a3011e0364029893b05b613443418105008a010c5ef8b0d084230343f885cc8843186c3048421097503660d1808f0e2e1c5438c8c2d01424ab44d8833d0e1615443588833106a20643a781e900aa03240e2893b01b2036c5ba8c0d059e131433a8682838b0b6c268810083471c5c38a8719185a028495689b1067a1c2c2a886b1106620d43a781e900aa0fdc30b861107d606dc52c81bf12760b6c26885490346032401981010206024c0228bef24fe2f7a0d1c0550e2a1c5c05081bf12760b6c3858719185a4ab44d8833d0aa21ac4419883510321344341861b0c120fd41f181a3038a00dc01a84bb05864b0a2e6c67516e907160e280f91932055464e41c598d6055463741a38e2a1c5c05081bf1276152402a84d107d618441fb81b714b21c6461692ad13620cf438585510d6220e44028767106620d43ff81e90c120f8c61e8c391882057c0d1812b0c0207840e28ac28a93015416d870b0e2e1c5438c8c2d01424ab44d8833d0aa21ac4419883509a21d3c0f483f70c3618241fa83e3007a00b40158029004e040c0f084bb05862b0c60680d116e906fe1fb861b07ea0454013811081431c5c38a8719185a1c2c1fb86170c2218241f883eb07c6028401e92bd037e11142a481b714b2079c2e689b1067a15443588839100a1d9c0af812b0a760cb43d745cd8e2e1c541f5861107ee15240db8a5903ce02840df85cd007a1c64439861b07ea019c49d8693001e1ec4048809316422fbc939808b0f351ec602a84d105b61c2c0828753100a207c4c34549814206fc2e692bd007a1c5c38a8719185a21cc02a870b07ea0f8c04785491362019c035893b161a07ac16d84d1067604143a9800f100a01f403c8795103e0aec116868323fe2dd22a4c08f014200f438b87150e3230b402a870b03d20cf42a886b1106620d43a787b10a9224ea3d8c7170e2a1c646168551067a028401e81e90e161ac441c88050ece057c09581bf088a0fdc30b860907c6041c0f08ac30ef704bc29d8c1e837f173405092bd0e2e1c5438c8c2d00aa1c6c385861b0c120fd41f18bdf0c96190c266854d0c5206fc3bd89b100de0cf408386b109760b0c4198c0d16ea20d433a82cf10321a0a3bdc7170e2a21cc02a861b0c120fd41f18b8500ca01fc03e8c0900f224ec25982bb158630345ba80cb0cea32f20dfc3eb01421c6c38c864b04961c5c32186290b9a1c54439805507ee186c308860907ea0f8c0db8a59037e26c45c28dff0532022c041808704c6098425981df179e21c45ba8c0d109a19d469b41bf81421c6c38c864b04961c5c38a85cd10e60fdc30d861107ea054c0378111001e020c0428487037d173605087170e2a1c6461680550e361c2c3bd8bdf0c96153402f805b136224ec19e85cc8ef71c5c38a8719185a0154385806100ba26c449d833d0aa217363588833106a0e8e40c898681431c5c38a8719185a1c2c1fb861b0c2e18441fa83f102da26c45c183a30256109422580a104ca1734011824f06521a4c0a7852f0a15173638a8717136221cc1fb86170c220fac16481b314b2046c60a850b0a5e003c604814a87472e0c30d861708962f2c5c187170e2a1c6461683f707e2185c0b689b1067a1c2c2a886b1106620d43d887ff03d201541fa80a104ca008c5d6824f0d2647042e6877b174e0bc41088bcf16ea0b3c1d183d907020dfc52c80b51641173602a87170e2a1c2c20f84f3181a309c26285cd0c0216a42d28a59016e2fba5e5cb830e2e1c5438c8c2d07ee0fc430b816d13620cf438585510d62) (ReplayFast.packedGroup 6 0x1c5c38a866708da2c743a186d30da20d4c2b48b61a40a096a3a1c3f504c20f8c3a1862b05791d0e30880810c120fac13083e306f60fdc0da871b0e2e1884333846d04ea20640048b7f0fb21f443fc883d0f3e1d0c12d8b6103ba03cc07b8b83170a31cc1ae8c94970b006404e4b83999e0d746784b7f889a1844304859d08a611445ba873d8e7a2df633b867500a91cf638d874d0ce22ce44fa86c30e792dd669b85771bf52d861f5826107c60dec40c825904b60bec1948777054a2cbe69b835d1bf52c7665e8b1d08a22c8624b862919612c7613088190fb21fe43cf8259161747fc51ec62b195123863158d7684c31c54310871704c21b4c1318ba484cf238448b80d1117109860458611010e18242ce83f7010649f41f5807d036a0fd430d81110e2a12e41308d2f1bba32d46e68a3d04ce2b0e4e78a798dea376251ec71b0e2a28f453c8d77055623ac471867111e129e638a862d1b5e376424e86f5124d28f638d8715161603340678a7b0ce22a02130c08b0c22021c304859d07ee020c93e807d07ea186c08883e304c2240424d84991a6e37ec6db85770c5a0b0c474ca3d117a03444744a3d819a033c53c49018e2a0fd41f18cbd1942332424b8577196218b41618cc50dea015433a8b6a84c3022c30480830c3612e430880870b3a0fdc93e83eb00fa06d41fa81110e2e1c541308d37191632f46fd8577180228f46018921155a1afc04880cb17622c7412f8b5084c3022c30880870c1216741fb808324fa0fac03e81b507ea186c0888ac31992350c5d2826104c62abc585890102e22272585caaf019627bc0b98b50955f1c6c38a8ab3155e19cc53a4ac380fa022c0438ac30aee31cc38b861b0c22121c239891b0d7a2f92561c71b0e2e1c545fe8c01180619cc35f8b5104ce2ec249dc6210e2e1c54369818b0da124de6938d970e2a18443048dab0b3a15dc37a8c0290e72cfc5ea867317a1213631682bc90672a7c48448198e2a186c30483f507e20fac1f186290c560af46cf8d932486369c4198c7d109a365c0428089195a12ec8ff91b9093a2062426c71b0c361844304844d092e11cc259848717c6246c3398b469067367c38a861b0c1201fc03c807b1b2e12e465691ff2372126c40ccb590dea36aa3a4c1bb00ef0354000918b0e9101d603b800300e91fc60f3811b067205823e7c39f0ea11ec638992b08f5f0b9c088479b8bc61c223cbc5e90a651e56597918516c11dee19382fb077205223b3c4e505de044a3b2c4db0b6e187a3aac7130d051d4e34885bf0de11d460f781b68dcb05440a68029069205b22f8c38f0dc90f1e2f883c70e1101ae09f834300d51ce631682c28e4300bc07545f98c024b440e542cd859a23c41678936859b0b6c1668b708b9b079c38792da87471c3c6ea41a3800247bc0bc416b8c021d440ae40a180fe1192035c55902d1019e014800e80a70fac1f886110c2e0fdc38a871710e6028402981a3010605ac03389b10a2201ac2fc8c15036e29640908b7f062200845c240678bf2028438b871507ee185c30883eb0a2201ac033416b81421c5c38a8719185a0fdc30d86170c220fd41f5806b022a24ec0f5816b02561c844d8833d0aa20e8c41a876502ba1444033c1b700cd05ae38a871707ee1c64616870b0c2e0fc40b589b1067a154495a83a38e2a1c5c30d83f507ee01ac08a893b00aa1c2c1d141a3834601ae035805300f21c5c38a887322be1c5438b83f707e2185c0b689b1014218442888c1500d6014c43983eb18be33ac08d815514b234540d9802f059101ae00f802300d5068e05081a30b9a00846af45cd8c22186c2e6848700a6021438b87152556296405087170e2a21cc30b86110a2230542fc811b170a26c22fcc0a119d5173638b81a30e360fd41f5866f0532199c310824b04271c6438d864483471c5438b81a317de186c1fa83f7022a24ec0f580530192015438d870b07d60f8c33789870532199c40f899d0c9e201415e875316ea07142398d971aee0a946e641a38c360fd41fb811500a61c5c38d861107d60f8c24380850c9e068c01984ad01de0af44ce91c68347015438a87170c360fd41fb81151276134416d81eb00a60324385861707c6112c8ce8bdf130e267440f82bd100a2dd43a992dd0876040a0c3d1dd041902c615a827280cf305408d8a5880cb0a640c3405380a60194033844500d7028438b871507ee185c30883f107d60c440b6851116fe26c4675811d1829019e032871b0e32019a029c0650e2e1c5438c871b07ee186c1fa80531276044c22280678c52190a029c06500ce1114033802101ee014c125807080cf0284058802319d61c5c38a83f707e2185c0b689b100a60284308806b00cd02c638a871707ee0fc430b816d1362028430883eb036e084c033c5cd14b1019638b871507ee186c30b83f507e20194089893b016205b44d8821300ce1c5438b861b07ea0fdc0328113127626740d1421398d6310407c8c9881b301fc05f40b18e2e1c540588a590c360fd41fb80650226036449d41a98eaa1ee43e740d98e2a1c5c1fb83f10c2e05b44d880a10c361844225851117be3054022811b188102c602987170e2a21cc95c800f016e02d40d48b2080d71c5c38a887307ee18441f582c90365019e05087170e2a0fdc30883f107d606dc1888a5902322dfa032c7170e2a)))) (q (q (ReplayFast.packedGroup 6 0x2e0e0e6802f175a1c82480c1cd02a120be2908be28f430234311862107ee186c308860907ea0f8c256803308d6119c07780f50b360774297800f085e02b441741b38c5606ca39ac7a10d921eb442441b387ea0f8c15e8bcf07d60dec14e871517da18a45f581b3120235fc69187351b15240624486210e361c5c38a8b8305f60c4c6068b3d0dea46b44804c0d965e302637a867f22a6202a5c1cb831a7d30061078bef86260bea0d9c3eb07c60dec311871507ee185c308860916164b745f78d7f1a461bd41ae8bd508ae2f1c2ba8d7b09f60bec29d81450366273a5f7cb0b09120fac1f1837b011a188c1f882a51a6e47f46ef82fb065a00bc007801117de13ec5fac51317c52fbe31091ae8e6b1bd439a4bed811a188c1f883e31b1e2b0c17d8313065a083c017878d001e1fe4008872b00012fae04686230c421c6c38c83f70c360fd41f883e308ce0bec196802f01de003c0568be5a57604525f1c41d17bf00043e188410e3d2f563109190979f0fac1f1837b0e2a0fd46648cbd05823284315835d195233148ff86f516792f2e9728bb780b204525dac84124e91cf66b3802118c50a7639e829d195a18ac04686291763369c1fa83e3057a0fc41f592431b3e365c30d86170c12364c259849716fe340429d832d062e14845c34bad8c46023400783f70c2e0fc40a4805902d90a7639e829d196a18ac6e68d77054a0fd41f182bd011a3764314861b0c2e18241f883e309662dfc29d832d0e852e9659c86bf16dd2e1638b871516b22d5c35f86bd23cd2b0e6fd82a51b1d0a76315829c8f2b1bd433f47438e321c543ca448b97f619cc5fa429d8e7a1d0c04687190e2a186c30b860907ea0fc41f182bd158618a42598b7f0a760cb414e848b0f2b1e545c2869f0d3a2caa5c2c7150e321e5402b86a116c9122e1f883e3011a2dfc19686090c2e14ec38b8715234a34645948b5916ae2d3c35e813311d62d440c48a74853b0fc41f1808d07ea0af45bf832d0c12185c29d871516164b74475829d054a2df437a8cfd0a422fea14ec16f0e361c5c3858c351afe344414e82a1062e148402b8b99173a2e1c37b86bd09162e5c3418189102a4b3c5454b7f805e073407a4b218fa619fc404c84110112c2e6fb82a51b152b0e38c87150c3618246fd8d8f1c120a9431484b31b8a4a8c5aa8b590d3e1a74560d1df041d29e604680f5031223aa3a1c3f507c633243a18cbd198a0b0437a8b0b0e2a2c845ac493b982e1afc60c48eb811a188c1fb861107e20fac1f182fb065a00bc0e6800f01da4a440c648e18c421c6c38b86670cd211b413a91748d831b0c36080528eef02341f883e305f606540e6832c8e7b184430483f507d60f8c1bd859d0e7a1d346d58d971a4e15dc6cf88e10c5a0af43bb8da691c3367c6cb87170e2a186c3048d930966125c40cc26118061afc600474d8c2218242ce83eb07c60dec3a68ddd1b9a0fd41f1862b057a1ddc6ec474d8c521d3430886090b3a0fac1f1837b0e2a186c1fa84b31032098431582bd234a2cdc59e86f516e920661f583e306f60fd4597835d0c560af469f87778dea03823a6c3eb07c60dec310871b0e2e0fd4333866908da498413a82590f3e1fe43ec845116fe2134951473d8c2218242ce83eb07c60dec39e8dab1b2e349c2bb8d9f16fa1ddc3a68bb08eef186c30491948e9b2df438a92010d7e300a39ec29b07d60f8c1bd86210e361c5c39e86670cd211b4930827516fe1f643fc879f04b62cbc152862b0eed1cf630886090b3a37746978dcd06ba0a945be8d7714f2098638b871517622edc35e8bb4811b188438d87170e2a02343688bad011a24ec8dc8ac111c1023604680890c3601ec310871b0e2e1844071c4870ccd038638a805316d61b0459e408d8c421c6c38b808d0cd1029633888eb019a29ea046c0e10192188438d8717011a2b0c3a1408d97960fac13083e306f60fdc07080c924fa0fd416088190e2e1844046807f036a02943a689010e7a2abc5ab8b5101c62cca480c7171bf62cbc5d2473d8e9a1c6c39e867116cd029613080e112022062046c3eb04c20f8c1bd83f501c203241608ac11032373404680a517092f2e310871b0e2e1844304859d175b11743334ac18c421c6c38b866904c2038440c86210e361c5c13a866708da2eb45608450975b038424d84990c5236da560c7d90ff21e7c12c8901854e0a8c3158d7e81c71afc56040e181c224045d68081010a29e46bb91b901c529e630d86090c5a12ca071cbad010a01e4308826107d6020407089011a5e0fdc0da80e30e2a18241f1837b0b3a37744e78a791b992eb607089010c421c6c38b8cb51587116433349018c36182422691948e87186c30484b881c31d0c4808085010203848dc88e081c302146e680811a5e18441f583f700f206d413088190e2a18241f1837b0b3a37745c280e115852e166978ddd06ba1844304859d14f22e125d2cb370d7a2cea5c2c71500aa1d3433a8bb697070d7412e8799163b210417d8787147b0c4c10749018e8632f465a808919420fdc93e861107d601fc0da82610c421c6c38b871507c6199c22e86d119920dec4e786f519891d0e310871b0e2e19a43a1807900f624048dc8a3c92031d0c03c807b1942113413088190c2218241f583e306f61674664890106ba15dc5d8474384ea098440c86210e36) (ReplayFast.packedGroup 6 0xec63048611011a485c310827306e6166c02d80c90c3612ec6fd8db724360ec45cbc4991b99016e315805a9657052c5d880ea80b718a402d4a0f9656283c6994b2b8aea15c469740af9bbe37dc6bf86170c120fc41f1832d0a6e02bc68841b38e361c5c02a8c210d7e2f0202dc1b300b6294638a86210e2e24ee1ba86d280b706cc02d8bb691d7377c8aa929e907b1c5c38a8bf917f61af45f9480ba3ae083a3bbc7170e2a24ec3608bbf0d7a2ef2350cb99083906fe59587c4836b209c40540e38ae62fca057c3170a3e2e5a02dc05b06e623ac3bb8bd501c5016e30b860900b614cc38a83f70c220fac2cd80af1b6e37146e08db31a561bd42ba8c190a3e34140178bed036a3204528819919b902be02d8757037e02bc310871b0e2e46d4071c6210e361c5c30d861107e20f8c17d832d005e2fb407140af8c2e182402d8533011a188438c87170e2a184413983730b3602bc6db8dc51b8236cc69586f50aea306461286a100ae0bc434a8dbc815f016c046862104e60dcc30486110b3609bc3ab80af037f06fc04686210c1218442cd921b091246c441e48e18e2a2eb46bf483d9a3e47f46ab43b19bbe47f469b41bf8c4246c46b340af8c2e1824299808d07ee186c1f883e309661ef441e802f004e0cb40ee88e105ee1d0c07889e9037e02bc1d88b9d1afe2df42104b9d840e0c5c5788b7d1a2120f604686230e361c641fb861b07ea003c5f68be501dd1ef638d87151bee37646f584970ae22eea3abc6090c22166c04687190e2e38246f7851b0eae486c244841d0f8621043f084ed09fa1a4c70347578eae4a8c6ee478fa31a11523abce091bde350c6ee87298ae6474a02dc6210e361c5c39491b500b51cf61fb861707e22e7202dc7290536188c02d84f709fa0234310871b0e2e0fc41f1827105f60be4189832d005e003c5f681fb0cce11b46a787570e7a083c6a3473d804a00f4008878d0f1e1fe43d687bd102620b46ad873d0dea19fc3558413081d1d5e1fa83f107d60f8c92747298c46016c27d808d0c4209cc1b98757011a188c007872925091d5e046862104de0fc41f1802f004e0cb417b89e9233d1cce37a86c880b7016c31091b11a9d016e30486170a76144c5f5805b0e6618848d88d468e670dcc0178bed0c421c6c38b91b50c46023400786210e361c5c30d861104de199c8d8872909f2121c90d8489083a1f043e287c7107a209c4078757101620a46ad84fd0c220fac1fb81b50c460234007801107ea0fc41f18d670dea1aac33f8313040e0bdc39982fd1a3e494c8cb8cd28e531844304859d08ae2f3a02dc02f0c46023400785130c421c6c38b827104e60bec17c829b062605140fd86671a8e023438d8719041e1e343fc87c9083a106c244843701da192c02d872897db188c046800f07ea0fc400f8023049e467a5f5c62107ea0fc41f583e32362493a5e7c08d0c422f3c1374bd588ae4a125e7c08d0c46188438d871908ce03bc95d8728979715dc22a4bbba2a22d4249dc7170e2a24ec5dd4bb7836618848d88ca497634b941fb861b07ea2eda480c02f12012eb66bd8d230dea146c2ba8c18973b2e7402f816c973b1c6c38c83f70c2e0fc48b2864a973706640d14b998f8a2e1e37a8b2b904e202c33f4ac3841e27e6396878c8763015c38d87190e2e1c2c5ce8b8716562e6c5cc8a8b14122b5c26283b1059e07941c789f894f3238453c8dc091c32384561448b98162d543398c0488431c6c38a848b169d06ce0d98421195a18ac31487150c421c5c1fa83e307e20fac92191b90da216540468bb0884318ac2104b83970e2c2e34f8bf694f336cc28f8d0491c3146c2908d0c8fcb0ca40a847a1800209748ab87228f3b14745f14421836618a431087150e2e1b4c368856908420d4c1bb91b91b1635cc3d08d770b1e35ec28d84f10fca203c3ce825d16fa474a3d0c49711c110866bf829d86ee46e20d9c3f507c60a740d98cad14f218b415e84210f4129e63158d9f1b56369c37a8d930e2a0fd41f883eb07c60af49218bad17060c4c5ea8b0b1b36146c53c4b0b8c460fac1f184fb1616115c1bd8bea9707015c18b8b831a012eb604686170c12144c29d802f17060c4c0a286ab01ea20ac24486f697070fac1f182fb17060dea0d9c62b03652b0e6f5851d1a3129e602a8b650d5619d441586f7a3f2107222dc6c9241613c20d9c6290365108604686230c4212b40198a7908d506ce1fa83e3057a06cc14e808d0c460fdc30d86170c120fc4210832d08b607340178721001e1bdc2998bcb02951bde2c8929288b7023431186210e2a186c30b8609199232f46548cc5097632c415286f508d6164465c85330a362d92210c3f507c60af40d9829d0e361c5c38a86170c120bec5618421170614ec37b845b0e86370468c8b0b1bd614745b28b5f16c619c435e91d09617188c2c884fa88b7182430b853b0c461c6438b871516164b745be82a50dea33f45ea8521083a2fec3e18457108213ec3f0913b1b0e116c27646f78c12185c29d816f0e361c5c3858c351b6e35fc6fb8d110e86148418b82a100ae2e645ce86f70d7a2e5c2c881891bbe2a2c27881c90fc21e0442088050f861e1c40f841b227208325c1c08d1705108604686230c42186c30b8609197a32a466284bb054a1d0c210846a9587023430b860919922b0c70487430a76)) (q (ReplayFast.packedGroup 6 0x9cc1b9927d04de182430d84bb0c461c6c38c87170e2a0fac39e83330fce033c0688b7d08ce0aa414f8c351b6e47ec93084911186224445f88c511820e3c6fb869f11660bc4908833711611cf602d873d17f2362a39ec3f700b60324046862107c60fd4161827306e649f41378a510c12186c25d829d0636188c38c87170e2a1c2c30883f107d618e439e859d08ce47ec93087c3065a0bc441d88fb0d3a2aac279813f1246032c4848883124a227447a854d066a21a2491caaf12ba2a1c554811d19c923ee55980cb124d20ee55880cb12451f0e046805b01920f8c1fa82c30c4209bc31186090c3612ec528861104e60dcc39e859d08ce47ec1fb927d0636185c1f882f713d21f0c29d802900ce017c0a447c38e461c6438a88fb16162fea39ec08d0c42016c06483e307ea0b0c139829d0c461c6438b86170c22182427d84f90a761cf41788bbc8e7b0fdc02d80c9011a18841f183f5058609cc1b9927d04de0c6c31183f105ee27a401480670e7a0522391c7190e2a1c8c8c080568e471a743518b8a863718ac314831b053a016c064808d0c46188438b87150c36182425d87230f921eac2c986d08f57182430d805b019212ec1fa83e305761b8c19984250a2b37647048b851b4d1096304861b00b6032425d871916aa0a7438b870b07e20f8c5ba8bf717760cb43d58b4f02560bc409f86950a2a2c944bd84f3084a04745a6472380b60c6c37186090c36032425d83f507c60aec38b871507d61c8c5f6837b05f60c4c3c38b5916ae2ccc3d586bf1c111e1e02d86e30fce083c3c388410f321f0c6e2849d1bf51f0e41d83eb07c60dec3e18b2f06ba1274695483b9b2612746cf47c38dc60fd41f180c905761c6c38a8b39167a19c412e8d9e8f571c5c38a8b5916ae2ccc5dd86bf1b1e2b046e2472380b60c6c371829d0c421c5c38a83330e461b4c368917f0e9b0d4c2b48d6f23ce35da391c05b06660c6c37186090c36032425d874d1b3e24dc6d346af87ee186c1fa8113003e044218dc62b06350cee39180008637016c06483f507c60b0c31487c31b16188402d8bff0f86023413980c90e361c6438a870b07ee186c304837324fa12ec3258df71b8234fc21b849d16b22d545648a7510160eb419d81bb06361eac3dc883b0d5d2ffe3e18d8b0f86016c5fcc2ab1bed1f0e31487c2977b1a5428847c3977a016c06487150c3618243e184bb1afe1f9c5ac86f514a2363a3e4c59108d51f0e3108bbd011a09cc38d87190e2e0dcc32584370f860c4c178820f0d2a1e343fc87c917f2144c8d8841b1a9d2fe614e86230c2e184428884f68f87182430d805b019212ec14e8621011a188c38c87170e861f0c5ba8333093a11ac27986931b792dd65fb8b288f871d0c28986090c36016c06484bb053a18848bf808d0c461c6438b8db708361f0c42087d316ea11ac5eac4f317a92fde38c871517e72d6434f8b54977b18a4304861b00b6032425d808d0c4209cc13786230e2a0fdc1fa8a5106e649f45f98d7f0fce363c6918aaf0dea032c0dd892719fa044c5de806697e7016c1558bf296eb0ccc6e68b7508a92fce31091b11ab52fb614e86210e2e1c542c786d097d710743548be58f8e20a64078828908b203c4224bbd87ee186c1fa80ab02210a76314829c97771c6438a8b590d3a2d525d7c6f510921b2214ec62b05392e7647880cd15012aae55580cb123d2e0e5c18bfa97332e646fb4b97819e034445d4b658c1218442cd86170a661c6c38c8715053613ac3ab8a0f17fe2ff4601869d0ce637da275c42109d637ea3abcdc50eae38225afcbbd1b151f9e6b9849d1afd1456304861b00b6032425d808d0c46188438b871508d60ccc5ac8b5716a21af470343b187d60f8c8dc837a86672e745cb8db6853b016c06486210e2e1c5430d86170c120fd41f18533076237046c58deb0fce0aec25d8df7093a108428a8333053a1b4a199c71700b6369c1518b570e322d5438a8b590e160fac1f18e090d7e1af459991f716a20dec0c2879913de21043c391a7066621a23f3c3b11b82016c064808d0c42186c308860907ea0f8c5288e0909760b0c13983730b36486c3de44eb8e2e1c54308860917f62fe441e86bf0b360dcc5d743b18c2e1824299805b0192188438d871707ea0f8c1d882bb0dc61d0c18984eb17322eec5de91a70f0e21043cc918304b113ae3a183130c12186c02d80c90976023431186210e361c6438b8715169e2d7c5b286711afe36dc6ef820f09321e346e687f908d61f9c2b484eb09fa2f563498df28dc71b8c15182ab1b3d1b8e3718d6e979f0fdc30b83f1000600840b6814a977f0a8c8b34bbd9ae6146c6bd4bbb9b36146c6c94bb7883a2ec68ac8798975b188438d871707ea0fac14c84810ccd0ec631091b107612e7624d849d1b5d2a2e6b983171a0923ee47d80cb15150ec602d80c907ea0f8c16183b08eaf146c6f743b18c2e1824299805b0192023431186210e361c641fb861b0c220fd41f883e304e6485c1b9859b24fa0ec4189832d05e212ec90d88e10eae10dc325824f0052019c02f814a91c3182430d80c9097637ec6db8dcd1732126441e47578e2e1c6434a8dbd0c1218442cd86170a66016c24e875711c20aac4054b999b6e146c6ef43b18c12184404692170c4209cc1b9859b0c2e14cc02d874307620aac6b988e11b1d) (q (ReplayFast.packedGroup 6 0x23fa3fcc71325bd1f361a392468d631c4435841a783ce069a37dc70d0df51bf638686fc8dc31c3c370410583d60412080c1eb02011a16389868482c307a40b0415d83d205720afc1e902bd1b9e38786e68dbf1c3c36f47ad900a1f323c0c8050f011cbe3d6872e8ee71eb43b947618f5a1d823b8c7f90ee11d7e3fc875e8f4b20743d247ed906a1fb23eec84f0fb91dbe407876e8eb3203c3ac4745904e1d123a0c8410e81180640386008ffb200430047fb8ffe18023dac7fd0c011ece3fd860087b31ed41ec471d8f660f62000c71d00011cbe39780008e3f1c7c00048198e321c6c02d8642839307940e4410383d6040a0e5c1e503951f3e26687b08f5f02d43e7479b8e2a1e6a3a9c7170ea50e8e0f987ae81430ff4050438987120e8a0e2c1eb03891f9e38989868f7b00dc94747b9804648223dbcb7d240104560f98114821f07cc087411383e6044a088c1f3022106c60f781b0835f07bc0d7446787fa119a0f0c1ed03c107760f681dc89ef0ffc27b44f587fe13d2219c3fb086510be1fd842e88630fec21844f987fe13e227dc3ff09f5118e1fe846288d70ff4235416d83e205b20b3c1f102cd05a60f8816888cb0ff4232446987fa11a2384c7150e111ae638c86b883bf07b40ef47078e2a1c1a382c7150e091c0e38a87028de31c5c37847ab80fa1f9a3b3c1f30ecd01ae0f8806a8f230e7c93047578116486a3a5c8350f211d0e1ec860124ca1eda395c1ab03251c8e1ec87b90f6d18960e680ec89d700cc94044bd80f2041c06044b7839a4a82210c08116fd0fde22a82c5a46613c215fc51b0ae2474214ec2ab054e42aa109c4bd0c0e12da0dbc2bf07be0b12071c1bb14e902be3918b7d0e85018e328881900c6195414e40638e7a02bc6e28db71b821bd40db80e301160ff402d871b0e32018a0dbcdc107e20f8c1968a8b00ad038e0578dc51b6e370437a86170c1214cc6d9805b0e361c6438a861b0c2212cc6d78597116215c460c8cb110de29e40418062815f02bc109865707ee02bc109865709d61f0c30b86090a6618442cb861b0966016c1fa83e3058610845af875723b21ef4155851b197102be02d87190e361914057899d257a4afa057c0c90c2e182429986110426195c2cb861b096618940db80af01c61d2c3d5886d092e1caa3a6c4d10c02200440e881b130d084e109873d80b61c6c38c861b0c2e190c95e844a87ef182430d84bb0c2e14cc1fb861107c6165c275874d0f8638240718723010e0dcc19481e1032913ae30886090b2e185c2998df711c232f2109c21307c60fd416186090c3612ec30884eb07fa022c235873d04e513ae10983e307ea0b0c304861b0976185c29984eb1bf61d5c3e1842089d71844304859704260f8c1fa82c30c3612ec30b853311661ef447080ae84271a0c27540638426190c30d861700c6112a341c3fd084913ae02d861b0c1212cc2758787016220ec1fb860907c620f2275c6110c12165c30d84b30106032430b8533015e22cc3ab8ddd01c64a8c1b984eb10d61a0c13848b38c2218242cb861b0966185c29987ab0e9621b424b826106e61caa436cdd90a363722395c61b0c1212cc02d8b6523b102be30886090b2e185c2998dfb1bbe2e646e687770ae20dcc436872b015d22c66e28db30e2a18443048daf0b2e0ccc2b88c02907b0dcc19481dc9077020c15a803101e902c604180b081c7186c30484b31bba4a8c30486110b32185c2998ddd1bde1d5c0718d428e471c8c38c8715170520661ff84248fcb00d43f247d98d9248bc3ec47e78ca20a2413847c38666125c65a47ab8c22182435d85970c2e14cc5af8d77092e20f2393c72700011e1e15a803104491d3630b86090a66016c1fb861b09661d2c53c8035065208940a882b5255e49f23a5c6110c121aec2cb8715107a1ddc24b83731bb2283c37a8c188e7b0dcc2cd472b973232f44758083005e0044007426184c21b04395469d80aa1c6c38b869c8e571c5c38a88188d3b2ecc35f8c06836f021c1fb861107ea0fc41f583e306e60bec0ca8193065a05040e6800f058609ac05a81b68d0718441f592a10326039400780b50ea1173607c80d280c700a4031454d80b64762248c57509dd109602d862687630ff4313431ba446083a154c7f90e950a7e290841c8427016c109429d8e2e1c5449d408d8aea13c202dc62b0c520a7402d80c9011a188c310861b0c1212ec14f82a906661f9c5f687c907620bec18987868553016c14f86090c36032425d829d011a188c31082a90f921eac31087170e2a0ddc36942a98e2e188438d866907d60a7c1f1805b0dc60aa41bd82f906361eac0fa8bac85530a7431087170e2a1b4c368917f17da1d3214fc6090c36016c06484bb07c60fd4161808d0c4618841fb83eb04de09cc1b9927d053e0aa4199846723f649842128df7093a3702212c71900b603241f183f50586109418d86210c46182430d84bb011a0ccc235829d0e361c5c38a86390922033447880a50d3a2f5447344918e32109438d87170e2a1c2c4578a8114f629fc53989b709a20b6c2ec80a50a9a17343418b7b1001109653e80cd11d90aa614f805b01920f8c1fa82c30c12186c25d831b044e0aa431c8d8b167e082c3c687f90e56101c00042a9853e294402d80c907c60fd41618424853f0fdc02d80c9011a18841f183f50586) (ReplayFast.packedGroup 6 0x2be35d83e307d603841bd82f700b6018c67883fb0e361c5c30d8611015e00cc0c18081001e121c03281fb0cdd060e1fd83f507e201ec0078023003e2152057c6110d7618242cb87150c3612e468f80af16d637642b88dea81c30bec69786bb00c60fec02d871b0e2e186c30b86110c122cac01c8221065203842cb8537250212e40c1808105f2003c0c98c53034d060e30886bb0c12165c30b85370eee1c545078bc706ba34fc699851f19e90386595832900b6018c01c82211a5e0fec38d87170c3618241f182f9034e060c43881dd01c22df413084b900f203ac0078355815602b4337418380b6018c01c8221034e1c6c38b8c7d18a6016c03180390442069c03d860907c6064c0c6818303c1069e38d87170c36184424392510cdd060e30886bb0c1216740b7805b00c600e411080550e321c5c38a83f107d6032463981f900ca023c97283110d2613cc9408bcf01ba060c0d383cd12661f9c2a481c4834f014c02a87190e2a2f3452b893906aa069a1e6c05300aa1c542a18775079a0cf44a8888f034f16cc0d387e716f61de23bac05300aa1c544028775115220dc5bd87e6979f02040c680a901d52cae69786bb00c6016c30d86110c120fc41f1832d006e2f3c15280e10b3a165c3de852f097202040e68b2b18e52f3e03180371a5e1aec02d861b0c22182469187bd0a5e12e427d859d039a31cc5e78d469a4735dc35d87150c2218242cb8d7b01c215c468f8bc7096e0d746914d2f9b4645ec6a54b698ce62da25b6d1790f3d122e5b6871b0e321c542454d27810e0de41394b698d7e2da2675cde70a0633aa68fc3f507e20fac1f191ff1a4e490a660cda3054e3302684c1f704c932f61b982728f8703ac25c454d8e36016c38c841f0c85018e68480631a3d0cce4fc820c80c71f0c6848db70e7a35fc0318cbd0e321c6c02d86430c36182425991891a75018e03183330a9934ae24b92188f8734243e18d1e8dc7004c397454d8dc61532693c2a7054a32a268fc7190e36016c322864300c6186c30b844b049601923e1c7190e36016c32286431a12186c30484b300c634ec12591891a3e47fc3e18d4e9a3f1c6c02d87190c86191439e8d3b0496351a68ccbb104b11f0e38c871b00b619141fa83f1040a153412791890f853456009872c97fb0bc4101485f96f6217a5b9c2351a191ede3db871b07d60f8c33986bd0d3a2ff41bd818b001d2db65be871b0e321c545b6867116e5019638d87170c3618441fa83eb00c93446327807f0902119a686c02b04413426327806300b61c6c38c87170c36185c1fa83eb0c8619a433386450896120412582989a0b193c23343d183d61ff43fd87370302040c1e881609a031834302855f0ab249da67ec5b50b3933e6042800e99e300e41124ce5836e0b0401c82df044533761e181de999f164c27c4bdf97be1062664c2f905ee0d4c189914a997303d40768cb585c20452658c8e10f3d329624b845097672ecc3e24ca18a3e255264cc149192b15640b64c8f86a6322e8f4825a813f066404f87450675321e06781029903164c27d49e984ea27a263ec3ff059131ce1ff928a98df1c9c3b7817a98d70e6416e83f898c7321c64283f898bf34cc69883f898b747a412c4c45860e0dc260bc521182d310617e8200987b20a43c54c398616080260fc62b183d30d60a485590a6530b693186b09853089c189820c984f0c0c1964c258a3e0c5c09c4c238a36106a610c4d70861307e11b82209833147c60bc31712a9305618582f698270924606c30d0401302e011915c980b092c2228646964b2c943ed4c03802e392a5ffd17310552fee314843097f3125c14f4bf786260bda5f6c52f0f7a10cc26a8bec97df005c19d4bed886613ec221858497ab005c00e8e2c818f031c00280c2977b13e427b85250b092eee36c86d307821e6a5dac3450d712ece8ab825a975b0a6c1074b998ad248f25c5c3530db52e162b4851309f516162be85850c3d2dfe3158b7e9707055438f874100992dfe11f832304452dd600a872696cb125c22887d316bf45648a14b4f88aa2d3691984ee847708ec1104b3f831e07bc0d5861e967b1ae432548b38ae622ca59cc6b90c892cbe94e84ec964b47ac12c4b0b92aa3e6220ac49708292ace18b820e858b0b142294ab18f020f62557c48922d92aae008872e95530a8c1074a8ba29209621a7c6470c860d3c543c5570d7129f61a991f694f70d4c5f74a7980321cb2539c56908a52946151825893d3089c0ff49b7893245ac2284987883625768e684ec92ab055400a893b826e1d7439349378e5e249e3ed845092470054397490981020734390437186c60be21b3c36706e123fe26f811286e30dc41fc48f58b8e0e843a848ed84620882475c3bf03c1238600a872c918b005c71d48c38a36147c7f248c188aa22fe2898489250122ce22a9233103522c62b99235103521be14d82588dd71bac36c486d81f2004c19d8745013921ae19482fa90d30ca4952484f8616210240ec03707f62072420c37705f120f68db84ec906b02048b14827976a1c7a40ec0230591206e2b984f0901f126420e48078eaa2dec3fe46f38d5613c437985690db5029633b80a48f4f1c3c3d348058e1e21a21e3c715078d06960f381a4871b1c3c1c6480192aa49c23e4c0890f911fc62a587f08be31c3c2f847ff8e22))))) (q (q (q (ReplayFast.packedGroup 6 0x21c267ac657179e1d5c21892810e7b177c39e4cc5850e19b264ec5eb19b9016e011828500b632746628202969f15c45a74cf1810e09c2662c391198933ae32b838d04de0edc662c2df07f133062e28750995b17043a84ca98042091c1004c9d850a008c02d8347040531ae2a9853a98a71dcc3ed494980722522625c021046a07fc1cc8200988308dc31581ff0006088a5f6c03925010a0e328828307ce0f6c1368271000a020c0ff823705852f3e0458466979b134c25c4bc98bda1c2211ec02b047a08725e3c62d19e12ef60aa805087ef15c41fb4ba58b1e13ea5cec273072609ba5bec2411a191cf62aa873c96d3126c22a4b67905220325a3c5b7090d030e14487ab01862cfe1ca818524f12cee04586570c5a00e40d9822104de0ed459bc34116492cae1df8145164f17ac0f0474788aa1d1c06a438d8cae0e3217fd25d05fd2c96172839307f12af62bb86c894e308dc3158648933f00c44cf4a6d99ee310c4f2c1f303e200ac4f24a5798f2122c6364a1f9a42066466a49e580422792245c1ed03e2122a507c1ed03de0dcc0c649e5846a01b24e2c3750b35267e15a80ea933b089c21b807492bf14748e8495183e607b40f8899f110e03344af45c38cd219ac1ce85c30de12526316843092731d843e542c980520b22499c553125f179c30f491b800600448ac8741228a106c028820d0a26054c189814e91f7163c23448f7877217940c481dc87eb0e7c93c410f822a043c17083f48b97154c2e548d987320e4c17c488f8bd221c61e0870690ab15941a8816c90332064049809711b120664f2809511351ffe17781148f9b15940b447b780fa09bc1db82708f4f16dc2de84f88ef3031405f82e70225014e0298c6a8eef014c5f6477580a62cfa3b2c05317791616029858486cf014c1b3473d80a61d9239ac0530f99187e029861e87f3014c1fc471b850209ba38cc05304de0884112828106820fe238bc569091211aa264c4c915751c560b98a1e8e17217c3aa46c1895a11aa357c5dd07661d0a352c9c5025a252234ec593031d1a0e4da8a7102ea29b2339c65506f209c2312c01f18f9186e1ae825c8c2f15dc8ea461189362d1a304ca6515e20334467454d886e10622a1c0810c49145632a8d2689932f140b88a4e897b021c0ca448d8aee0d748f3448b8652052222dc01f0979109612082bc87eb020c13743f18072088a1f5c6f508b50f8e015800e871b022c1384265815a04520d9c08b04e5019624c921880c700e4219405b850a008c0ff40558042015202bc6f50d49015611a81fe80a7014c21b881880a7109402b83f507c6014c39e82bc80a71094132899d09161c6438d805b00ae190c2228065011e018c14d871707ea0fc41f583e31a96354c6258d5f002e359c264879f1022096413a86690c9a356c92781b30dea123402a838d00a513262368769081e13f496b448b884a015c1fa83e30e2e1c6c33782750e32016c322826504222674321844505360fc41f582fb06a6352c6698c4b1962095a032c06300ca267413244258ca2018c38d87170c36184455e8667079b0a24243438989122b021aac22718810b36592845084cb015c1fa83e3057909860dd80d48367356c6b387951ad501a639a825c80c7193c341405780ae193c034405780c60fec02d805701c3194431340a38ca20a2403e826e80af015c326806980c60fec212405780ae35ac02b806307f6016c313864d22f6381a02bd28700c61c6c30d860907c6015c37a80e100d200cc01b803909720b340f08d1f06aa0982034c0e100ae1aec03183fb0c36182405184b903662df403487b68367018c02b861b0c12038405184b903660b3437a871b0e2e09943388b6f0d7a2d9c0c48355814a3312132c61b0c12038405184b900ae1bd4130c6bb0a2906ce37a86bb03660984338851484c31c6c38b8ba483672df4339869c81c3015c35d871b0e2e0fac1f1837b10e2038436086bd179219cc59d40e18e2e06cc3398b69166d02be0fd82f88147018c1fd8081001e01a602b86f50146098403140578d76018c30d83f507d60f8c070837b015e015c0198c7300d2099403280210229099638d871706a901a635d83e307d603841bd8063015e015c019808101d603bc0c4854d09f5015e35d83e307d60dec1a9805b0c36182425c87bd03c201a41788cf100ae0b341328ca9198a0c5c64e42cd87f6186c1fa811102261abc03d81a7805a003a034c60907c6078402d861b07ea0fc417b8313065a00e411084312502144c0d3826500d2044a132c71504ca2e745ac42658e2a2df447d41a78e321c5c6568cc50d5620948ab825d0d2a3302057c6bb07c60fac070837b00c60fc405782f1034e00dc01c832c834f1844304859700a6015403183fb0e361c6438b87150c2e069c0648081001e0984047850b0d36099405680b7059a0e2434287e70bf624bc47b89391152048419b87a68713207c40b82190f260714497838911ed099604780550e361c5c38a866f123602ac26482cd0d0a207c10c81c519d624ba130c71b0e2e186c308848700ca342433741a780c6016c30d86170c1212e494085370916014c02a87150e160ca409f81451a3e25fc5408b6b164e2d640f485510bb6169c3ff84c503071e4c3da40af8d7618241f183eb01c20dec031805b0c2e33c417b80af0a6e00dc0c181a704c9) (ReplayFast.packedGroup 6 0x7b40f78714928307b40f781f1128205cc4ab4ab9838a06640ae4a4d949a05c455c4abb82e216cc55d496183da07bc0f8896102e2252a54dc1ed03de1b0c35f84c88d7b07b40f786bd0e2b1c5454d51418ad211aa375c5b70dd544ee2818f9a87eb16ec1fa513986c20be2716c3490abe05b2704c2a70cf905160a285eb03b92f3e32b8bce817702ec6604e0785ce04523a3c49b05561d1a6ffc43309aa4a026fdc46909a611aa6fbc64d0dd21b626f9c49b0f1d37be00292989bd70dcc1c64de786161a626efc02101f9377615b82af07f1376617c833f05f52cde1da8203166e080230bc4970c2e450a499c4d30f4e13ec49984f89bab140c2774dcd803e45826e4c5711b8b13bc90586c69b83195437486d90da60f143cd4dbd857a03aa669c1f303de008c05f4b79846e088a591c51f07d525ae466804512d52b7e0f981ed07e60f8407880ed00620af2568c51302952a160a4814d006e14ca52bc02f01d9280628d851d1a2d27f60f981ed23e9260e4c18db093d707cc0f68993806612b40764991996e164464f4989886e01ba4c1c5911a51260621d8d4c92f30fbc1f483f307c2318c2c88c7092b334a421d8c46928707cc6a18d4891e710ec09047a983da07c43d443c99b2210ec62742098a0632da090c1f303da07bc0f88005000608240118121113621fc45b88f30236242c4a183c9031e25e4487494383e607b445b81f110fe052c486812f19ed23ce10480230b970fa41f783f307c2334a090c20900460fbc1f483f307c2334c10488f303e207b44ac81ef1286008c0028121031a172c4c44121802200140018023003e07c40f6895903de250c090818f132625e60b98d1c82430d4c0f881ef128607cc4bc89810242000419d87bb22ae103c23680c7051209d412d8d48930307c44c082f119ee07c44c181ed12b204cc4c880010e7e27ac11389fd1a8a0c5c6b149fd937a088a4f5c051189126f630c860b0c5a14ea4bcc1f103de250c0f6814b02920f244c7812105e22602479c209003e008c001800507de07cc0f681ef07e607c46248155008633dc0a488f3137a2754127821101d623e44f548f383e207b4624815519ee052402183ef03e60fcc08c88f315a22a14127821101d62c8c47cc0cb194523ce0f881ed02920fbc0f783f309160bc4127818d15be297c2e5c1711a3908261f783e907e60f842e5820913fa2de22e5c3ef07d20fcc1f085cb186e279463b45cb840a31a42e5800302aa295a45dc1f303e2089c0218075186d172e0f881ef1286082445d81f1130607cc43f81ed12b223cc4bc821b1b820814001860b0916295c6488a010b9623e2500c1f1132210cc2908c7e91f307cc0f882091176260c43f81ed12b223cc4bc821100ea263c63481211b8a009245dc2090006186430581f303da07c4189814918da23e41138075044630dc3168c910a7631fc29088bb0086264247cc00303e207b4189814918da23e4104823712d30fbc1f483f307c231da47cc1ed03e2297c09689688413082463448f3800600140f981ed1b7908260f981f1041201d461b8c7907de0f8450088f9065a23cc6e0820903e607c403a8025000607b40a583c9131e04846e2cc8d061626021e4c6190c260f226e0c1f103da256400281ef031e264c0b98c7091e708240f981f100ea30dc63c80251402000c30c81ed0c26046c08c815518da052c28988f300862b940c3850b0a5e31fa479c61903e6184c48588f30616144247cc1f303e22b4c4c1804311f1280600181ed03e22802104cc79000607b40f88c6904122806189814918da0c5c6484209844e000c00281f303da07c4500887f12b208246dec29b019603ac633420980220fbc1f483f307c208245bccc370f0b008463b420980a21e141044a01844e000c30c83ef03da0fa430983f307c207c408d811918ee00840fc8c3716f205542858c6d0296144c297818718fd27f601e80030c320fbc0f981ed03de184c1f981f11136250c02189d51b7a0a6c50083130422093c63c81f9041231a44fe878d02aa04748fc8c6d144e052c28585130a5e106c63f4a0183e207bc4a181ed137a000c0a48a01025a31b26dec1ef03da26f40f9889b0006001407589eb0196319a6dbc7410e3d36ce1a182229a3f136468f4daf868e0cfc11140f380460a5410140f181e200240794dab86c20fe26d3c081039a12dc6d1c18d1b3f16ec3a84d9b888a00b42184d9780da01cc27183a2917722ec09688869b2735d418b8d069b1f0bdc1c882fa9b1712645f1477d85b613443aa453d8efa040a29cc53d0c0a14e23fdc0cb075e072a2d5c4cb0b561fea6c3c02902a135fe6c382fb03b7076c1dc81df0a5a35fa6c3c3bf1656077c6bfc5e509f535ee3108d77844a088c17b82fb076e0b7c1a3830907f135ce2ad8553086535be31680390b3e16742f0852b250135ae301860f09710a46149828d07f10a2e145829107f1359e1e085e90e111d4e1ce87529abf021425684669ab718ac3234d578e7e013a6a9c51d09d9353e26c8d4b8bc212ea6a3c62b0445350e0118481052a03025f5c6450d5a2faa69fc235004200ac3158c1f0402015469dc223077a0cfc0294d3781a648843e284189a67000c0fc82209a5f09bc00281fe9a4f00841258d23850e07fa68fc2e101be0442686c5e30d9a1c1a684c657077a0ed40d948718bda)) (q (ReplayFast.packedGroup 6 0x3772169c621077a0b7c15e82c307f2020c1af82f90e6a09c2080c4d1020215248b5427b8b42180c2cf41c38a42106a0cfc5b90de10676011829503fd05d633a875482bb011426781c30c0104762d986e681ff37f408e8175033a03fc1c58387071e2c545bb8bc50d2219945dc8409175503fe08e81ed033a2a540f7915f1bfa37dc8bd89cf076603fc52681f113160cf42a881f3120a1c440f1815d162a0b4c95b415d823a06740f1915f03da2a540f9890502ea07c44c580ff149a1c4419e81ef1bfa37dc8bd89cf076615440ae8bc10bba198433184c9175616cc37384cb030506760ba80ff023a29348af89610aa20cf40ce8805099106768af811d03c603fc52681750702258419e81f303da05c445e81ef1bfa37dc8bd89cf074e067448787110cbe19845538683018e024c1698c930e3a0d743d2827a833b1c4416d84d1135d05d607f811d149a1c446fe8df722be07cc0f681e303de07c450c88a31296271c2a8833d22f6273c2ee817506fe0e0c1be89e7149e27fc3328691146a290c61685aa82eb06740f681ef023a271c8af8dfd1bee45ec4e785dd14320e9407f8a4d03e2252c19e855103e6228c38881e3033e0b4c16d817513ce243c26486630dc228d43c984cb0b621ed20cfc71103c64ada0cec1ed03de457c6fe8df7023a45ec4e78a19138e0e9407f8a4d03e2252c19e85510e22078c1ab8a9b256e05d60f781f3114628648af82d305b6279c330890e823b37f46fb915f0c1607b40f783e1023a05d4361918882eb457c08e817503da07c40f78177127a03fc4e5833d0aa21c440f988911bfa37dc30581e307c206744df84cb0b4a1ac441c88030b9e46220cec1ed03e207bc49e89cb067a154435881ef03e607b44488831106e1e4c5bd8301139a197c3f389c8823b03fc8af81f303de25044ab8551067a047444c819d033e28443588831106e1e4c5bd87e71436197c38a83018b4e1b7a0cfc1ed03de26ec2e881f31132250419e85510e22078c26585a5258906760f681ef023a26ec2e881f31132457c4a080ff12ae0cf42a8871103c615b40ce8a1109964b120ced15f0ada07b40f7811d137617440f98899128203fc4ab85510e22078c0ce883110721e4c40184d11436197c331871513c61b9a0ced15f128203fc4ab833d0aa21ac208ed15f128203fc4ab833d0aa21c440f981ed03c605cc2d488b5023a1c540ce85770ade067c547865f0e9a2a5a0cfc4cb01261ed43ee8476833b07b40f988b51bfa37dc8af81ef0d6220dc5bd87e7152e197c33080c7151e1a0c04a8c92823b457c4a080ff12ae0cf42a8880481ff37f46fb915f03da07bc0ce819f128204740b9917b139e03fc35e83011522046c677430183da1a3c541811919dd03fe0f681ef22be37dc0cf811d02e645ec4e785cf0e1a07cc45a85a91282078c345868d15222a0c2a5811b066a03fa08ed15f033e25046fb81f303da078c0f78899137645ec2e889cf0e1a0c04345868d142a27ec2d1854b066a047407fccef0aee15d466f85050c9e45443f987eb18d20f3c3da80ff02c10c060f781f3113225040f887150d7a169c36f885316f61f9c50d863d0c76460c4e9419f9bee457c0f981ed03de07c40ba8177112224f48bd89cf0d86067c4e683830dc2214c5bd87e7139218f431d91831365067e0f681f103de24f4345868d138626e408e8cee833b37f46fb915f0c1607cc0f681ef07c206744b0819f121e1c4c38389cf074e299c45182db0fce0c0441088170f26292c1c1837d13ba293a533c71322be25840f981ed03c605c41c088bd05b61f9c41088170e461e4c19a8a890d1a132455d86e69497078c0f786e10e46293c19a89dd8d1a27fa180c1ed03de457c6fb917b139e271c1d2896103c60d5c54d868b0d1a290c4ff8335023a49bc92e8300833f06746fe8df7033d243e0f681ef149605c455b419f83da07bc8af860b07c21c1c4e7896103e607c431e863b00ea067c5e180430092243a0cfc1ed03de27740b88a66833b37f46fb915f03da07bc8bd89cf033a462c5e0419d83da2a540f7915f1bfa37dc8bd89cf0bba1c348a581f3120a07c44c58a1903c60b6c26887e7103e208410c819d15c219045d480450a9e04140cf8802833b010c19c8105033a1c8a8c5c1f3120a07c44c5863d0c762b848c1c07500862f0e6328c610dea3162526d15f149a2f0a264d15f03da07bc2644dfda30637f28c4c707139d37f6701915f0c1607b40f783e10e0e37c44e786f51bf9461e2b9929ea30b125c39451838c9a182c1f0918284db0a1c13651838e121b6a8c0d1a3237e0002526c1ed03de29325e4c1ed03e2000c0a54b5197921b5a556c47308a524860f981ed155a24840658b50a2ff0fcc1f082bca2bf457c0f681ef032234e28bdc60b07c21c1a8bac3f307c20b028b5c2db0ea9201e16d84d1100d457e0f681ef0322457a8b2c3fd22c3193c920515f85f20c2c68e51558dea1aaa8a9c64f22a301fc2408468a29f092c0364ab98c3218744ac8a1d889604824aec24b03fd1c2e4ae841c87b3126c15382cc838b00cc07541c3879e483450e41c18e161bf20aec1c109a20b6c3a183d90336067c10c92e1038a06ec0ae41c185b6070c0e081bd07b208649708ab8a29707b454a81ef0766273c54cc60b07c21c2250ec161033204124abc1ed03de2a640b98a1c8e2b) (q (ReplayFast.packedGroup 6 0x1f22245c035091505760f5815ca58f0ff40198cf8a58b147c94f52c38e261c3433d52c18ad20d4c0ca47a58ac61e9295fc513257b10dc21640d581aa15a495dc3530372065295cc569032904f61fe813ca2fb0fec8be52b78536462a95ac6e90da138ce7c980211c654ace7829091033a092c74152b1846e0672956c1fd1a6607fa955c575253d1386270855508954aa631585a10f92111412085e70c92155c29b4cbd8c9e32f279cc3fd0c563ce24c9c62b0482264a953c24b00420802951c08304e14a66003800b1a751cf604284ad00661cf2949c3fd25b113ae25684ea997b021465e52598dd24962948c50323f747ec276527d8fd249f2947c4570cd54a1e28d8feea413194c9045285850e1ba4334527d8ad2375293ac51b20f9354e3298d529523194c54852738a062cba930d2650a3a49845974ab783760aac55b52718d5a19226a3c2371a8d49be32890aca4d719443279074a4cb10342038a10a4c7146c1f54d3b8c5634ea930c405149d4976125819ca4b71ba433352258a3e4892929c503149549362b98454a4930a54923c30b040548e661e915482270bac089523588da103a917c5e90e05129632784a4a44b0c5c8e6521b8ae23752909c2a50aea0d74908c6f500d1483e18580f2a41709d464552098dd24692902d29d0921469634c869510724692900c51f239947fe00d872ea3f747543f4469b8dde1a6a8fac9f9234d47be92d91bca2bf1ba48af8df6a3bf45148d351d98dd21a628ebc9f91551475600e872ea39b15c48aa8ceb09e1471e0aa8136a383166407f4b4d802e1cb2487c1bb02fd16062b98b4d121d12ae153825c894b1294255861f08fa160423448c18e5e4a7c3ed88c08feb19dc36445238fea148a22dc29508b546e62b9878ea36b15c48d8d29d1ba946be2b990cca35b1b7433451a58aba142a8d0c35d23ed467e0dd919da33a1c9a686c31302991cf6218873d25011d0e0dd8d0d0e4d140600d872c89ff140427f8742a33b1d7409c519b905245528cbc2a70c35464615387a096e727945b9473ba426072c39d88629abf0a94396878d0f3e464239ec5a9095a1cf46af5195854a464612c89e90415462e32a8272a3130d7476751838aee114a5b9cc4b16e608d402a822304020b741de8daf07f145ee25685a09a77307c11b82011a7607fa8b6c317041945ae6d78052a2bf1b448a8c3bb0e11452e18782029e73194c3134f35893637f2767d1e9227d3a8600d8ed093f7120c4fd4dfd854e1d22258c4b10952187a6d5c59522a521be13a886e9b3715cc3f487db1182206a6a9c59508d1350e3c6820e9a7f1e341064a8f8e5a2a3a62dc2a718b534363b7817e99d746dc4154cbd8b5232f2664c14501e932f66af84ad12921cf42d34c2d89321e3a602c3b903b92fb624c916c978b11b422d4bc38e5e12644934bc18fb632925dcc01b1d9d2eae1a1816496ff006c5bf4a9783762a5a5d4c5ef03b92dfe00e8ea0942328448e68d5296ef006c765439f873e09c259dc01b003a3aca58ac5031f712b862818eae879f0f3c42b4abb845a2e3c4104ab7a45a106254dc49d05561d2254bc52102712a5600e8f8e952316542354a8f8f3e2942544c7cb0fd21c5a541c22700d9299e21d8418949f14744134a4d86ea09c2525c5730ea927fe4ff806c946b0a9421d880a94370a9462d4a198a063f0a50ac3c303b9284628e841a941f146c20e49ff82ca05a42b1807093f7121430f49eb8bc233f24f3c5130b4d278e23584670bbe16dc2cd48ff817a23fc06247678cde1d9c06049dd83de07cc05e49d38aa61442357c1e50d5d273e1de8052939b185429d49cb876a0fe223fc47b08fd271e21d841a8883110403749bb876a0edc5e349b9872a49e2378c6cb072e1bc2497c46b1bf624ba4d9c3b7044926be30186050a21267e30786150a21264e015822293173cdc79c84971e691896015862492c30d0c0b4494b89ee252c27d4957878607824a5c5b50a21018e292844300c5250e1c980c692830b04110493d896a1784499c5e709f50a5e14b828f07f1243e2b98452920b0ca417b48fb86ba44fa45ec35305f1226601b84430a5210ca41cc5b50b7a11a241bc52709ed1c5e20e871709e1201e1ba82f88fff007c03347eb8b1e197c3eec93308d51f362b484fa8f9300b422284328f5f15cc8c747a986e60be2287c03708651436287860d0a1911fe23f861e8e7b1cf423547a58ab210b23bbc4891a211dd63f484908eab4a7427747198ca21c623a6c2a519911abe38686ae85a70d04169471d8e261d3238ac1eb100d1c461da8daa8dcf18a43bb46e180f61dd2167c08b19d5030e03e80c280b70edc02d410185b604020bac2cf02e91b0e03f89428593007c164410f9c0e043a35ecb3b178d069638781a484db19441364683810a264a339c07f1a85197e32988fa8c03020c4cf44bd86e612f22f8c087197917463148c048b9f0ffc3e445b18b6617c21c0c657070105161df814481770e7c05d45ab806e1ea22d4c08513d5169e3168bec8b4318a46cd40638c5a018a2cfc9e51a7d15460438a0e8a93155c5da44cb89ca1ffa264c0870ce50d461a887cc88ef0eec68641b38cae06ca1d3c03516fd0e962e087ae87170ff4912438788da119a1c1c1ff000a09c21c0c08b08d10df61fd924886af0c3c0fe433d893a0aac560433586be) (ReplayFast.packedGroup 6 0xfbc1f483f307c2328c68e8cf719a231dc0dd8b9a88ef182c30e800f01fa00b425d443983ee0f3432b83fd0c4e07dc1438d63122a0f34045845713fa2bb40f983f307c207c43328663087201d41618d631a8a022c4fe8ca3036611dc6ac82ab086e18a431a8d4d093a2fcc4054439994635140f981ef07e60f8431c8a990c5235641618d4d055620cc24e8b5916ae2d4c47189ef08721be42d9871c95db07dc1e683fd133318ac070491583ee0f34143827508da07cc0f680a70cca469448a860107de0fa41f983e11b0631da48ac3e907e6195c1fe83ef07c2093c674924f01c218640f9861d03e22a643148d591ac6112c6a686f508762bb448a80431331295e0f981ed14ad46960fb82871891360e4368ca299d3182c1f083750e121b4a1e6c1f70c3a184c1e64b3986ea319232ec60b0c3a18a425d41f78c1607b40f783e90c3a184c1f080a7090e197433281f708ae116407f818f06f61c2436841f79b060fa41f980a70cca1974309861d090e0a640fb8b39000a11ac0fd83e907c246942e7858f06f602ba59cc3fd07d24d920fbd36d07e60fa4053829903ee198c30c83ef16724db41f483f3014e0a640fb8ce90cc62cf630c83ef0c3a2cf29b9c04911094dc612d8caaa6db360c309861d014e121c1fe83e90cca19749b2c3e1001e0f5422e80ff06f62a64368483383e607b44194d83814e184c30e848707d20fcc32e86650cc633a49b283fd05324db4113823711be1cb43c68da11b064c946f8536f9ae2313405c8ca6a6db18641f7861d0c4e2cf6314844b16794d961f983e905324d9430c861303ea4db42858de6a6db45dc31b8694a6cb000c61c4ce98c261874053848707fa0fa41f986650cba0a6423681f303e24d8c674872f0f7e4d9427e840f086e4db29b2c1f303e24d949b6c24b00e94d9631386350d2533a605383f307d20a6413a8ce899f30ff467c5363803a006c6344ce993ca36846748d83003a286c6f840a7852a029a9b0c0ff0c32182c0f683e90c3a0f849b2535f99de23846324a9fa3d21d8a46fc017003a30fa05cc49d087602e245bc61d0c1612ec30c844b03e607b46da8c59197610ec419ca9f0172237c06888b6817307cc0f68832814f029c2408d50814f09d4236861d0c2611342438295051202e4053936126c64d7c9b5c60b03e607b430e803126d312cc07653678ad20d4c07f53658dc20dea9b1c3fb0072003a9b0c6130c3a113424380a705120a542369360a43310ec90c5361889a182c0f981ed0c3a0fcc1f082bd26c203ac078803309654d8613a935f9a9235641ec8ca2a6bb4d746da8caf07b236429aec3ef03da0fa41f983e103e20b346ce9243195633fc24d82ab136e25ec0978a74859b4d7465d8ca7054a125c166535d89320f6416682a31af933e60138cf8a6b70c0c17b4217842e0bda9acc30b0d2d4bee1dc92faa6af4d240b44d1f9a3e01d29aac5e309f54d4e27d84f90aa6179c29d53518a76252a9a7c08501e9088e11182df04494d3642188248f371c243cd85e909f54d2e1a482f6a69315642af84f6a68f0bac08a53459ea63d5c24b8f50a68707d434c53418aa616fc30f4add80f601fc2ce45f7877a0edc17d443d805205221eac3fd15b90f2e209843c838317fc1ea83cb0bee19c40e0533f80fe003a99ec6210ccd4cee26e8486a67300840ff533785ca0a6299ac4df0cdd4cce1da832c90c70ef41da886285df1394177533184fe090c0ff52eb86164baa997c2e703fd4cb628f84ec96e718b45b9532b873632b2994c50909f14c9e00c871e93970cfc4e54d778c46002c6bb5325854a082a476c2b111d9273e19f8a4d139e485a991c6e90c9a37dc36985e30b6a1662406c6f510194c860088275050e43dc396879f117a096a98fc95516ea0c4c3ac82f705fa4b8a92fd25f205a40942b89022a4bf497c2bb857521194c7685190270aee423a11ec31f04794c6e461851d21114c6632b808b06d20acc13951af93a613e2497c92f21aa40d42bb90c4925f24bc2ba8571206524be8d7903c907320e44974cc58ca2331298bc08b262b195c1375313861607f2422ce2d02992036364884510194bfe97f827aa623007c1f1530f863e00d498182f6a61b3fac850852121094ab615692aca43f0bec90f82f8a6171f4c984c8090f290e7e043839f03194c1e81586f5204d4c167d5850321a14c0e190834902914c0629c85370aaa10c297fc59b0b6e2f3a97ec18d25f70efc17d52f9860e0be2956c23125592ea60758ba901dd4bde27e858090c7194413941c7838e218a977c5c124f14ab613f92ef0c424ab297ac03506520872979c373010e09aa177c2ef02214bc61b483750e0d4bbe13f82ad1a5d4bb6001830b05ee4bae59b82f8a5d30ef417183f8a5cf08dc32c81fca5cb00842e8824b0cb207fa971c155002a049a970c0370a5205b40a447dd8c421f74234492f8aa624ba96fc5b50aa6177c30f52dd9bf64a0c23552db867e0d1434a4c21887e308432152d985460a9c86752d78aea1d0a2e6d2210b994b562d08e4ca5a301fc0448ebc81cf039c0ca52cf8c521cf2965c0b71981129604484a485a7086c169471d83d61c7238ac7130e291b9e01b86e696e700ac5b94bbd802a2ef2220c02d08811fae32987ea949b19545264175898a05d26a9c0891aa52a460448a90913318a444c47c98c52)))) (q (q (ReplayFast.packedGroup 6 0x14846f4465998a232bc6df8cdb1b62055428f8950842b0f2430c80a50916182c29d84fb10f608541ff83ef0c321ae405283c9046e18ac32c8644842f31540aa8cde842b0ffc05283c918720c2c17c821705ee189c10a86cf001d21ee1f983e100060b0460f40419936010461d46f98c56470a14ec0390539109e00b8be2843f08dc315821e853b18b45bc404192aa325a01fc1f303e2010401f887a84ab126465341f5844e07d45fb820c822f11b45b040a584aa029413a80090df207b40f881170296286c2898d751ada35f46b8880f084e346208bc1f303da182c30e84b307e60f8415e80f100121be45648a51022e0a7415182a71af90a76004800503e607b40f8825912f6238c53a879922b2106420e8437008a04bc0378c42822f0fcc1f082bd03de07c46da829d19b627bc4bd811718b52b265418dad167a36d2541c499093a372a528c3f307c20af4305861d096607b40f781f11b2a36746c88cff19ae126421389ef12f629d408b812f17c5286e0f681f10292052c18985131436367419e8d90943729444c4d14715511be60f981ed0c16187425983f307c20af407886f9194d1b3e0c586cf03891be665d86f91955248665d8cab0e9a329a1c4c29b071124560f681f122b2451420e820f0a263432474c8e119bd22ee0f681ef13de032c4e0454d886e2f7a166c02900dd095605283c904ea182c1f781f303de0fa430e83f307c207c425982bd15be0a5412a8d951b3a490c6c88cab18f62cf415589ef11c603e40498c4f11d20194010898884ab0f2414a860b0c3a02942598adf07e60f8415e827503e607bc12a82cd0a9a36d46be8cbb1912126415188ba8a9b0b341f983e1057a07cc0f78b3d0a9a329c63382a5117727bc04988e28a9b0fcc1f082bd03e607bc0f8842704b227bc4bd88e30f32024c8ac914518f231fc105854d11750956305861d096609546e542cd859a32bc1ec8db491d30fcc1f082bd0c16187425983ef03e60fa40f88d951b3a490c6c88cab167a4d741558065005225ec4718045189d09560f781f11b5a35d4659849d05562a3c4f7897b022e337a052c0a5163e071630583e90c260f8412a40a5814a07140528d7d014a09d46ce8ce3003a2a3a0e2c1f303da0fcc1f082bd197602040e240a587f6182c1f4861307c2245405280810c52189c326825586f6167407f40a584ea029412a88e8922b09d4052825507e60f8415e81f303da03ac474ccab194e1be664b82a504b21e648a2879f03e607c44708a1b264a30ec0088a8284ab00b40198c3b1956329c64b8015143502961fd8255014a18a432cc6590c4d0956213860b0c3a032425c83f307c20af413a81ed03e200dc2d5814906261be40a5851305f20d4c4748477122a0ddc12a91a71aea35e42b88d8c84ab1e243c59157105209546d291551b5124562138915041e1e248ab82551b2a36642b98d24922b35d46bc85731a4123a630586130b320ddc2cb46f98626109c1e4827503e607c40fd81f500da1be412c87990f3e45148b982f1234e03fc6ba869f8ad22da2052c3e10c161c24213861d019212e41f982bd079218641f781ed03e20cb4052897b14ea2d64594812d1a2e1a7c5aa8c150d71109e1f783e907e60f84474442383da07c4211842702951be6305861d019212e41f983e1057a0fbc1f48d95189e490c24d82ab0df102961f783e1065a07cc0f6849b014a375c6c98b3091d30a9c15592428df307cc0f8897b11c6010c564447783e607b4474892087930fcc1f4829903ee07cc0f783c9017e01e4006807b08721934313917504ea0fbc57689150c562a642b4824f0df21b4c33383530d0218a430c860b0c3a12d42258477116e4dbc59e84550fa61f6c40491eb0cfa0aac9b84b3d892e126c65746f98dd21be2576c1f303de02fc03d84390c9a0034004863983e218e223bcdad1966182c30e84b50c320fcc1f0844b18aa10ec160883287930fcc1f48299011e09d430c861d000a001c00f8c490792337c23b844b11e636b223bcd9503da07bc31491c308ee10e21e4c00707e60fa414c801f000a24542b4827500063124047860b03da07bc30e861315da0f2431486272386196c21c818d06a62cf425c92810b2e144c2b484f30d261ab46a4825b0f321e7c411917326be11546ac80570936330a59ec1f303da03b40758489053611548f387d31b3a36949848da88793000c00286190c1607cc0f6861d089612cc09080ed08760f246578db5054e126c5b6825895db0fbc1f983e905320c44003801f122a15a462481f7011e1864305861d0c260f8438486b915da165c0cf894b0a260bdc1898b3d0c421964321844b0b5633444aa8cf6967b001c31386670c5218c44c0812095db0fcc1f480070532007c0018005011e186430583ef03e607b430e83e10c9a470c3158629049e0af422584b3167a03ac45b81210cc24dbc21d83c90da60a9465783530936479a48ac3f307d20a6430583ef26c219348e1862b1532457c12786d10df3198459e463980de1c940364477831a0d4c658825a8873182c309859d26c10f36120806c84c7182c0f681ef0c26063c0c683790b2d097e305861304c6021c8e041f783ee0f3404583fd0c3a0a1c30581f303da07bc0f88915087203fc3ab818f04be11dc014814b0e4212ec21480e088ef0d4c0f981ed08ee0044001801f01d6) (ReplayFast.packedGroup 6 0x31ec627873101f22e5c45088dd123e025c22b891884a707cc1628caf18ce30ec39888e311ba094c4818bfd1945238e0f888e312ea0114021818691c707bc129809119462ff450b473183e607bc4f988e701222c42162c1f303da07bc15189f314ee239c58880cd01222b0463f417b891615a430581ed03de184c0f880a502f616642cb929b254a0024040807b0626052c28987310ad2238c6bc82c518f1238e1f983e1057615a447188e5196e319c162c473058923962b488e51b3231ec541c019253d23962b48aa90f1a45cc8db845308aa122443d84f11909238e2b483ef07d20fcc1f08c9719b231a4554878d22e6114c22a848910f51cc66e38d951aea32cc20bc731155105ee24581ed03e216ac0bd8dad1aea105c017814b0292144c1898389000a01e45008c8318aa004c1ac441783da122c2d5817b1b5a35d46ca80a50c3a0fcc1f081f1127a0aec65982a3082e144c471814906262a0c56048e3814a16ac0bd861d127a0fcc1f0848b057635d46ca8cb30546105c27985131b5a15a40f981ef03e20024001802913ba31546418cb101f221e444a811b11c9105e6598dad03e607b40f88bc90296002401489dd18aa320c07c8a8311c505ee2d580a5091615a41f781f303da0fa430e83f307c207c40bd8d912486105c49e82bb1956126458b844f17361f4c2899159228a05340a58419062600a41068c4f008e01244414b1783e607bc236887b018e31ea20bc3e107de0fa424583f3248616ac6c881ed03e200bc0a581490a260c4c1c4800500f2280463d8cd7189e00641acc43b104d05ee2d5848b03e607b41f983e106b2105c0bd8c7f00f222ee15e872082f705ec0f685ab082e07c41ac802f02920c4c0f98cdb117603c414d8aaf94f2350a483c1f303e2241a45dc5ab0c161874259441783da07c41ac802f0296144c245856903e645fc55780f0871300bc0f981ed0e420e24076417b86b216ac1ff80a5091635c40bd8c7900f237344ee88f3189905ee24585ab1ae20d641f983e1057a122c61881ed005e032409581f303c603ac0408cd502f634821acc5ab03da029424585690c3a0fcc1f081f1127a0aec1ac84171ae22fb42898bc90296002401489dd189a31e40098c2c882f16ac2b481f303de0a8c20b849508a611b443d80c718fd12563e987db228a11d68f58471955229ec8fb44178ad2126422a89150fa50d6620b85ab014a15a409581e3195e30bc64f835918ce05ec64b435983e607bc063846d08a61f6c8ea8c9682f715a40cc80190e5e0cec39387db0eda1d642298455237a05ec23a8471092a0d4c1ac81cb05f228dc17e87b32346152c091441787e60f8424582bb0b5607b4052856903de07c420b8caf194e22ec1a9818d05f60014004807b0626052c633851314022c5c3e28d198faa2ab245dc0a507e60f8424582bb082e329c45d91591a320c4c2458ca70ef345143bc820e9a3316ac65781ed03e2053421e8513162f271c61d48bb8f3209743bcc2a51975105e0f6861d0b5624f41ff848b0ad207cc0f7861303e2105c0c683530ef22f240a6926700ce0c4c564849923ce0a8c6268c79090e22ea564cd71131326248fb4a2398fe314415180f911cd1de62d581ed03de18740f8851317da35c48fb82a30f321e7c8a2820f22e60c4c2298149087a11b443d80030ef231fa20bc1ed0c3a16ac49e85690c2607c4002800900f6052c2898487082e0b34419821511762fb462844178ad218640f9861d03e210dc225806d04962b2422a87d322b2105c6a648f38c32187420888f2814f07cc0f789dd014e02fa483c06d0e4a0b32479c44b11e5095612a8d74859b07cc0f882cc8243048440cc1f303de2064511890701222c5a20bc4171966105465d4d0d84d2189a685c60b0c26021c09e859c99d3029406343cd8c3207cc30e81f1079a112a658cbed19bd105e564841697e707b40f78087031d2e6e24c880f22d2113a5bcc65104dd2db614d82a31b32021c98a826296ab48540694b5383e607c459ec0290042453a594cc3b093a3162576c569253d294628184ec947715a43aa489783e607bc07c8199112d286e044818c940307cc0f8806d00de089c21b818692f700a40a54951800a182c0f681ef0c2603fc0c6859891af006439748bb83e607b443d80f904cd21ee0f981ed10f622ec46d8097115a034446b48db83e607b40f7889501a2224245dc1ed03de02540668093136921ee43d8093117521ee0f981ef11b6025c44e4215986e10ec63f41fb8c1607b40f78613001a0ffc2cb818e814b0f2405289e503e607b40f78215006221ec0e2808101d603b40c6818f053612241a9856903f6479c22a8c4f0d9f1f545f741fb83da07bc10a887b038a0204367818f0ad206341a980a5006207cc075829b079231cc0fd8d951bae4c849088dca90f71b3c1ff86f901491b3e05282150d9e21ec10a86cf014a4dac00686f890f70fec31691c28d9f182c0f681ef0c2607142cb86598102063a10ac0a5042a18b401c83f307c2250405282370791109e24d82a70f290856052848b042a109c5368c9b1a0e332c6818d0b093200545008be2884f0f24052848b042a1864305853b0c3a12d44f281ef0cb21b3c2138c551876315c61f849912a228ec08d870a884f1b3c43d8cdf192e1264213487b8d9e05544a889550626305465f46cf8a3a)) (q (ReplayFast.packedGroup 6 0x4846a4812104a605ec07f81ed03e200240a482bb00f2328c20bc31306a6262215dc2bb024225a2129c48b0576094c052817b01fe0d4c30c860b03da07c43b5889513ba31fc63c8c8318f6105c633802f0296003c1ff8532912b1dac12981ed03de05ec0c786190c162f2429984f9038a186430586130a2219348af476b84a607b40f7817b031e0aec09080a503e20fec2d58037001e052c2898d51002207cc0f78731018e11b46aa88b11a391cc6638918719090aee24582ba8cb307b40f78658857707b40f882bb005e0524090817b01fe0bc46a48d450e9a356215dc1211946094c1f983e109160aec309861d011e121c052860b0cbb12e443d4121891607cc0f88b3d04a602940bd86190c1607b40f7861d0c260fcc1f0876b031e1cc4208844b0242000c01789dd057612d42438895042a21ec32e4895903220cc63341218c3a18640f681ef04a605ec3b5818f0e62104422580ff07c2029430581f30c260fcc0f8814b02920bc429983ff001e008c2438121042a0af425980eb10f624823b5c253014a05ec07f81ed03e200140048bfd02911cc6398817b01fe0f8412981c505ee0c4c052835303e607b41f98203000a000c00382bd01d62a746c88ac9195d1cc60bd80ff07c2094c30c860b07de07b430e861307e607c4178830b029a05249708511005e12d46d68caf1a5213e415d84770ae636c235fccdb033231fa32ecca7195630ec64b8cbb002a357a20bc499054647dc48a879884a705ec07f81ed03de0fa41f083fd04a6105c004818f06f6194c23584618cba189a211ca790f19105e0bd80ff07c20fa420b808906f607b40f88423029511765668af501a229aa211c65307fa186430586130c4e18a429984f90a22182c8af441782f603fc1f083e903da07bc0c7837b0ca611ac1fe81f10296094c305861d097610a4313425383e607b41f983e1010a1c8424582bc82f707cc0f683f307c2122c0bd8253010a22ea129c17b09160fa41f082530b22163c1bd82fb0ed6105c00480030052051c2114417891605ec12984e70b56163c2c883e107d20dec17d83130d7e1dac20b856908ba26446558cc706ba118461d8a010022007c64b91f118cd118664b801506b11176129876b082e122c0bd84e70b56163c2c883e107d20dec17d83130d7e0fcc15d83fd112a2374007807f08ba118445782a315521e248ab8731177e21ea457cc4f18f6004c45748dd8b220f841f4858f06f60bec1898011115f07cc0f681f10e5a209c5f1878d041e083455480d1019e313c0248876912b1dac20b8253091605ec27385ab0b1e16441f083e906f60bec18986bf140200440f981f106662674413476b882e094c245817b09ce16ac2c7859107c20fa41bd82fb06261afc17c83f305760ff42b48ca71ada34846c6835d0ed6051c44a8c4d115e019c45ac0211a8922be0f981f1000a01fc22e846100da31e4928887a912b0d741fe8895001e335403f801523e231e244ac35d00222254450d1e90c35225600881f303da225445a80d117c5225600880cf17c51dae0f981ed166a2a4c0658902882f122c0bd825303da163c2c883e107d20dec17c856903e2144c5e484f7029613f400480290846105a35fcd91130632bc6e1835d1591108e2c883e107d2163c1bd82f909ee1d4c27e860b0e0e0fcc15d84230c323524185894a884716441f083e90b1e0dec17d831305f20bf4273856908462644663835d192e1dac0538c66884716442c782a315521e343c49157084647dc39886bf1a2a319235fc1f306ba311c07c88ef0d7e23c2398c58f09ce25e430d8c92882f35b46908d8d06ba105c0538c78882f0bf43b58cd484a7122c0f681f104a6144c0a58037082e35e46c4851b1ae1105e0f881ed04a6144c0a58029006e00240a683131792122c20b80a70ef21cc46d2851b1b211de6661851b195d1cc60f881ed0a26052c0148037029a0c4c3bc8c6119221cc455447798a362aa463f8c510e6334543c64423a2ce277220bc3f307c20aec6cc8cb718ae0a8c554878922ae105c12e80a70e61105e0f681ef14fa0632129c48b04a6105c21180110ad24a7c6cc44238846094a398c3ef03e607b40f783e907e60f8465b8c6318be0a8c07c889502e222ba211c1ed03e2000c0a483130022108c8eb8cb6884700445764417802215a494f8d7884a707c430c860b03da094c1898a8484a705ec129807f014d094e1f983e109160aec2b48253082e32dc6338a83192d105e0bd83e907e6193c24586190c160fbc0f981ed03de0f840f884170e62052c1ea85330762108c16688df15da36646318c571a624b6467080f903322252398c64f001207dc233441783e2186430581ed150a05ec1fe848b0ad21224230800f00ce00dc0a384170e622b0415191d11b311cc60f98a231b21105e6bc91d11ae1094e0f886190c1607b454283f307c2122c15d817b07fa07cc0f78253194e31e420b845708c2003c0338147189a03e445088dd012e246220bc3fd091607cc0f6887b08ba003c0338147189a1cc407c8b97123d094e0f886190c1607b454283f307c2122c15d817b07fa15a4129800f08ba118420b8cb7195613c43bc87e0882f21ec642841718f521ee0f981ed03de21ec13382c5161e02444f642c58196033c552425387e60f8424582bb02f607cc0f681ef006e00a40a382531956) (q (ReplayFast.packedGroup 6 0x4840f8876b0e5a0a6c3c6820d03ea0c4c0a4800916f1027e01f809f130204840f981ef112600fc3dc843b0d7d027e01f812103e607b40f781f1008a24fc4a981470f721afc3b5809f0196319c0cc8c96828f35343b588f9013f07b40f888e2809f4a54106403f813e04842a881ed03e2051c01f85ab006e052c289804f02b6319c65b8c9f192e248c00987e9253e02342b48cc708530dd407f415b807e00dc1fd8121010610a4007404f83da07c401f803702920c4c0a585130b56027c0908551009e34c469e8ccd11ba248c94f87e9105a15a427686a901fe13f435682f10d2e34e2027c1470242027c0f881ed007e00dc0a585130b56013c6348ce100264a7c2b4857501fe0dd4677404f828e04842a8809f03da07c401f803702920c4c0a585130b56122c1f783e907e60f8400a804f18c631e4398872d19064a7c3c6820f011615d414d92171925013e04f801503da07c401b8149029616ac09085510c1607cc0f7861301f206644488875113600040ac815b083e1cfc8c9889d009e026404d84c105a211b45e7859901fe228c97882f10b4a22a444b83850d5d00fe0a3803f18fe336c245803f0242154469481991ae207cc0f681f10de632bc01780830e42052414d8313155d1bce04f803d0c3207cc0f7861d01f2112c44d4147813e00f40a386f3011e186430e8a1c84bf0c4c1994147824201f40f881ed006e052c04783fb001e004428985ab03e607bc3dc825524e6355204fc12103e607bc04f87b90de6007c624409f807e051c12f809f18a11de61138332813f00fc04f803f024207c40f6843d05e218643058029029614cc1ff8d4d0042466204fc60b005231fc09085510c2603fc04f859d027a00846a6409f8c32182c01481f103da052c29983ff0242154469486550b1e241c6d6800508e6293466d8275013d097e01f81470242154430583ef03da0fa430981f10b5600dc0a5851304be1de4010883301fe25442cd81b305f222be6e08310906704841ba8d550242154468e92ab1ad11de60908551188e315c94f85690aea2ce407f4429800a07b40f88037029616ac1fd812103e6295c39084290b5234344a8425f84be048401b813d03e207b40a585130b5615446238c57230e31520a3c011028e353412f8c488de7048403e825284bf11141664147802204842a8860b03e607b40f7861303e21ee40a383fb0b5600dc0a4813d001e166412f8bfd01fd051e63f801919b500fe09081f303da07bc0f8803f062610f4379814718921ee445d46f383da07c401f8313029a144c20d87cb0e5e0e1e0908013002a09560f981ef18d21ee4668414783da07c401f8313115e053201fc48b007e3354379848b007e35e43bc812103da07c400a81470e5e209c3e587bf0a2610640a584f70912095400484fd0cae0e1a0a3c779002a04840f681f1005e020c52b814b09122fd201fc7790de604842a8860b03da184c0f8803f0a262f240a6814b001200bc0a38cb709f6325c00a871f228a083c106829b044e485c651859d04020bc40d941478ef2122c379803f0a26051c3e58419091207c40f6814b005e00f420886190c3a0fcc1f0844b058620ca1c4c4fd09ed0e1e1c3840e828f2f2430c91e1124608341138ce119a230e44a5403f8ef200f420886190c3a106c3e591e1041e00fc0a3844b03e607b448680cb1541051e1c48146807f1de420d87cb071200fc0a3c923192d00fe30c84110c1614cc20d87cb23c2083c14d8779030e0e2401e81210c3a00fc0a3844b106624f4555813c807f1de401f872e8ef31bcc20888b107fe1de420886f31162122c0f681f111b630ec62688e3805e2b441c448db87fe07b40f880290296144c46d8011104d236e0f881ed0052052c289848b024203f45008ca69163186430581ed03e214cc4bd8c568ef307b40f888b10a262f240a58009005230fc2458c4d0ef2238c61b8a79003206643c68bdf041e033c14d88da91c7094c09048b188361f2c458802923aa30fa458c121104e0044007807d116222ee61b8019187d22c6008848b1402006c63c4779824215443bc8c4716a634723bcc6f30242154469881ed03e223743bc8513029a052c27b8313005e13f464f88b10f1a47e43b48419091212646969235179d22c624581210aa234848d38d348ef31de40908551091634841c48c9f067a34d23bcc1210aa2122c6908389193e106c3e292210f821cfc46e88bb18e203e4027820701a6127469a4389824207b40f8802f01060e2418981488de7104424581210aa2186430581f303da07c42738533150a052c189802f00521bcc6908c47193e237469e851b18461f2c8f0820f172e2f7a379c1f103da1864208860b09ce14cc0a5802f0242238c379851b0ef222c45ef849d1be922c60f981ef002632443dc8d628de7238c0f881ed0c32104430584e70a66052c0048a850626122c090841b0f8e1f2c8d9882923c222c432a8375242e1bcc14d820f1b11238e0f881ed0c32104430584e70a66052c0148009150a0c4c2458121189a318428d8c230f8e1f2c8d991e1011a083c90e8c64917704842a881f303de22ea46ec1210aa207cc0f7801318e222ee3dc8d1c916307cc0f7808d0e5e004c64987b91ad122be2898826912b4774107476b93f2082a15dc1f303de007c05f4253851227720bdc46d0f5d048624581211a8a) (ReplayFast.packedGroup 6 0x7cc0f785cd8512031a2d2c4890f1d15362e6833a879b11cc8c743878e5a211a0b8c03f070e341c0b8846d03e607bc2398c6d0793031c14a83c8870f00fc2a680851936022c67f8009000a0e1c63681710c9e0ff423683e907e6189c8ba85a510f60a6431c8a6d0c5a0f3468780b91a0518e601f8c6d0c7233ec6af8d0e8b4b1534042864f09e1153601f864f07fa153464d8627007e16a4681838718da05c423685a5091218e401f81f303da07c439787cb083210dc21d8c430c56009c03a8cfb01d6089c14d876a8a9b03240b8846d007e0e1c636864f0b4a13c61fe8460870f05c4236803f00fe334c67b4171807e05c4683864f007e343c01f8387193605c4683854d05360a9c1558cff19f6022c1378275007e13c4636886d14d9153601f84f118da0e1c64d854d1a0618a401f81710762341a2a6c639007e07cc0f8849d0e5a1cbc19d878d0f96488420c80d3086e03e46218075044e082c1208cfa870f00fc0f981ed070e180467f81711a0e021401880eb1a1e03b4244829b09e231b431c872f0e5a204c3cf867d04ba0964340835304ea4a3c07f4387807e05c468385a91a0602142788c6d0c720e1c01f81711a0e02140f981ed07e60f84001854d1b7918e601f801919950e1e0f981f10c72009c4fe838700dd18e601f8cfb1a2607cc0f68c430b561224078829b0ed6089c61c8cf68b5710ec5ef454d807e05c4683808b03e607b400880030a9a326c0a680eb01da346c14d84891a1e1cbc40986388a9b00fc2a68c43004233da2a6c03f002215343e1803f09e231b407c81711a0e195c045886d0e3e09d48ed826f0536034c24e8d0e8a9b00fc0b8838b1a0d13c601f81711a0e01fc2458cf68317007c2a682ba82e311342d580a503161bcc3c591c30de600fc2d58cff089a02940f981ef0e7213c44ee926700f233cc64d86af08a21f6c8f5803f1936182c0f681ef0c3a343c25c82a714ea27bc0b8825c89e3023c01f84f10f8718a46814739814a182c30e83f307c245d439c884d09651e2e006800713b91ce60f981ed00f203b400189dc8e63122449b46f3807e062c2d5844d014a344c30e86130c9a1ba4243866c831711342d580a5007e344c0f681ef038a062c0c780050e61062e2d5844d038a00fc30581ed03de184c2b484530fb647ac0c5818d15ba31b401f88d71995062e01f8d13038a029467f81f303da0d4c0c5825d05361bcc64d80eb00061cc69238cf68de700fc1538d0e8c731e5468b409f81060fec04f45ab807e16ac68d863908a61f6c8ea8cca8d5f00fc24d8d0e8c7300fc2b4857717e633ca2d5c03f19ee00fc68986e9089a07cc0f7861d0c261ee42438cc48b4b00fc2398d051a0d108e0f681ef08450f2614483c88a9b07dc4ee44f1807e31b400f88f31885122e01180a688471644044818e870f12242a642cd829a0fcc1f092170e720fec925425387f618a4925415b83e618e204fc3fd0016027a0a6c03f03e607b430083ef07c20cb4090c37505f5046601f8cf30a4234f204fc60b03e607b430e9368807f04842a8814d06ea03fc01f811903ea056c2b4809f0242154430581ed0c2607c4004808b00fa020c0a58c550b3230dc61d85130b5631442398b9a83eb182c30983fd07fe16620adc48b0242485c1f983e1001e00bc161411982320534090837505f60c4c0088005242e0a6c561403f82420dd417c803f086e0fbc1f482cd000a00844579216829b027c01f843703da07c40fa8bc9029a052c1668313005e30ec01f8437059a0464129878d234e056a129c8df0e5907d604f81210a2607d40048003006e00bc0148c51187e0e1c1298c36870f00645948be283eb144c08c809f007e10dc0f981ed03e2052418981f518c20b3403a801f044e32440a38cec83eb07b40f881490626056c0f681f102920c4c04f803f086e07d43c5882922aa3194166801f1926108c67741f583da07c40a483130232027c01f8437024207cc10691a7041e089c14d80751876020c075415b8232027c01f843703e607c462c82cd00ea007c1138c8919c6051e211820c8233122c04f8c4d007e10dc45a82cc813f0e1c01f848b0242154404f8d21023213c40a34119807e0fcc24583ef007a056c12781f5070e027c0f983e919aa1694022854f0232056408d88c7119a0c44347869111a6201446a45a5807e07d424581210aa2348430581ed0c2607c44a9817302e225bc4b383750b3613c62d584f082b7122c0908551070e027c01e803f03e607bc3dc8c79143e07d40ad84f1887635c2260c0450249027e01f81210aa218640f9861303e2027c2788d310982011c0248ccd0a16140c44244f1807a00fc09085510b562562260c09f007a00fc090855112b204842a881ed03e200dc0a581491a7a144c189820d0f1a1e2c8db88290d5613042b480ff06ea350437a8d34898304842a8825f89e234c20fac1f303de07c44498045127d056e0f681f1006e05242d583fb007e10dc24581210aa2182c1f781f30c3a184c1f9824f0c5210c4925859b01fe0bc48cc838b0c4e001413487c2813f027c2d5814703da07c401b825f0291051e01f81210aa2182c0f981ed03de184c0f88047009221d443b817302e222244e2887c813f00fc09081f303de07c404f8047009221d40a38d4d0f721afa0a3c43b007d027e1f9848b07de00f404f824f03da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec0ae809f0b9a05c40f981ed1926320c2bb82670e86319c041872f0fb62f2c24480ed0066322424b8c7e82bb024c0ae81c504cf007463441c582ba055c04980fb02e207145e78489070215a4379874318ce16a463f8be30a4232420aec157012618e40e240fb8126055c07d815d0aa207163618c7a82bb03ec1fe815702ba349207dc09302ae07cc0f7809f0aa21734638409f83e607bc6748c7a812712d432c81c50de603ec04f809302bb347469c82872626194407086330cd5024e25a8659038a1bcc07d81f303da180430586130b3a024c0ae808303e607b400d83ef07d20fcc1f0872f0fb6463c22885770912493c70180ed050e0c2c001820282bb1bcc25a8659038a182c309859d01f607cc0f686010126006c6ed826702ba371a133c17103da07c42ba929f154e04bc4cd409382e2006c0f981f108e6376c19d876d02ba371c2ba929f02fa05fc049812f1111057600091bf007e0fbc1f084f909fa337c8d182fd065a0bda07dc01b02e203ec2398d2d196606ec0d1819919bd03ee00d83ef07d20fcc1f080fb02ba34b46a08c5f0ae2463a0aec15d02e2099c6e382691bd9099e0b8874325ae15cc6ed415d99661ebc65b40fb8c16184c2ce801b02e207cc0f681f109f613e428984fd04ce30cc6ed8d2d196606ec3a1872f233e068c4ad88b90ade15b43df833101f6103c2a7815c84cf182c309859d09f60ffc13342698aee1d0a133c60b0c2616740e2817103da18741f087070972099c6638df91a82126c0dd8aa484cf03fc01f83f307c2099c13482c3137a189a133c267193e32ec2bb8be917c219dc5a4426783e607b423b82670aee0b143088d348cb312d40ab860b0c3a0fcc1f085511b5202946ca84730cb232ac160865c8cb315446ce8d950c1607cc0f6861d0102196456f8569091212cc22980330fa603ac404829b0f2a369225ac1570de607b40f784b50aa2108c044818f0ad2166e6d48d9902e236745918da4896b006c0ab84b50b5220cc244859b02e207cc0f686011b222f8c2908da48b3712d437981570b36006c19d876d109a15a40be8a1f096a20cc2448818906702145e78ade9033006c19d876d0a021e348ff87cb096a213404786f310322eb4419484d87022132419c08503e607b4075802702e216a42b4817d0d7e0a7c45184189033006c0b8833b0eda12d42d4808f0de60fa41f0831305f60dec1c0856902fa05fc0998be30d7d166e00d81711a4a34845e784890e5a1e3440c85a91a5202140f981ed041e0a6c075802712b22f7a25ac01b02ae12d46928c9f0cae166c69a837d1a4247d40b88819862e34f22cdc4b50c16184c0ab8d250702166c27388a9179e122400d873182322f8a25ac01b02ae1bcc0b883e907c212d41bd8cab01fe15a43a144b582e2006c37983810ad21d0c45841fb83e607b439787a10fb60a6c22a848901e1078e2b892c4839307cc0f681ef14de26d404988ac82af094437981f303da20cc44280a5038a07ec25a8157196602040e4928b01d60a6c12e879f03c623a462a41e3804235420e4c6190c3a00cc0138dad0896206462a415784a20714052801b08e6322c0ab873110d9055e239816f003607cc0f6848902ae196407885690536479455641578f4230bc0b881f303da078c0f8827704f2325c0e480911102055c45c41c982e207b40f181ef03e226fc4a28157875e176c0e48157156121b60f981ef122e2c6c0488a30896b221412880a51066006c379860b0c3a0324436829b054621ec24484b5112e22be2398936912f35d401c8c1f1aa12216379883310da0a6c44288330036094437983e907c2225c45788b50d5e0dec0448d04916b09441f483e109ce108c1bd80ff0ad22644458d1f1192d22be905887a915336c42118d28914710ec63048198876206244bc29b110a20cc305861d0976225c15382a5194e00e460f8ca2912f0a6c00d8cbb054635f431680390442089c44b8c5913ca356244bc17101f236dc025815519c52216419801b0de618640f981ed0c3a02142d4886d053603c407584890062009c2258885054a31642d58db4910b35c4626843b1032106413a8bb290db006c3d0484d87d20f8407f865906f520ce12886f310da21344198c67110a1e8404281f303da0a6c075803119120a9463c4885910a31fc12881f303da071464180810cb215a43d0829b01e203ac244802708aa08548f1488584a207cc0f685a90066071464180810cb203b4075856909120a6c8f3483384a221b40f981ef106521f66518c490b5223cc6a6486d8c1607cc0f7861300220074634936115ba02fa426c6f303e607bc3e18833a416031a3e1c72d0f3e09741538c888de7182c309835301fe0be43798add0f8631d41858c8c8f870d4c07f86af0f86108c2b4801b079a0d4c17c8d51061637423e1c35301fe1bcc00280091a16182c3098add0ad205c41f783e907e60f842ce80850f86349463d8cab003620140cc8cd88f870d4c17c80ff0ad205c43e1835d1926331c00d8805033233ba3e1cd1d061634e2379c60b0c260d4c07f81ed03de06342ce803f07c21bcc90f81b305f6086c1c546f38c16184c1a980ff03da07bc357818d0b3a0ffc37991610f8520160dd8c6e8f8735b4690835d1b191ce61f0803f243d1bce1a9803f07c2081490f46af81fe182c0f681ef0c26166c50d85968c73) (ReplayFast.packedGroup 6 0xec404fc64f0129025e04a803f011200440539362807f02541fe803f0c9e1b52049c64f076100fe0b88097012a01040fb8481007e31fc00d809f012607fc0fe802105fa314466d86bf014b05545ba87590245024e04f80950082120401f8c7f044e08dc0498dbe813f00fc6a6409382e235c428083171a7d00fe04a8041090205c40fb81f303e24d8c397871f0f96451401f80fb012610dc03a82270482358c8b68d44812705c40e18d62807f025c04f8095008212049b1861902e21cbc3e58095007e182c1f781f303da07bc1f081f10a76029421d8c3f18c20664290829f01261a942448c3b141202140768031065902960b8872f0f7e1f2c020846d0386103c93084fd09ee37a204fc171012a010424093630e5e1f2c04f82150386324204fc095008212041f783e907e60f843c2804103ee0fbc1f483f307c2257463b4097812e34a404a83fd0c3218741f983e10c9e027c0028009010a022c64f815b1a6a0b04623844b0171027e04a8041090231c400d864f012e34a42358569013e27f408c81fb0b1e02944f28d1c814b0254020864f03ee00fc1f483f307c20b0c137837b243d027e638801b1a52256408c8826812f02540208459013e31c400d8096813f01040fb808f03162ae44ee409789121cc46944095813e184c30e8041090e07cc0f781f724ce008c04a8569012e11b46a88c490d9e114a04fc04103ee184c30e84870f16027c05291c3029a028c1f983e10c560b0a052c6130c3a010424381f303de027c3dc8097011e05c4305859d014a13e427d84fd0a26312498f8254814b182c309859d012e027c30e8041090e07cc0f787b902e218640f8850b014a376c66f8d2d1b8e085c2ba85031349029668e809711be0104236872f0fb602948c18dec814b025c46f817b0081027e30e86130082121c21c864d012e237c236809f004602943748a990da215a419d87d508a63542052c6130c3a010424380231ab9027e04b88df0c2618740208487014e01e419d87d508721934236809f0dd22a64368856908a649246a8409f82e237446d08d39197e317400b8f351be1025e02081f70c261874243878b0316007c004807b00fa10e4326815a812b010430c860b03da187430986e1090d024e0b887270ede0572020c0410022024c9b181f303de031c05f807d0149024e020801b002207cc0f780d904cd010604b81570082027c0b880ff0376025404986530392118c2b488050332335c62d8ce28393032432984f081ff055c04980971aa63494104858f01fe0d4c6a981c88413024c04b8d5307de0fa41f983e118be1cbc3f4820914a233320e4d20b039108260b8851f1a7907ee39787e904bd010604980971aa605c41f783e907e60f840208c9f010a16a4419865f1a5212243ce8c5e8083055c04f8093012e07ec0028009010a010410482bb0c32184c28542bb82e200fc30c860b03da07bc0f88c970332251c4e1812f0a6e2902104c209192d01066558653007e182c0f9861d07e60f840f8858f174a03fc231851306a60aec4de82c10976089420f831300de010215dcca71d9e32ea0fdc1570126025c32981f303da0fcc1f081f10cbe119c24481fb196e16a46d8872f0f96106421b843b18ae009c03a842501d507ee04b80930ca6055c0fd85a9195632ec131837d194d098e76782a50e3e0d4c58e41fb82e207ec28f851d1b7d07ee04b80930ca62bb423441f58a06336a0abc093012e182c30e808b179e053416684ba813f024c04b8d5302e2055c63881f50702022c5e7814d0ad2122404f8c6683eb05c41f783e907e60f840fa8c67010a16a4419865f18fe12243ce8c6283eb31ec1f783e907e60f8439787e903ea15a42c78c631baa31a20fac0ff06a61f0a0abc0970126194c1fe807f08ce055c064846082af01fc24580a7057621f204fc7430e920d4c95b409783e607bc04b809f02ae0f2463841578126055c04f809303e607bc05280c724b2323204fc0970126027c2398d2d02ae029492c8dd082af07b40f780870d3a098a04fc0970126027c0a680a502ae072692c8d3882af07b40f780812535027e0498097013e1cbc3ed8157014a49646d08dd108a2114c244856910f603fc14d81c586a61e820abc093012e1cbc3ed8157085229cc696415783da07bc0ab409f83da07bc64f809f02af021c1bc818c813f029492c8cbe812f024c0b8803f07de07b40f783e103e2027c19d876d02ae05340e28473012e072464b819910ca26fc4a2812f025a492c5198a03137a0cb20e4c1710376025414381c8838b05c466f8cb3033205760dd817926ce201204bcca302e207b40f781bb137e06642e5409583e607b40f78095137e024445c409583e607b40f78097012a22420abc093014a496404f86190c2614446e891ff0fb62ab42b4857309f2378a04fc1f303de055c0ae80a5013e031c64181f303de031c04986190c26071463381fb0ad215cc64284f924b214420e2c1711e6a32220aec15702e2024c0f981ef029a05743dc8c670e8615a421441578126055c04f814d06a603fc2b481f303de07143dc8c8318ce37cc64441c5813e05760f981ef0b9a25a20abc35301fe024c305861302de16640fa83ef03e607bc1f483f307c2094405280c705f2055c63b803f0c320c2c8e189bd1295055e1a9873881f700844ae409383e607bc37981570126)) (q (ReplayFast.packedGroup 6 0x10a2400c801110621dc06888788acb21542b283511b0e17940ad49158986060a486c5d309861c3c0c1462f8c5e189a178c64d0dd224342f182f10da524361788df685ab0b5426686848b3b177c29d860d0b39241e09083b18762201a352c08706e617c4352827092070c14184815691f3007c8be43c18b26333c4208377254a1a4436b83c10f3512d615584b491e712ac15393090f311d8e2ba91ef092115463b1835d0aa123c613a80fa91d301fc011819d172a19ca473c43b092e2f7a02dc7ab00b6028a472c37305e5238e16f83bd04220af2052c0150149237e01c862d0441236e992914723511bfe290831706790c760768a1501dd03961ff8087074a0de428a800f032a03941e18b26838f3df446d8f8282631a8c1d6833102621bfc0e3831c8dff1a8c37f48dd940e29043518a4691b7146c7bf48d78016188c1da89b28a9f0ebc2a748d38596010c64345d58ba6175457b48cd958a0eb41d48ace918f231c9b9890a918f011c021898e91770a941558f2491732c5487d46ff875a1bfa132c05d04c922de1cd92ca916b00d4458c329114514d630386150a6922b600180050bc2179407a48a98c9a4ad2451c2f711120bea44bc5831123193c1f44889844608946d78618910b021416248818a5e00dc365c0a709ed0fd605f83f5018116a636585a88c6718cc334414d8a3e053243ec4a708cd03a62f780e912ad21ee688848914cd21b632785ce90cb149c0b1814e872b18e425b83950ea1213601a82d29073146c276483389da144c3e4441785ee105c17c4819881610342c0480589be19aa401c01d002e2f543ee8011249238da3fec15704ce1fae12281fe8fbb007400d80171c191f3e196823102ad1f0e00e80171c691ef624e8dfc8f730c7c9ad478b8606014a360c0850d811e1627d876589ee1d3e9408dff0bc216d46b9815a8e93185430684868e37194438d436787220d9a39dc5e109a6056a2b0c5610d710d0e1a192408e7301fc162473580324602398c2b10439157e9ab855f12c24d2a390c37503670be40d982fa8e3306540c7839519811c4626c815a8de7126c373c47308a106ce19f81b3071a342402946e585e22eea1f8c62d07e11b8666e815085db19ac33686ef05d91b3e296815a8d8f1c8430080f48d87139499a46bf81160b120f0c18f03c2064a0a1c14303290e960438ccf0b2613241bc83a503251af601b84308d63163c27c43e989f60fa427c46af86522f1a352c2f91bb2014a30ec087254a0ec43d445dd8baa1872176c2ed0682055a0b5c1e90b5e046c0b545c78f9e011c55d454f8bba034433b873a82eb05d406883af0b8d128e262867502ea481c251453d86da1b6c1e082fa82bf0eac2ed81ca808b0114198854f02bd0f5e1ed83e705810f4e2f084b887a30e5c0ab403f807e30520b0c3d107a60f5c29e81608d3b006c3aa465f8e9e1cdc0c087fd07a6057a08ec38f023919762ec84c31005060e0f385b3030616c232cc3370d6117e62ed85f883c30ee40f046399bde20d2318c4db02b5187e1ca89428c3b1a8c37d412d8c3a04b44b6813312c904b6096812f15ad187653289530262297230cc391076e055a211c62b006a0ca410484230c4d184e548859506f22d421a7c621069d184624b82a523cd182e18b8521026d180626c93468b9b005c00d8e108b9712741558b548b8f4b340e545a989e61a622cdcff31ffa146c7fb4585887e056a2b6d13b213115463cf877102f910d62f0843489e318b42d38dff0bc2056a25acab30376488a053c14b02a2157c05344b1805e07340a540d9805e036223bc629006e1ef422f852f03de22642f084771bfe15fc0ad439f8bca17ac27d4139841e480c09c436586ca0e7a252c49b26161152245c6f506ba0a94034447f86ba01a21d0c5c7074249e223bc4f713d613ea231c3ff2385118601683fb003e03ec12592c908b311140168070889710ec50844398ad213d2214c39102ad00fe01f92ea884b00fc9764423807e35da1fcc03f22d50fce01f934087df00fc97443e9807e20e21f0c03f25b90f2601f87dc876300fc4e74381807e4b7a1b3c03f13950d0e01f9298866b00fc4fd42d3807e34ea167c03f09490b3601f84b0858b00fc3f542bb807e11fa14bc03f052d0a4601f82d2851700fc19a4267807e0a2a12fc03f0e21095601f8290842f00fc6ee4215807e2cda104c03f1af507ee01f82ce83ef00fc592405b807e016a0fac03f19e907ce01f86bc83e300fc38c4053807e014a0f7c03f0dcd07b601f8764839300fc2c2418b807e0d9a0bdc03f0dc905c601f928282bb00fc39a415b807e187a0abc03f07f10536559923709d904660598e0681ff02040e98cb881b3073448080b98296029e1a1816c813f12642284097892e2f2a04ac57108a501068b98ca4807f029c314804103da07bc04a803f0112063c2b4842325361abc1a980a7013e07dc1f781f307d20fcc1f081f1012e02e407d80d900ea18c433486dd0e5e2124363924e81b300fc04b81ed03de0254044818f0ad205c4113872f0fd2036494f84ef0a3a07d206cc03f0aa2010404a81ed03de02240c78457014e2b7c3158097084607dc6bc8cb716da1daa05cc0a70c560f8401f855107e6010404a81ed03de02240c7845715be0b0404b929b0ad2108c35783530b36186430e844b116e3b3c9b740a7812a) (q (ReplayFast.packedGroup 6 0x27ba065c0f1030644947ba84990195060e0c18f6d092e34ac44e8a3f140a0b6c4f74183855612744f7411190ee1ba432686670222002c34986b302b616242c681c923b20d2c03782e482231ba432686670d261acc00591d9069621dc0ad811108520a3c1468281090e22a4374864d0cce1a4c3598007001604b48ec834b10ee0e642a280b301e2189c31a816b04ea0f84002800900e21f7478a8f9918b63e420c0c30105e20474521411983ce1c3c0c1836f0a822f5a088c3c70bca22a2059c4df05ce0464059811102b6055c24381d90267009c9a740cfa3b21ba4349834b10ee151432680070c4e1b9431a86670d66002c096816b008a0404099815b0b92033a099c6e90c9a199c34986b3000e002c09691d910ee05ac02286270c6a0d2c31586e50a8a04043c184bf0c0e11e48af859b0d9a03c40c08c1b16de2e8455f8c2b02661a8c2a7418185b20704342881f0f5a0602080cbd3171a2d5c49282db180d033e3748693000e193431386350cce1acc005812d02d601140808bdb126a306c6088b6f0a8e130c02382d7019e0f2c0d4810282031ba48ec864d0d26001c313862b0dca18d43c186670d66002c096816b008a04040e041818302071e33a80cf1e390706489893111fa23bc20982070cea42f2080c2d902e2207c3d688150fbe1314080818196ba2d8c5a1853f008e0f2a080c4c50cea033c2508101089a071a0b8c4c50d0905ae31b91c2825b134c39d81711151011637486930d661934333800723b221dc1cc834b0d7604b431387830c6a1b9400581e50da622a42a28185122e177c25f84df0a7604ac0e0813b0772055c163804503022bf45868aeb15b6277c4b9870d0a8e0cc457a85d902d50606178811d13b10116428885303022dec3428ae912e223440228ad883cb1aec1e3893d0bd21e5c0ad853b199e12fc26f812b0f2207060e085f303ca205c3c986df15ea176c53541e583ca176c46587e715e5079653487f914b507060e089d715c6232c5798aef15ea16cc2a3871c838307940e08b07159a05d453541e594c62b2c0ba8afa8383079417882991096151c51b8a5f158e1fec464412d800e1ba4349864d025a18d4313412d8dd21a4c359864d0cce4764372800b038211e4096815b0b1222a423583c7001205441a841c18dd24764326869306961b9433388770d76166c3c084bf09be070449e81e506ce2bc45328ae715f22c0c2ed87b486cf0d9c2e985d714c10d9e1b3836f15ea2c1c5758acd08ba104c251436795aa298c5658aef12862bea0f2c1e503d622aa0e0c781097e18242cd86e923b21934349834b0dca199c43b86bb0da615140c288cd038217542b286230e1e16dc35189d115a60d9c56a45b78b6e2bfa0e0caf1160a2b9c57c8b03160207042ec87b58a8e0a623c0c6090dd21934333800b23b21a4c1a586b310ee056c2f186d300de121a311cb0d0d462b6a304c6e90c9a199c00591d90d260d2c43b88a91bee457c1dd86071241002e326800a8b371ba43268667078e13dc48f4545876e014a0e3c08f090d04b632386291ab61ba434986b30c9a199c8ec887706961aec23c847d174a2a440ad87910b1222a4214846b078e24f414682e7001202140a586e5025a166c79088010c1215140e387810c46046c1558aca8b373c8c2cd8608879f28fc60387f1079e16c23bec89b145628945148a2d144e13442e9836e8e2b265c08d8bd88c471e0438a88c915d62b9c5748ae30b66188a38ac7b50e2a133c387811d0306214c5bd877d1602174c57947b5919e232c48688d48f03275c4ea889313b2276c4ef85d3098607ac14c471595fa2c0c57a8b070b5e188a380c11b12522474496890b0ba6245237dc8a5023624aa375c5b102363042311c5d30e29171e4438875110621fc486888c830b06143c842db85b6171a2b2c62315f22b5453181330ac9188e2db86fb10ba21843c9878105e22c0c56d8a6b08ba2bd4099815e8b6f2c145868af71612278429f870f098a060a2b2caff14c62b2c2a78aee890b262c9a281991d3a3a6c74c86111d2d032e4e0889d019627ba241ce251cca127472f436f8a7e0a621b3c54703050bc62d686de85331c3c2d6829885cb16dc2cc8607090d01be1b68296800f1ba48ec8693069621dc1cc800705d2055c1b6806e85331ed43c986de80df1ba43268bbb05f5001e37491d90d260d2c43b800d00de0ff4311864d0cce001c9a18255033a191c26d84870b6e1bac1dd88a880df0e64326828102ae0dbc369893d2315001e374864d0cce1a4c35983fd0c4621dc8ec834b11ae01bc3238447000e0a5c243800b8c0616dc8af40078dd21a4c326866707fe0fec8ec834b10ee1acc46b862300de191c22389190016001c1cc83df05321214059833500da10a438086d306ce1592037c8770dd2193433386930d660ffc00583fb000e47641a5864105ca4944242848301660cd448c806f08520bc42b24943826605d246bc64d0cce188c4a1864702ba0b94928824f066a235c38086d292870fec93f493f865e081c1d48318927b0f140294921852e121a2e3c32f040e171a48fc64d0dd21b4c45485b70bca06242cc49198aae245c3cb88a8922f16dc2ef815a90ef496432686e90cd2137434988770d66457c2db815a90ef193437486690d2647641a586890852178c369836d120510a64548df70e02) (ReplayFast.packedGroup 6 0x2edc25543478a362a2219cc56923e50cc600f8116836306c42dd9328865f00c44444319876e0f42180c34902d90bc604080f485d70174271811485cb0d041a382f6840f0f7c103411787fa4cfa05fc2a30ed502f605e80bf04ea045a068d19d0e5e1f2c20e80d115850b6e24e829e85b30dc417b82cb863e055a163c2fb0db20be41ce833f02ad0a6628d898684cb12745ef424d895e056a117c24d02ad08b6397882c84330d744794135837605545ba875d0269081e1758ba883d70d346d941e980321c9a0f3c2b302ad07965ba875925c502c632b8757107623dc05841df8af6056a0d0c5b51ae606820ecc02f0d8d071e99180068237046c17b40e58b2603920e0c3410f9d03fe30380fe835304ac98d41a58c9a4a120d0c03909e1062e1b592fc830b0edc12a418387fa23a20c0c4db04c905ee014886482eb00c4398416f80422dca0b5c3ad0bb9057e01888ec82770084998413786be4be2098c5b90de104b63158b7c823700a401784f71afe211208cc0350652053a088c01d1705041601680210279040e29a838080934564024841a8203155c0ad4049a28a1d6c09b8049041903c60db82e10f6e0b0a067c3c3077a0522066c4e51009032e343815a81771acc2b340b3893a01be24b8f42808f140c225404587ce0af201ec5d30079010e00e8f9c807b150420984c30a461eca005c3c5076e1b4a003c00b0dd21a4c003864d0c5d002e8ec86e90c9a1b9417d86e923b21934349834b000e189c31586e50c6a1e0c33386b3001604b443b816b008a0e6435d85450166032c05d803d00860f1c1dd86cd0e12055c2e482c702f60d4403a806f019a20040678b7b008e1ec444540cf90a61fdc0c089ab034a253c4b189a90b4613a40b98578808f1cdc5bd81030f62011c4ca40cd80de03c40f480cf020a0334080818110a62dec3d883cf17e1033624180cd0f6204441038118819b207c40b82190f26040c4698181019a29fa082c6fb0f62205c3c9818103820402037c5ff0bfa17ec03785c70e02033c082889e80df133c26884c717a1010e01e91d90dd21a4c1a58877019601bc326866707321acc003800b025a151405986270dca18d40b58045115204c402184bf0276056a082c5ff02361df426684c3079d033e463804902361df2021c0bb0696151435d810505b21ec40678821102e03245c78793023a200419c822f118e012402182f1122504ee2c48486820b041416b82cb0df621e2098c35110aa00a4038800501de05ec08ec5e5077206240ef41058222041408cc15f13e904161978207020a292451f8a55129a19dc0984105820a21443a5822d118e046c4d389ad1342174c08c4111930a2e4408d8a0a807b47643748693069621dc065806f0c9a199c05d83990d66001c005812d0a8a02cc1a986270c561b9431a878302d6011435d8161115215a448b85df097e11e4299853b199e04ac1b68157058e0a0401e813b03b603240678111020a212c42d815f023a261408d8b90823b0cbc08e82070631057e5ad811b12f904761d483ad16e1044651f8a5314aa28ac4528a4513ea25342d685d90a8e07ac023865f11a50416375811d1359033e38981750f62079c40f88170f26047408081a50e2a06a408d85af0cba26c201ec0f10222079c067811b0b5e05bc080848503062004389817110aa205440f8821007a216c10c818502be0cbc0f38319040e1c8c47781a1020906165c08ba70a8e19720b7c1e70e1e0e3c2d8884b10a6215c42c8b7b0f6205bc391832f17462e2459685d923761bf20b7c15f17460ecc546415f87520eac1d68a80819f06942d8884b10a628dc5bd87b1019d0446088815f145a229c52989f705b628320b0c5e922a1032e32680cb02c222a42f4915e82c3032c374869323b20d2c43b83990c9a199c3598007001604b42a280b30c4e1b9431a878302d6011435d89170bbe1b340c284bf0a6614ec2738ccf025605840b78101034a16bc0c5813b035214143f987ef241a2dec3d8893516de234c4d641a98a96151c4cb418b81e2062a0d2cbd918222e4c49682db16b9062e0f385af03060b640b8881f085614142a38b43038e244a0c1cabf17b624d45b78c2b075e03342a3870d0bf105be09585b30b62212c4288853146e216c3f68b7b02de1ec406785050bea151c4888b410ff62a8a067cbf1156a2e44067892a82df04ac09d83b902ae0b1c342816f16b624fc5c8416f8a0a152c2a3899482c304ac0b7813b0772076c0ab80c9058e05d451f8a5314aa28ac4528a45129a17642a380470b5a05820bac685102a207c40b885904321e4c0c182f102ea04020c1c89f118e040a0baca59141a0eb42ec86710df905be078811102be04044538a53038e27da0afc6df05e217cc5228a3913e205d44e141119096214c51b8b7b0f6228fc50589c9114a033e066815e81971ba434991d9069621dc1cc864d0cce1acc003800b025a151405986e50d76033c08884bf0c0e11e48af86cd030a032c0b788dd05e2214c5bd927703160b1c3428a5514161a8c524416f8dd2193433386930d66002c09691d9069621dc1cc85450166044423c860722be05bc06740cb8dd2193433386930d66001c005812d23b20d2c43b83990166166c8af86270c561b943c1816b008a11b47d680cb02df06940b784f70b31032e07880cb1ece443c88c82ab0936)))) (q (q (ReplayFast.packedGroup 6 0x157a1a5c4730abd08ee35c8bb506960bda0f8c65100620ad40418787173a218c0f8420980620ac411d406980d210cc039902b04120d9c81642098a36148c27687e122b2450c813406988664084815806900e640a41fd91c3205a00e43c1842304123f648138313240117765f185db970a1e3a2ecc4970baf450c2eacb8508a916be03e801f001d1106086844088674094231902900e640b4812806908664084815902d07fe03848139307203e22d47ec852116ca16bc71f8f8508124c7a2e8c7d908a910ce034807320560ffc81380e1203e018c01c81a11146144c295831322aa20ac41281b5084e3cc421985692652172e0ad843f059910ce8b984550912168421945c9970a203a2e3d29d251116d61a98c008abf1cbc5e0452389fa001c81444cf8d02190a15fc9f922d909ee24b82be837f13e427b85690a2645ba0b7c6f50a4501a6815816f037e139c13d8073203a40b492f806920420d9e15f8497204d01a61fd86270ca240a480f902d204e4c1c15284a500d23cc41a9803305f60be47c28367067e0c242818b6b07de303c471868f0c8906fe81584cf037d14d603e87fe899f40941ff80e0837f01cc0b781bf203a4094189902d203e14d48109027054a133a29ac3130b663f648139307054a12fc10785130f1a1f24219cf8511c238fa0dfd01d00e64094816901f204e4c1c15281bf08663f642d99021099f083c24b8b870f1110ce1528ab30f120bec8ab835304b906fe15283171fb20bec2d98353204201a45c281be87630bf445e400da38600341d842cd80660b34219416fa05605bc26790212052146c00384fd23f63e12267c463204905be1fd91c2814f052464e814e80e7415482b9023099e412c05380730b3e05bc72244cf899e408a288c51f0759133e05382370072351c60f83bd08c31ee40a34449a3361f1a1d6c53522a90ea692b83a8851712244f342738a36271a119c2b704e5070e14583690759035e010824b0b4211842e8845901ae0bba053d055014e408c0c2c021007d029e7229033014e415a0b7c51b0876261c2818f88814f41548118073182a0c4c7c48503014e0c847ed851f099e4cb2053c03f1f12008c761830b05f230541da8313014e051e12a9312814f089c0a34073a04641440538021007e171c27b84fb0b6a05bc825859f049640cc0c28fdb0abe415c18b85211f12144400e844900e506161258021007e13ec2e985ca814f408c0539055023708dc3dc830b084a4c4c17c8185183d029e82b903320aa046c722816f20963e2421d9053014e3f6c068c521038624e48e340a7a046414460a830b05f20ed421285c709f613dc19080a7073e33f4622880702ae4104122823304ea4c4a039c07301a217222e9c1511295172e01483ff00e634044a5411b8b8e414418983171fb6046c27b82f71c5a053a2e3d0230b8e167c811816f2096415c2e585c70a2639144e387c710521aa435684e18c5608dc32284e114e1172e18985c705ee0bec81187b90b95151611a802b00aa151410e45cb843e151462045c7a066171c82a45c9804e3cda2e3d02320a6144c0b7904b084a0c2c01f8c15254e00140118313028a391419e843b1e6e061c44a822705364c4c07580f509b2381a2dbd2710d510b3616684308b6714bc01b876508bd05be82884771fb618a42d99033034200e428988a30626408c0b785b71c8916ce811905108ee3f6c82b83170b6517164d78cfc8b671e0c9728e4508ee3f6c31490550b66144c2dbc9551f1116ce27b84fb084a1d3a2d8c2f7042a0be20dfd143092e06fa2d7c49716ca450c23987c51d7a06d46e6867f054e3cc22d6c57d2651168e0018011118108e693481568217042c015823900d9166e21d8e568203177c08041698c2a05a22cccda303290b3629282cc8b1b0a1c9514589a4664a222bcc3b7057915968f08a3c8abb12243ca4557a692059a022c3b7008a0dea1fac07f07e9153e1dd8706849b129c126454b8a960aac15390ac8a973d4c1528f5e8a9314b401781d7014d05462ad855509ed02e605c815087a70f4c22f44f5839213d22a1c02f0a85077697d81dc8a8f0c4c4c945418d821884275435f8b8a26e208bc023022d07de0d982e506be0da40fb81fa8a7f404c74181551f9114d6415875f238d148e15284be82730c5c09c45058c9e0224167846689e30d7430d923f121d13a6314846289cb021443e44e3853604b226dc1cd010212dc0c682f30736367a0d0c62d09ee068427d44438c5237fc221843288eb478423a44d1811216441e444cfa396471a266c35300d1131e00d80171c15131600d801d1d55077e2c181de898711f423c815a897f0c5c5598c3d0d55128e00b8e5289431fac0ab44858d7a4a3429886308887110c0ad4233854a45248d44231846208cc0ab4483861e055a22ec0f90b9510ae2a483450ac210ca214c30b26b2305417c86b52665104e1cb8698827306ec1518138856f0abc15b80530c324a8a1f0c39f180908be172822e87a30ab41e7c35f02ad0f2e2ae84f68773179c07641a1807206821d9c2f905f6487c19f83db06210ebe2898388875b0d7c041871b02ad0eae04583e88753240c16c438f85f6359c36b436387b60d8c3cd86d6870300141bb88411aa6165445b819286e3144c480436f847205d21b3c88f10e24a021a8c4f905f24cac0c9434d893a) (ReplayFast.packedGroup 6 0xffc0709062869f113423b862907fe00e40d088a30a260c4c2188069069e038479f434fa33e0d3a218c0390c52228c0d0852b00c611dc218837d20f609a6134868f0b0910c6314803911460c940d0852b00c611dc04386a503c21614134434f81c23f8a134c9490972135c35e834e80a7014c22684771e7a41c47f0826900d210c427d841f0ad21692218d0711e7a144c837906b085b126c3688a7b11e5107e31484f709f610b42ad85870afe16120f0c57f03c213e2029c5c100a6068420f862d0072228c192831f0a5622d4226868a80a718b401c88a3064a0c7c0d0852b0a4a10c421f815b0f4e0fcc2958525087e056c01c862d04a216e45da863b0c82142402986988b7316e431f8689128116e6337864511b20a5c99b43f38b720fcc27c468b897235ac5e684d71ade13e43668c210c8e1a2c11c88d90cdd1b3631680390342149436640538442014c33746d1a2aa2d9c21346bd864a0c7c35e46cd84763082363cfef1cb225547ce45c18c5a00e44518325063e0684595852b0a4a22d43638431087e056c2bf868f09f208ec2e0819106c208e411083ef0c891b1e316803911460c9418f81a10a56149445a844d083e12e426b8c21176a1af66ad82390d770c2489c423f8d722ed411f83f08d4715a43c741e18b820782347c57f265109a61ae82688c73001c84f45d785360532025c1550095050e13a83530285172e24b91d28b7b18a46cd457d8c5214ac2e543958c7217041ca41ed8b4211140f6452387f645c2285c5bd0a1512a62918ca4859b125c2fe91f922e6175a0f6c4a90c520b340f6857d0b7e19340b0c6d102c21b621e2c26322490f060418906874b104424e81b70426219a1bcc1b9257103961bc808707fe164c0728c80828737dc5cc925881cb0e940728143001d0e3e6408593078221049528377071e0cfc1e2467d8d1e001a32ec4972499184e24d84508bdf125c2ee4595a2e62da225ac49b0969116624b84590bf9148e8b985fc88e345e43174459a2e649321e2c6ed0621043600f85a10f9211642f3810d09710e061fd801f034d0b562818fc880ef00747c9400b80161ce4005888500ed05ae04483c525a101de5bf807708e218d403bc00b02d601dc35f8f3f0016163c27d85130d7e2ddc83c81a9893a2f8a03bc72120e5002e00580770352039c812400b80ee002c0a0902482d718a48e4407780ee36ac0b540b7906a02dc31c416b8d463e1435182d5204201dc1fe816b1b9a38fc21d8503053240aa16ac65d02d71a8c0b590211e620b547ec90270dfe40aa16ac6a302d6408403b85e91c7e10ec00b8f3117be209c24e819482d71a8c79880770be638fc00b87210c6a407a03bcb7f0c2601dc1c085231aa6165454886bb09122f7c397871f0e5a2f8c40991450f3e147424483fd08fa05ac1ca8fea82d70a948d4867f0cfa083c0b5885f05a90e06351838100ed0f1600c8f8480ef2dfc03b41958a36428203bc6130a460f146a98a9109a612242ca8411097617bc044819500ee0d4c7678f46878b2a4424483c516ee49d45f145238d463af400d86130e5e1fa429188392055184e35e80e70c251af60a0861280ef022415187a1257601da309c6a30ca60ff436a90208703039c390901e81cf1654548808507fa0e041bb80e7251517b624e86f70c5d14566ab87c0828302242ca8a910ca605021e2c5951aa60de428a84c90cca184c1e286d6828305042f646a9862e47d22f6c3770d5217b436d46a9a54a0ddc475819480ef0a8c03b41418b2a0ff41c092a506ee003c0a081948d47139c0d4465d8ca64b3a321c01b1d2518de00d8ed48adb46dc8fc851b0e2d0d1e27e80070ad906a61fe800b068e18dc3908dcd20ee128c0d44637868e1c8431b43478c86002c04283fd0cba37345ea86530e5e1f2c1a3887b1cb11976390864300160214329865d0cce1cbc39683470bfa4282333c01119f2173232ec6531d9647fc32e46438c86002a32fc01304c5190e32f865307fa4b3c6e687211c9e41cc00b872d0f1a190c15285b58b6a1e8232fc6530c86194c967872120e617fe766801b04c5002e00587211e7e3d1c17ac5fd0e5a04e600e8f1480170bd400581390bfe00747cb45ff8e4241dc0d4c263212d04e62ff8635002e197c09c85e91ca904e632f84111fd642840d481388cbf18d400b849d0c4617f48fc8a0f1fde17a472c45ff8ca61c8403f83fd0cbe004400b8e4d00ce3f8c0dd85ff20f9197e03f86530e5e19761a3907c85eb194c17a87831e810bd617a8635003a194c3c18f928c871e0c84242f58ca61c843c190728017081400582f50c6f3b4483b85010bfa425a17ac2f51e7e11c674985010bfa3d1a17acb7f0e5a1c9c3c6879f0eb20bd4238907885eb1e7c3c68b7f0bfa3b2c7c8850305e918d6396862e85eb11c483c8f9123ea0bd48d146319d9a00647c9462f8f1a1e7c2384623854617f424e82a904c1182615285f48bff0d1c3b08c2487eb454c24083f48bfb1e7c3c682a50b6a44fa2fdc29b01dd02660a9809901ee01d217ac2fd17ed002e045865306ea293490b82dd05860f6c1ee8d0900160bd42fcc6e9062117d64fc8ab28be700b419845e980520cc22f2c32105ed157e15584a4886701f4988433d8a360cf21b3c2ab0f2908ce04181c304660be2034c0690c5240840399027092e3e1400e8bdf0802)) (q (ReplayFast.packedGroup 6 0x191415c8157060e4b9a23bc3fb08621bec23b84cf17aa1bb437e82631fd51bf601680330c521e1428986f08df713a43148477099e00b401987850a2641fc7c88e4d1fc641e437bc31707591bc618b826316151bb61318e5488ef1bb426784e90de2300c31486f708ee41b237bc4e100d2419c835860d20e11bc683186ed899e00b401986290f0a10fc30783d10a26228c18983250dd61bb43788fed12aa3e6a378c02d006618a43c2843f0c1e0f443768e56835b02042bf8361035a064a376c50906121a62375c6290066228c18f823902ae0ac446f436386c60eca103c0330562081c46f44cf805a23e426784e10f92168428981ed09121bac3768fe71d6a3fc47f584730dea0a9459084508ddb1bb400d8263115e423a376ced702de3b4a375cecb20ea3f8c83c907f08e60c5c2288bff22a9133e01688f909c21f242d084450a2607b424480df1d92419c314847308a21f4c404882320e241ac02b86f50d5a133c33c40df888a16843e48629005a00cc451806b848204b403580de8c03180407541718e4620840b846df891210dc5fd460d86ba1cbc42484b88b6709d499c44b98dea2af2121c243267111de016803309710b4e327873c84a32ab40d0d1ff0fb5037e06f8074805b13840164167861622f2031c03905a500b61fd8431005a059c0d084e901ae018c23b8e291e4e3c6c0aa85571eda3dbc7b4837d036e1bd42a5897e82cf18a41fd80e102ce0684314802d04a216cc80184170616404a128c1a100c606dc01684e902ce035c1be88030c6a04ac87b90f11cde43d47d982ab062e1bd40aa8b31175625fa0b3c1a100c618a401681670b663fd20b3c02d0342018c0b382510c19059e0d080d700c600b47308fa502aa13a4314812b002e1cbc409802d219643340db90c706fa152c37a879512fe12243d281668c1b49bc3c1455d803a006c754452b8c5216ca0d0c4e10341149600d8ed689c3193c3c1441f86ba46421bed22f26aa1c0a134c59101120fa20d0c477005a13848478f431fce0684833909305560e3c20f9094834300b431680390342228c292852b06fa09a4848441f862e1bd410784bf0f12144c0da855d083d13860168069211e3d0c8498fe709c2419c18b83d323e9138631683d309c1171615188a08ac32ee400b807b0702394225ac64f0c4d11062b0864487a700747ca405380a60bea016c3d30059014e5958190805b00b45bf805286c704740f7c3b5065a0f941bd411d85ee363c18883dd06f5042e0dd85770e8d00b608e8053002200b463e844d03de183406b810a85b313ec2e284f68217014c008802d18fa113403486d702162a541b18138821700b431681a1114614944b0810b005a18b4451832507f616bc160812c83df014c008802d18fa0b6406b8053089a01a454a813906c607bc36b4363808612d436a42d9805a18b40d088a3116a495c292831f12c2042c16c8157073a0d8c22081c88db3005c72a46d7803a3dea36ac01d1f31199600e8f908c7f007400d8e8e88bf48a470f80191c710f4e06b811d9006014e274863f089a014c1e9803f0616008408e82f880a7117c029863f0daa3ca47968f2f0dea08147958c150616483c17c8e91076a11cc382832d07da0b9496d82c326260a1c33288bb16951b5622f80530c7e081409586d7182a0c2c17c83b50da91b5e1fd84311ee6098c7b046d38f1a1e7c8ca445f89d218fc02986d3007e0c2c01082f90dae047622f811d11011b5e60a830b05f20ed410286d5865a0b9496d93130cb61e0a369c053089a0f4c36a455b8ca20d3a297c29b044e10be32886d287a714bc01b84f71296267c2ad83d3085d1b5636a901907f6405c80d823f0c52038480446d587f61b5489982630c52038488246d5862e0fec39691f50c5e10c488046d3850e34ba368ca8f13d202fa366d227234d18fe274863e8d7b0d4c364463f8c7e014c1fd86291e8e03841318f3e8c7f014c1fd86290c7e0384352d0a10d17098c83e463f889a11dc31483fb01c218fc3548ff1047e3f8a31fc63520f11836297803708be13dc21a8cfc888718343028525088518ee18f832505b2055c301c39d0dc9170674489551f9d16e61b98087097a04dc6d144399ace1b6a216c4fd0871014e02980630b7108fe21682a70a261f3425240638c520fec11b806300720a74110811b0f72189c11f864525ce0c1c1f745b989d2170431485b30e5e204c7fc8f231ffe3ff421385b88b83014c06b85b9025618a42e08e251e2e3d6421284290c761e122e0c33b24421cbc40987db0b82180c079920f00460a5418390d7054e126c6f9861301a615a423680f709f249ec97780c68b831cbc3ed812b0de62ab42e08e651f5215a421484fb0c7713f4289931e8c073b9477084271dcd170639787db0de6435a2dcc0530c520fec39787db01c23d3c85886f31db2483c85945a588e6460a06bc3fb005a008406b800e8b1b065c09244e18072068445185130626467a029c4e900a50fce2cf84e083c3180c0f04239868208e2163c53d058d081e16f820687a3180c1f942338ca208ca159c2b307a10b6692b82d8886b177c21a44f38ca216321d5c59109f5042e00f810a8283195c1d5410389e6040a073c0e7028116162dd8b3e8afb005c47344b98d1e1e1421fc5250af910c631480e0869f4abc35283bd0be1014e029834f0c52) (q (ReplayFast.packedGroup 6 0xd26044802907aa17a420884db069212241898c0886b3125c7cb801d02310d1e1ac853306b2113402883b9068e1164034434780a20d641dc875f092e1d3c3ea84550ae2199c95283470626010c83791f51e951d7e24b81d50e9f1f1411191430a36010a398c819237114ce7c8850320fa146c29946679f3e007411145798a3609ec7cf8f4d003a362a1a3c51b068e14ce2768b5f0fc10d66028835920ea3e541dc801d0a650d662bc835900a116161dc80508af301442f483fd077215e4008801b0cce18dc06f80671d26146c2c2457980a20ee4299c1950ed510f648182f6869307341a443b98652264a1acd07d0bd22ddc0ca4349805210f46c3816300b20ee429941958e5e1f2c28d8c23080a2cba02fc05f0879014602886d91caa425c21d8195104d014602890771c9a10ec00b9275104d01460288bd50447125c08c41d5a2ae1f5422a8569096e0d4c1bb825d054a41a42b8907082332f7c200893680a3014408c8e5309463fa421d88270a42426a0bac43b1c45046640187310ebd0146111876100a215e408c87770e9d046621d801717be209c24e851b1e9501461ac8e53204a10ec1fe8085005e003c008871f0676209c3a091570a260144834800b11f64272028c3290fca04640ea815300a2089c48281750692363c0ab435987fa0214017800f00220d6471f87771c961cb400582a50f3e186c72d47778846395a1acc3fd010a00bc007801108760d64413851b0ed7098c837435986b2146c21190a48447088c3b0d08d0e12394421d841b0f8e46cc27685031f291c2628d90928447088c3b087090af3394c7a284a30af11c264018709118a1daa384c7770e12388a3b5ce3b0af23c823b0c0e70ec23fa484e91650dfa41a23b0c0e70ec21dac28e877d1cb6392c0b78e588efb1dac00b87778876293a3b5c8c51c761cc621d87308ec34a4c3b080248ecb0c4c1eb47619a22454c244856912be474c7f7475fa4c238ea398ca4f250e209a218c51b0d6d088e218873104461ddc39b874f9c961cf65ea82628e6f005c2d547318b9a1cdc3a7849d17be2f8c39e843b0e611d3e7118f3d0cbe3a4a218c4110e0610c40848489095e1d2c189874f1ca628d4834474f8e9e107453387308e9f1f1c3e591b323c244f43a3474b805e073461a89008e8f3e3c83785031071136e01781cd269e150c17082bd06d60ef426d473d9ca63b447a2873b887603e424e82a71a6d1cde01a802507a915e621d826486e30c4c1b84109805e0ff441a81cd01124d3c2a180a9021215e40c647318a363962218c3fd086107760028003115a077407a45b58e3e45142da4723a63e3e6238ec03118e51bde29086f68c230d4c1a645eb892e11543e991450c2229ec89e4103820614ec2f5818e8e370c4c38bc62b1145116624b872908b241ba38ac27b1e991746034909d24be1bd41ae85d08e2718ac45a40d580f60352387d22b01a50cbe315832e8a9b0054131401380261532386ce5b002a3e7a384c49d0f390f5e28d9154844718ac1d380350652108c381822504460f5c160831106d60bca381c031074e0ca40e68c9912011bf684d86fb8a4205ba363c02f039a0bdc4808149060a325235bc49d05561a8210cc49d04310d9e24e836688ef40747c284771d791a968378f9d20fa3b5423b90a08d473e7c81691f31dad1a5e7ce902b23e63b5208ec11d05f517ee1b987aa8b83141c18286b70d2d16ce3d5848122a60a24098866c8b0b01fc00592d11dae468494b808c8a5742a41ae902a89d315d44af44a5996a150a23bca790bf90e6e54d91891e7d053e24480f70bf503763278085049a130c23340c7810a193c1f4857b1a221204126852726921dec0a7814b0642037414b80c724f216141cd82f888bf127455b44438ae2230221fc31323990a2e2b886f507d60a2c2e84431804a20d206acb6909360a9c06a84aa83b307340ec43c58ae22ab21d9c5031f390d8e24d8b4e847715c4252422f810200b42a1928101da074c98041ed817e2a3c11385b282bf140c3b1406b8f9211142d0806b1325043601687c9088a16849548993048204b409f810d1a3d00b6295802c81bf006c764402d87f618a407081ed005a00cc21886290f0a037c1fd8c0b087e110c3c1815f0e06437422f910504c644ca0f6c43100861a94218906f005a00cc21886290f0a144c06f88a306261b1a06fc02d006618a43c2843f09c2110c21880d7088a037c0f6804320de08bc23b83c521e908be11d8363076606b41b5822f0c9111de01680330c521e1421880d7008610fc2d084890d464ca2218c3fb08621c24102802d00660fec23b8c0b0e1a18a43c28513087e1c0c27480810afe06b427c8cad031e06e440185c12012098c80b45c190061bf2274c205005a00cc3148785087e1c0c1fd851309c2302c27485c12026200c18b853f127517062e0901b1fbe40247c086fb1d75170640183170b8225543978e491c3a3a343ed85a48b833ee413185c08e1b035c23b4709805a00cc1fd84770c52110c06b87850c4e144c21f815f0e061c242bf84f909fa3fec7d5931f1ccd1c26016803307f6302c27080d70c521e142218627087e057c38190c909d23b8c2398e6717de40e43ea918321bd1c1e0cc80a48e07142421447018d0219ea37ec31723391bee2bb84cf86ba47ca0afc7b9046e307c0af811b0d72) (ReplayFast.packedGroup 6 0x37483581510a0e4d2435985670a26149c3788fea809b014406a804d016e3cfc02b90750cca17ba02bc73900ae2e9205bc88520ea0ffc2be8e4d1b9a2ddc2f7405796ee02da026c0d520fe01347f181531e7e41f424e86ff05b6148437a831120c61f043e287c705361cfc0da88290cf2015c315812d0d021ab472686450876089c5de8f9082a7035483f804d1fc6054c83a907d17f2148437a87c710521aac189831705ee0bec197906282a7014406a804d20fe41f40428fe30a421bd405d9063097e0c5c14d9155105647e4327829f138e09a41f484891c9a077467c40bb87fe4582026c0d520fe0144208907d06fa1bd40268f3f093a1c4c83181b705560d9c35b8b591022144c8fc84fb083210045a584570425013606a907f00a241f41ff80bb009a37347658b770695013624b844d005e035402883ff082205d4726843b14ce1f043e2873f0faa06d45e5879500d20a6c0e68081084203ac07b84d9009a12cc0a9852d096102ee1ff9075010a0934050817b112e41ec32783e90af603740a8850702c6149c05d417b805e031c012411da31a1bca050c3ff049a028422c40e38a0e20da06ac05108220474226849702f6084c18e80d5071e01a46bf82cd069a0a9c1ac81b701c63f821acc051035603521a6c1390bdd0bd68ed840306e103560bd831d023a014406a82f5069a2a54111434d8bd62e142f642f585ea3cf206ac34d054e125c22680d5047e123403485ef0022200c31b802b18f903561538497089a3fc485482db0a421f144db922122ae1f5423982611dae0354034434d9e42125c1d28f4a863b047402882cd0e262a542f7417b823a01440bd83ff1b9a125c5bf811882f72f540bd857d04c6392a0bdc03107fe088c0bac01122ba17320b5c64d09f605ec27c411d80a204740b58fe707a605d47a1849d054e37f4034838f212a424c188c5210d4105d60ba826320ce06ae315846282eb42540ba872d04c620ac83390930a420d620bad0951ca205d483386fb212505d601890930a42271c3e38829035505ae08e805102ea006c188831d0e722e94162816b0c863ad428981bb093a0a9c916841c863b0c44401801d07fe04e4153831d0dae0e6c1a6851309f615a42788f84869b0d341ae843887370044292902d00fe188c1f19070863b00441ff80890b220f8c27d85130bda2a52188c01119f22f520bac05107fe0c440ba800b0ca6163c5d2851307921be479e41758622014408e817509520c741cd849d077237f421c8521205510e6153849d0d4240aa1dcc31d083e3f621cdcf211e620e6c45084e31e7905d608e831100a211dc1dc86530b1e2e94289817507930d341a9843905f50ee6254831d077214cc28984fb0ad20f2424e82a71bfa38fc00992d08a6705d424e82a7069a1a84295447789520b1418e88910ad20ee41e4849d1bfa16ac71f43c99c463cc421d8b4d06ba22845ef88470fe90ee671d8fd91e4212748cb8bb114cd0c768168f4d0f7a3fc20bac175104d0c4608e8051010a12a4188889707fe3734013888508220c741d5856907720d743978baf0d2d0ee68b08476875713e463584fa863b02147f8902d1dae3e7c8548199105e0cec2448745063a03dc04d846d1a090c46028811d09522214188808507560ee42b483c90d1640ac72c906f114210ec9498bdf053612240ee43c987fe1bd437d834922c240721a4c35d06910ee6042889087573f647f788910ad2122c8b28fe0872b11b4244846486930e1c36443119fe2396c21d88270a4242a2182c59109f213ec2a9853b0bce21b208ec11d003a3e545ea85e916fd09360429162823b04741dc421987fe0e5208ec051023a12a46bf8305049a1c4c1318218860b194c2c786b1174a14cc0b08329120a4c3c3488d8f062109366bf8f4d08360ca43f282fb0a2618420bdc1610b7e1ba44e9411d875617a402880c9010a221422c837d023a1a9420d86f502f60d4c39788490d9206c62b4889082f70ffc1318349203a3e3c836819906ba06c4510411d8bd2021422c8885005222d4194890507920bec0bd836f023a0c14481857b049a186497d934e88b30ffc2c88395872a13e21d5c3ab07731c4c1319066875701441dc84590a660eaa10cd01d1e7a086483745338016194c2c78ba50a7a3cf4289879b17160d321d5c0510772116425483ab083512a6327826888b322d401a832909a235fc3f2930f0292149c0b643b987fe0214017916307720284063441b84c641c21dcc3ff010a00948b143ab84c61cbc725901d20de1f2c424843b06ba1bd420d8b850d9102861ff8591014237ba1acc54722a906ae38d9154816f144c0d440a1816e06ac1d580a10a4e0932028c051068f1b5484b81952141075627e863880a301440ea834706b241da1d2c52116ca102c417435986b23fa484683a520d2002c37e909c874b0ff4015833121361484750872f105a264c315831322aa470c84e434783aa498436b834686e31f4c65243499e7a37347644347832a0b269308fee83ab01441a3907703aa161483482c9211a125c2fe84a923f210642018262859341a415290250bd2002c75088a1213907561a3907700a20d2422683b920d20a940ea8f45074a0b2476884950de5075624b81d50f8a1e248a1837122790d261a3907700a24234073909d077241a4152909b06923d141b384751025))))) (q (q (q (ReplayFast.packedGroup 6 0x15a40d98353026605740d481b5038605ea0aec15d205904ce028804d009206a40ba813300cb05042b481b306a601947a490a502fe41b2032c14103660da42c1865700ca055c14086890cd6038c261417f901a0d9a099c1a90092014402681b306a605042b485910af6030c35140498352012484a81331fce419c84986f50a420c5c11686aa82670134848823301bb0f74032404983520122064c08d018f05042c1857b01ba1704119404980a201340d98353028215a42c883ff018e06d40248fef0e5e1c7c39387cb0e821dbc0bf817d037a35846b280c91f3a1a5c8f9819b1b9a396421d89c714ce04445de8517091e0b5c9694049828215a40d9835311ee070c7f890710a420c5c5f1871f091245140248ab31cb60a6c09941b59fb240ac80e902d0a420c5c399934d22a9031e028804d03660d4c0a085690b2206d401780c70d2d06d6028804d03660d4c0a08569036a070e1c38732836b013402881b306a605042b48591005e031c35141a980a201341ff899882f73d2c3a18fee82bb3d343a18ff082a74bd498782b281670f0439080b306ea21ac849882f1fcd052e98e8c2c827b0aac22f82f504c104ae2008ca4821f0044401802b0b5e03f609e8bb880af195c02b40f1887603b62398d2a81ab18ac0f840b188f61392056c0fd17a902ae91d8e50814701f45dc406f892e11342ed806e811b19442d940578b22173c6fd8933097501461a38051009a015c0468fe92136423429080a3213a185c076806906264aba051d08d092e0a7c3e3875d0782048430e8f4506262a5c034408d809a014402b808d2136427484684970ab601a45e587d30fb620243ca829b01463a84397408d8782241c090837510d63d1403e831320d23a848fa405780a2015c7f4804d0e42427404583fd0822426c29c8521011a06d45f1814b20d1023602680510e42427414485210dea122424e8bcf0eae3d1497f80ab0bc641a425f829b0cea4c5c3318c1c80af0144026909b00ae1c8484e808b07fa02347a280ad20d2052c1948423132603c2056c367102247e439684070831023684c81b306d2070c032c3ed064210f202bc489093a02b47a240518162013402b83c1120e18740a980b300fa01a428e879d00a22ee202bc0570162013406a851d24ca156c0d44057816201340958153011a015c059810f00ca075c2fd8068811b04ac0a9808d02ba01a492f817b03af47f4398909282bb020c095815306e6073425b818d0b76165c2f0815d2122429413d90a6811b04ac0a98489092e4254849851b21220574034925f011a0fac3f0835310461d9417d415da55e1ea42a18421064e0b8448140b181620574164849d0a361c2c206819482bb1274026872101160ff414481d702ba004400e801700ce3e7460184311cb5075e24e803503ae04f2058c0b1009a3d2c3908f4d0cae06cc1a783531e6215d493140b1809a02ac0588489047a12243908289056a42a47f784e920550ad639086570116146c385841d0a061f1c8d98f7b0e8e0b6c7cf42898cae0d3a11ec04d016a0ff404591630e42075e008815d832a1cbc5ef840521521dd481540b1809a1d5c2b480ad0e42195c1fe81b3069e0d4c05891cf087605746e6869716461a8a0aece5b24c63962058cff124c63fba056c7570e4202d405681d725fd02ae32b808b263205740189293056a02c498b85f1173a2ea425382e70156045411e8156829700441f184a280cb02cc032806f0a36424c08e8ed480cb101c205840d00ca1c24385410fa12a15e485440c38cae030a078c59b17bd030e8a982890902028c07880c281db11248a140ad87fa0934017865701062f3c4f180ed09be052c0568059021d0b6e18b82cd8ada20ac1eb40b587fa022c8b1865706e637ac0e6818d06ca02d46d3415da6320ad4194931725ea057417b41538e421874034812106260f040a980b3059a1ca432e906f0d9a3d2a166cf4320ce0cf484941538e421874034837510d6054a0dac521062e112414f41a9a4be4a7a0bdd0a90b9642520bac65701160f6c1f382c31739054e7f791851fcd01be0d4806f17c5015e02b8f4a81ab3fa47f78ff104f63f9a02bc7151e85014624b88b2809b0144026805702a63d1c06a908f0daa12642ee4153910a423c0a983ff1b9a3b4c00d872f0fb62ab42b4816a82a73954326909f000e141c7cc816b0392248c2b486870fb648f492d40d5801606ac835409f88ea11c43e585c880af0134028907900ae3d1c06a908f02a641ac24a8475013e1f2c200924482a7013402b8f4700a241e40a980d5211e126485084110e2618ac4c9812d04824c3418983bd05820b8c5f540d58daa03520b1c7cb14cd054e028804d20f2015c7a38e5508761b6420880d5211e491403287cb081211d483587131fd64c3439140d587fe193c313862b0c6a41aa02bc04d00a20ffc02b8dcd1da641e406a908f0036009c208815320d61cbc2da81190fb60a6c2448aad0ad24c7421082f1073e0eaa0a9c01b21421044389862b132609049868313104e1cbc21b882d0b6d035602690a300a20ffc02b8dcd1da641e404288971f320354050902706ba06c48f940d59da6104418283ab204e15a42674057809a395421d86d900a241e420890a1213e015c41380b78a264c3427d84f70a0e152406c8cfc80af0ffc042864f07d2189c2bd85830c56) (ReplayFast.packedGroup 6 0x144c48084b106420184314850e80c3158c030816c81534a2c0088b2e812701dc03580a91f2241fc831907501263f8c83e84ad0a3e0c5c1d692d4815301dc03580a901b204240a680ff2125053628f816e821303fc83340d980d601dc06c909301263fba06cc07701b23f9c07fc62905a5036603b806b0152024c7ca9067054a140c07f80d9212103fe37a803307f60164244867f102246dc41940d99f2a140c36383131132083c06c878d0a2620f2049c4ad012502a601983fb2516004484a9071095a0a940498ff10bea42a2049c10909b501ae03b809300d60534054907f1e7e41f47f1849b0a3e0fda054c0a91e9642a424d83b3169d02a60a6862d0152147c0c091cd062603fc5e341818152147c9488f9e81533c847f882a7047501ae0498077015201ac83f80390c5a41f445183130652473428f8fe280d701dc0c0844d00d2497c01c862d1b361dcc035852b1f3a46f476a818f8b4645f2035c51f103646cc0c78f9f16ea01ac72d418f86ba2c8a0c0c44d00d206047f88fef06ba0a2a0c0c0390c5a22c2054c09300ee00e431683fb251600440c7818100720fec94580110c5a110c01c862d00d602a20c7c05f007218b47f88fef05163fb41a982f911460c2419286ea8303110c85440a98a3e3e7c72d89550626228a02fc03907f64a2c3818329039a017c1f84093815206040498f43212a41d4034925f054e0d749089092830302a403b814d02c63e547f390930a3e1584939416389c201da049c0770c5a024a0a6c62d06521abc07fc5f719c902a603b80a9016a425483a909300d2497c1ae86f508fe2c8c14d86af1fcd02d601c862d258e13ac25680851292228c2aa8329028a14dc10386830bbe060423240a980ba42547ca8039212618b428188a306260ca47f3851f265a33ac8aa405d807202041fd928b0c5a13ac2568949045e228c2aa805d065214dc2c581d301fe02a40c7407780ce420c05a81632102053430e902107823d0424d80772371053603381bd20ca053483941bd80ce058c84080b521063e4c281864d037a40842c0846d210e496c34483a8837b1934952837710820c7c5dd839d0bf1066e055863100560cc20b1c06702c602d60339083211605ec05a819b20423e4c03b9252823f0d7447d879f0ee246dc0be8491023e46220cdc06720ca3e4c0cd855b20e5066e2b882a50a9a393c0cd8f41036b157c844419b9baa1f8c8ab87d504b22ab42298275178a3b3205ac0672106422c7c980b5204215d403b91b0816b02d4033908102f6066c83981a98cae37ac2f882dd0bee0b0a0cdc06702f605fe832814d80ee098a05ac17b00ce4204832908321163e4c28180b5204215d424887e322ae210c47d9073211206cc1a98732816b019c7c990830a0642040bd9065029a195c05a85f11fca175c844414d80ce4204033817b20ca41cc1528f932106140c04283fd2116422437a814d1fca00bc0e6817f00b2122433f8811102646dc8f58dd5258209720bfc08507fa019c0bd906521063e4c2819073054a42240a68fe522c6422c37a802502121224257867f0e961594409417b80ce420c8458f930a064594840857125121f8c3ea8b691e8200c484490870c56108c45188c3087d03f607e849082eb02ac6f9416380163ce4832414b8936382413e87a30d0904f62bb8132827300b43128631023a3b3202bc087005a015a099caad18a646f2087c5752361042e8de92310e6503f63f188430e65039632b92ce816f3f8c912907c8167140c7c740ad8b76165a055cf93002a393a02cc8350842150c1708059019e0af2051cd11004901be252842080cf00a4028804d00ce1c84847890700fa3b4c23983c11e8e1264090880700ca104410980e51afe409c1ba8f99035e47540cc87db142627040bb844e80cf01342ad806700de00a484786d502963d1a037c0290daa3e647a38051009a195c0a081f7036615ec1a7856906a6076c81391f30e863b4c7f581530185019e014805107fe10447cc8067211e05ec98e91d50f961f6c5568ed31b9a39544e380b7213d019e0148051009a195c0a081b3069e15a41a9902723e6032476940658caa180a024c15512760ebc0f24029809a0124014890700fa2dfa014c029089a01bc0248051009a0194033855b00d2028c54a813902161b5a051c4971e9a41c409e8ff080cf0134028804900de00a4032844d07fe043c03380690aee2a5409c855f0085019e008808700ce2f52032c44d07fe019405180ab00d2185c36b8521008502ae00883ff010e02b2051c52508661c32032c44d07fe0ca408782fb255e076c0b18068805301240268029120e1c8405140298092014402680b3005201bc0248043152a04e437f86d680530124008805107fe01340328535005203f2032c04d00a20ffc024810f00de02cc055817500c9043e29285350e1902ce1ff810e815b0f8c5ea406f8092013402883ff002202b2024c051009a0124072872100d201bc2f7872107823d0c059906715363f9a037c051009a01241e0872102420c4c194806f0e3e3d0c8ef906680930124099806f00a1058e3f285130c2d04ce024844d00a204cc0b1817b8ab60132099c4970e5e04ca0b1c06902bb463404b413387fe058c4938e5b08e6373476b40498352012409990951e86419c8498367102647547ca41338092014402681410b22)) (q (ReplayFast.packedGroup 6 0x39547f590a1212e147c09a80b682730c5427f413380ce02d208fd1af09f503a632b85f1097a03a43ab40cf9376033c18082f2821b09d462d41098626328203ac075021903fe4138513174903f624e8a6681b310ec74340d38aee46f2053c225014e07ac0b686050ab21b82064c443214501d601687c90482264c22292a9027e01d46ad85e905dd030e13a8b60817f00a484f40b780523e62028c0510c9a00c431580a30c76228a05ac029210901be259806e816700a485140a9978a114a02fc5690912193c235405181aa014402ec029212d0146028862d006200a483c90a31f320174847857100be01a41ae8d9b0ee646f40c78ed280bf42841fd803100be4a2c7f5801103c5017602e80b480a3014405440ab891203ba054c17b2109028e315820880cb1104323405786de055a024c04916822d14338887280930a6c43986770cea2f72021c30f0d3100a60148043005a3e4c024838f2042015c09086bf100e241c1e083132102019403e8f411afe084c0d78ecd0c62126c0cc91f5138241940dd83291fc9015e0148043005a01241c7902120e6015c83282a5001642040518f411afe06dc109862f092a126c53a82a90e5a034c5b4861302e605dc31880f70ad211b44f78b330c3e4bbc27c40a3808600b4014805720ca41cc39e83ff0145015e02481ab008501260148043005a3e4c84580491e8202a402b9065016640840558577036902ae0168029210202ac0a08ecd0af6030a059c043005a00a40248f4100ae419415580a903524abc84083130936469c18d878d037245cc34f84bc80af02a4021802d005201247a0908b07fe015c8108d7f016642042bb817516d210cc3ed86310e5d02ce016819b036607dc0a0835302a615a43a18fe480af02a4021802d005201247a0908b1f26015c1b98061255e42041098dd9116a0c9424d93571fca1c1484486f50272268c0aa8e4e8153010c016802920e605fc021802d005201247a090732116422411f9081033602a420f9020815300b426888b506090126021802d0052422c7c983ff009202a401385af1d9a18c42ad9021015602b62bb83cc815700b401490810366050484483530ad2042a054c049008600b4014908b1f26393c2ad9021211200b401480a92102248c42484b906a60bec17c833f046502a60168029036605041a9856923e603247664049808600b401483ff20e60124832873d014737342ff4049808600b4014908b20e60124810835d1f260ffc84480a31b9a3b3408585690aee13ec27c90810aa6021438988970a75028e021802d0052422c84486f506fa00c4839804920420d747c98e4f01561c4c7f2855702aa263445083490c1a0f8414d856921024d4c9a740498052010c0169073009205fa03bd239041d012601480430e3a0124016812d13260ae4158831f04be055c17c8309210d0126021802d0052422c84486f500220df40188f931c9e1c4c01285571fca0554470882b0c56228c1898325063e255402486a7052e146419b865912ee20c41c282fe80d70284182404380d601dc58f80428127147c8ce8379258901ae589807680c318841a7405980b200e431681f30cae4c646f581f5055a0fe407488e506ca0b2a02cc37310d5010e0218f97213a41dc00e8059204a01848c4906880c3010c84e907700b240941ae8f97003a01dc03091911e89018684e902506ba3e5c65e908d24be04cc76880792136497c8468039213a40941ae85d12422122414d85a7199249b202cc043213a01647a28f97003a41dc03b909b0e5e204c21384e121190166021907700ee3e5c02c80b720d10166019805f0c5a426445183250d761baa021c07700d60164021806120fe3cfc831901f0aea02b40494061808601ac02c80a300c211340598069054a02a424d848c80c3028c03b8061015202fc0b18f94817f007431a40b7803a098a054cf151e6215d408f404380b201ac054804320fe3cfc8318571015b157c83e404380ee02cc0218f9f1e2a15c40564043816e15c405f849b0abe010c3c740bf8ae2140c6ea8b4f0fd2122449185a11c4502de1528f4d0936007449b87a10e5a02fc547846f08e60dfc40882d1029502ce83880b306c63cf2056c55f1f3902a603b809300d601dc03080a90ac2098a054c07704c62dfc2f98bd480c31384833405980d601dc02c8061089a01a40548f910cca494a054c44d24be01a401980a306ba02a447d91eb0b7902a683780b301f9018602c806b00ee0184049d26b0f05018603b809300c1028e7cf801d0835024e08480a9029a40ac021918880c301dc08480a900c202a405180ad22f6024a056c56924be193c36040a3815202b404984ad01464b1a056c56924be15042568085258e14c4294846505760092054c0ff2129024e034848b212501867ec92131fdd016603b806b0126016483f9063016e41fc2b88f91089a41f46ea87e3108602a43994059812601dc01983fb25160044035805900c202b4912876a815b15c4962906e80c341c430490a880b3024c03b803307f64a2c008806b00c215c402c8fe11ef6140c6ea8b4f0fd2122449185a10dd902a61a980a880b301dc1fd806b0066024c02c844d2516004415281c5015307340408033096e063421a80ac80b302cc5a7848920da150c21080590d8e0b8419382bc80c301dc01983fb25163e7c7f885030152) (q (ReplayFast.packedGroup 6 0xcec3ac84370e8a02640914045829200b402280ab00923b0481f8e430876411c01f81c500e603b48224049815601140a487dd005a034c7748fb11cda0664491833b0e4e43a43df87450eb200fc1858049038a0be42d490e309f211cc27e809b0982103a069c0ab008a05243ee80d3087603fc0678fb91f6e00fc07681c51f65033e0f480cf104d03fe7788eef007e07142f78eea81a739d4739803f038a17bc73740cf8eb2144c02440ab805a02ac067904f182a0c2c18982f906a6453482640cf815601140a487dd019e034c11280fe82530914146931281ff10ec82d82a501da032403988851e75034e0a48ec701723b12067ce490172391a055c04502921f7401680ab019e3f0c185874d1f81033e393875904c605240168efb222e012460a830b1ace0be42d488a8815701140a487dd015610ec0678149087603fc1318fc7035e3ab2067c14904c61c9c41382250eb2144c0248f0c8157098c1128e888093066427b84fb09fa15a409483b123e5011605581490fba00b4022872d0f1a034c87440458156061c21d80cf000a052410281a303623a947dc80ed182a0c2c7d982f9112e0ed41bd80450a9e0e4c1cb835700861a5411385090a0e18f4320845d02b601242538f18836302ac0c3843b019e00140a487dd12461cb439b88270f7e1e34244851309ee13f4207846d01a6341416c41a3815605243ee872d0f1a4404069cc150616034a0c3c1491cea38547188a79182a0c2c3c680d386260be410683b506f6089c1c98356815705243ee802d0156034c8278c1506160c4c17c83b502b30dec1c9877906ad034e0a480ab0fba098c016911b005a034c7e0835d0e5a1c9c3d08c8b0f1a1d6415082a304ea061c0cc91f304f2068c2b4856f09f613e428984fd263e049409481cb02b20bfc3bf4187829200b477e8c1518524c4a069c02d1cf902ae0a487dd019e034c13180aa81730a9460a830b06260be489e835322b502ae0d88205015607740f78f8c8157000c0d8843b000a416c60a830b06260c9c17c835306f60e4c1cb83570086089c283820d1236061c027878d0f32144c07b91f904ba02e4533829b015635fa0eec20503ba07be60a830b03de0be20eecfdf16ea05543ae860b20bd06c61128e4881a7033c0a487dd01a6098c1128fce81a705243ee872f04c60cec3e5876d044a06c489a8003000a0d7406989c70a2613ec365856923d906c619d876d0e5a1e7c39787cb04c60524112862f226a00141ae861b0536034c39b89c70912144c27d856903ba47cc74f40d386ba387406991f303623a0a112c72d0f1a3054185831305f208341a98227191609d40fe40cf829200b401f85b105fa033c87490470fba39d47dc8ef1087607a40cc88270eb2144c1c48128819f033c0168149007e1f74103c263222d033e103803f02921f74396871f04c645643178f731d12271c067851305b1081e01f81490b620bf41038fb9208e402473a87071de1081e2d882fd007e05243ee8263202e416c7e78e890e0e3c320a4c149005a036a0a4d25d0292311410380230b620c0c3fe420782920db41124149804616c418383030ffa4bec1ef80230b620c0c01f82050452081c16c822b064e14b4293816d029200240118295066a23fc1d087668453008c1ff803f00f2458c114822b821e00b42ce82d884530dac112c2fb033a0c4c1138213841a1e34401872c821f13e44d7810e841300b49a84207805a31f41b5803b03eb0c9c17d41f38036007475741f18036007475341eb8036007475241e59dda43bc1a590f883c7140c2c041db804e31ca0ebc8f11915075624d801283231b6c1e38190838b001416241c38b1202520dec72f0f7e449c7e98473126e140c5978489257e103a0ddc7490a1505c639688110f3e1e34152932523521bd43d08795045208ac13c867b06b605c20dbc629113206da0dccfbd078a3eca0dbc505059e11f424241af88e61cbc41387db0f7e144c0d740ff887603fa0dac473035f2ab4216840e835311cc0cdc72f0f7e103a0c7cfd5078a3f220c6c803032a38e20c0c50323fe49f40bd417f900610ec14c872f0f7e103c23990f482f71cbc3df843b0e6e0e542074177a08e481488341758a0615c434e40f9887603e20b9c369079d05be13f81ff05be09aa0a6c01b002e385a08bc35d0aee2d8206dc14d022e344406d86728083010436941638da647e48b985d881931274064415384ce07fa0a6cd110ce6353c8a9412b892e1b4c8fc9173025610620a5c255094103e607c85152489050e77782ab1d2d04fe17b933305f1043e01683aa8097005402540cf87fa093205fc60f07a101d6834805180a20162005c075014e017402c800b016b00a4835400b80ce02d405f80cf0052002c12990788017002c014908f05461b5419d87a1151e1f540a140cf827e033c01480b31f32423c32b834f204e1b54087413f805241e436a8634819f033c09ac0290da9033e39787e9005202cc90d8f988193299c07c870e813f126404f405980b2029e033802d0169016602c807580523d1a02cc067016a01d403380b500ba016405380390c5a00a4850908f0db203244348feb0a3e07545974059814e0164067813500b9033e01c862d06521abc6728899019d04d601c83d5002200a47f590a10a3e2cbc28180b6814f00e431681350652029a09ac029204e) (ReplayFast.packedGroup 6 0x8c01e804122fa03847ea8f1f0ae20a8c0ce822704161e342ca8fce81c3008c8be8503003a171c3688f7881b3036478280410aba00f406b91291ba6373c7418629037a05c489140d9807a010407080d91e2603fc06b8e8c81ff11cc00e85030dc624dc59787bf0912144c31492bd081d00f6020803d01fe4434020803d01fe0b5404792b308760a6489340ff81fe3f0c011812b1f9d03fe00e85030046171c075c72d0da644d201ec041007a15748868195224d00f601e80e19d5e06840c7403d8a06007406c911f1e26380470291ff08e61a743df840f0ad6065408c8b2f24c200f206cc01d236901060068fcd008202ae006801d013f008c6af912a80830104006913101ae014e7438f0b098a44bc6f28de102e244aa020c00d0082014c8904061860632a2029c00d222a0034011812b225501060069121001a014c01091151e1611cc020912a80a7003488a8f0b01b203b4895402f86060924100400d8292003404b8053005e0dcc3d480870b7201849578dd906164bec0ab827f02de4bcc0fc821705c62cac4a581510c8d014e1bb8ccf0b2632041a88cad00a500be00684a9005e00340a4802d013e438c7748fb108e602ac01f8c15030a0c2c1898e6d05f20dac05c80d3818e400205fc045262502e65f789550faa144c3e68452815700b401790e9013f003404f830b05f20dac01f8005030a025c0a4802d082e02ac06e825502ae4c4c16f81d91ec63a6432f8e2681570c2c00682f906d60d4c04b8149182a00b40e0931304ea07c4645409f829200b405f40538102014a017c00d09520524017809f001a025c0a4868f0ea200fc002818b018e003404b81490d1e1d4401f8005031630541898185040a0cb411c80d325b61ad498986610c9610dc05580b91ebe3bac737854b019102e624b80ed0286202a055ce7322063edc60b9006813f00b4883910521e63bc4239910106fa06fc24b8b650dea267c4d785130966252c3a48be6805f00bc006830b05f20dac04b81490d1e1d4410280ab0172027c069c30b05f20dac01f8005182a109404b802d03820cb4214931307da4b6c35a85c10cc20af4081864b09f60bac0c480ea81730c2c20b80b91ed102ae1858417001a0be41b5809702921a3c3a8803f040a02e405580c781ba02b6022814681570c2c17c836b06a600fc0028c15084a025c01681c1065a10a498983ed25b61ad42e082750cc20af4081825b0c9613ec3cf82eb0ad206248b980eb155a3a7204fc0dd00df04a40ab402f829207cc0178263224500be0a4800d012e00b404f80ad015600bc09581bf01da00844cf89af087601bc715402f87fe3dcc41a8219005e073401085690d963a2455685130fa645644e340ab9e263c3474f8f110dea0a9405540ad83e6043c2b482630676346478640ab8432369c2b484cc812f0c1c89c404583f2091489c8156801b00340168097008a413c185804985f204dc1b4804902ae0b940ad404984fe0914989400d808a003402280d3012e01140558073036605040fb8657026e0d4c0ad856920c2416c0cf804920bd02ae02281490fba025c05581230f1a47e43b49173015a10ec53389c7092e144c0da8ec4815b391c70784970dcd02ae82d8e4901e23b1a04bc045001a01140698149005a025c0f88045029200b40558ea71f8602b47df81f702b502b601680ad1f8902ae06380ab018e00b4070910d182a29e4189878d0241038606383ff005a11cc07f86e306761f6c3a29183238a447c13a803f182a03843289313000a0a4413740ff805a3a0473f81670279031e0a4802d1c2e3bf47808efb182a0c2c18982f923ea0d4c74c80ff018e3bda07fc02d0aee248c42480fe822f0b8c30c40ff8e663bfa04bc045001a011404b80d3830a03fa04bc04501a6025c08b81b3028207dc32b815b0ad20d4c7e78fd5026201247e94117822e048c280878c822f3f3c71b80f11f91025e0a48eaf1c1a3acc75681230f1a47e48b980fd012e3a3c063813a81a705243ee8045022e07dc05580d302b70a1c98940d39c3a3c3421d82651d3e0a1c0698232822f01140a487dd022e04ec0678a7908761e340918e82827705247828f091c323c0c185812305f21e343c4835323f2210c4e3851309f615a43998f06822f01140a487dd0e5e1cb43e587db0f1a048c16c81170a2611cc4e391831d19048e60a831302430834297820e822f38742be8f0c81ff00b4953800d02760c1c181815706d20bec0d9832705b21674087400d920e0dd4090800d000a09b41488d2281a70c0c0fe40ab8366050404dc3530671012637a8733107e0a1c21788090cd20a6c3804045808a061404d9047013601140c2802d21d2052404d81eb008a06147dc80491de1026e0228185005a02ac82780ab008a061401080d320b6026c0b1807281a701140c28149015607cc01080d300e633e431a8f3a81a701140c2814901563b1c226847305b2144c5b2905a815701140c28149005a02ac05fc1f1040d02ae0228185015602fc069809b1f91034e0c2802102c63f3a05fc149030a07cc13180491e1902ae0a4818503e6008405f8fd501563f2467c85c51e3d02ae0c2814903e602fc7ea80ab08e623c408b40bf829206140558049a54e092c07d82fd009102ae789835d03ad026e2c78653174a047c05f81608133055c12a8242809309d40cc81e9019e)))) (q (q (ReplayFast.packedGroup 6 0x1f7419d876d000246fc07382050122011c055873503320d4c17e812502f20bdc09782151c7a403c002817a81b3003406c90fa81570be461382fa813f027c92e802f013e02ac0f5800d117201843268c45013214f42b48b1f0eaa0794872404980c201246228098815700bc04f824b033a018407d825506da0a3432682c70ad202ac070c1f301b71d5413185031f9d02ae017809f00c203ec12a836d05f60c4c13a800d15160a94895409f805e193400680ab004603cc0ce83070606089c04f80db1172200c122814b06da03a495282c7062615a4106923709dd036e04f80e11006036a070c0ab033a089c01792a50626084a04fc00d21f600343e1809f015700343ee80ab117243ec07080e9a1e6292c82340e1815600bc00690fb11721f7432692a510820ddc37288f514760642055c7dd01b202ac06dc2631f9e448c929905a815700bc10280ab0fba098c396862f1ee503663ee800d01a7098c89540cd86061792055c377188a369c04080aa815b008c0a940ab988a4a9442083770b320c0c1df832c81233f747c58e4718324172037c24503fe0ba4032404986da07d2017c06f06160124017406f805e0a1c328806f262e0e3409b807b03fa09240fd407b8606045c2e1406f805e349c14386510082016c006880300de01ec04882d50e4e46cc24891288123200c2b9833b14961f545568ae080f7200c0398f8d0a061c9c8d9928920c101be82c8fcd224247543ed8f0b0b4a44c2027c24903f901061b98cf0807b04dc32b85b91bd617c413f83c302ae1e2c472832111d6162c074402f80820614020830b005e00f400680f30c9e013c037803f182a0be41898353076a13848738ee91cda3ec487690eb0a061d8c81f851101a501be3c190e4809f0104017804f182a0c4c0378fbd1f6e38c47dd827317ca0f5a037c03d0082305418582f9076a0d4c189803f000a193c079802f0a0601bc21d844b05323bcc884900b0ec60374056904880df39e473982cd1ced013e020830b01e600bc006803d03d6193c1fe8fb521fe39c4776843b21fa43e437a86f7200a00fc60a82f901ba0c9c18982550e0a4c4c11382ed008a1c94027835f163202445174041807a01040c18041007a014e0118052808300f4017800d008222e4037807b01ae43a203dc041005e07ac0ca910480df07ac037864f00f643a48808f6102ee44140db86a9201101ee96790e880a7036c339819d052a193c8be805280ef43a4037ce7501564412020c00d21f600be01e8041005e008c8be807f070219cc0ce82950c9e014e0668112808300f406d802f807a13840298041005e3f1459d81951fad00be020802f00a600fc0378fc11d4e197c719406f982a0c4c010801100de063432f81951fa101be756806f1d6101060178053007e004418582f906a63054189804100ee3b3c77d407784c60654787404180824c9a037c2a50a3601da017c02f007a00ec010806f03e607b2037c63f00f500ee0108cf8805f00bc7ea8fcf054a1f7439788132586339c7578e3702e23f4a017c02f0076098c89a402f8fba014c01e802f0e5e1fa41318503092213b4899905b0a3e06dc80b402f80a601bc0178fc3002206547e9406f805e0044029806f223e065489b406f80a600bc037803c815710ec14c406f802201bc77e9117223a36e473f8dbb02e101be0028011032a3c440c08e8a805f1f7401780ea8077006400a8e20805f01bc01e82010406089c13a82930fba0814017814b0076236c54f905a80df1f740378d5f1f9d01be3ee86d100de01ee6af8f7280df014c01e87dd05fa0ff404291631abe01ba01dc36b007501be00091bf0a06049c7448155202d011e70d8efb008e3ae201dc08907aa16640e881cf0075014e029920f007a1384029830b001a01bc60a82f906260d4c8a68fca80df014c0c2800d098a014c185803f182a0be41898353076a01ec037815880f74534889406f982a0c2c17c83b506a60c4c03782a5227a1e248ab807b04ad01be60a830b05f20ed41a98313001a3a148968c17018e453480a405380a600340558fcc80a700f40298021001a131467c81ed1ee1014e0069131001a014a01ec00d007a01bc87790f71f66140c06c830b007e305417c8023076a0d4c775876300e643c4063803f004239bc60a83131f6643bc801851121e9036601e90f300df00f406c806f007e008c01080e11d4a38c40dc86e30fb5038606c806f007e00840118011084a00f428180e11dea39e423986e30f7e249c207848902fe10dc5fd90ec81c3140c60a830b05f20ed41a9803f004600346e486dd1bce1a5496d81bb04aa19bc31e931280df0364907803d001a03641858eed01c213f46f39359182a0be41a283b5072e01ba070c03d01b211cc0068fb5003a0c2c21280e121ca03fc06b8e7081ff11cc37187bf124e1b7c20740e19f6a007439787bf081e4a9c21d8e7081b300f47dc80e101b200f400688b9220e497494487e9124639d2070c00d007a036445c91070ae24a243f187d5155a3bc206cc03d001a43ea01ec03d01b24c4c1138c15062600fc008833281b30c2c17c8353007e0044905407b84ea4c4c1a080448083322c8a2827523564c4a01ec041007a036401180e105aa45f47e491291ed60074151872f0f42481439387e906a601cc3ac8dd500f620742b48381032614fc2c640e181b2) (q (ReplayFast.packedGroup 6 0x4c04690b3003a00bc24e873b1bfa399c0248ffa803b004c03680c721ba0214162801d21a101b603680931ccd01b604d806d08da11cc22d8ee280db035c85f84970136009c010801308a21f4c3e8915923261eec12580fb24ba09d4771801b013a03dc03680710ac610dc2238415081e144c27e84f52609026e0498e6701364974771409b8126399c017808d216611cc47883d8812702242be90be81132c7c009405f854e0752009c09321a2004c01790df0136031c04280a100be33e4733405f80be014c771405f805a42fc21d8017011212a481c805f1f55028686f809321a2026c0638089002600bc042802d217e02348598011000600840118e671f563b8c21d805f207202847fd811117be053c3d0405fa3e6017c5ef409b8126434401690bf013600840118e6701e23b8a04dc09321a2004c01790df1f56017604690b3005a42fc2be8e6703b640e41ae805d027a3b8a049c013005e437c2738093018e3eac9828175169e3b8c24b802322fa42fa049c013005e437400ec64f259e03a485f4013811a42cc15390df0026434404980c7011200743d04089811a42cc1a9835d207202242c8811f0e56033a049c02d217e088c00ec01d1f55004e86f84e70026031c24d9305169d004e86f80131cce023485980531dc6006c08680fa8027023485982a71b0a360400b8c5b0e5e46441bf87cb0fd20d4c1ad835d01fa40e485f808900a606dc77190dd1ff6004c13b8093265a127c2498138811b41b402d8ee3011a349c733408d811a031c239809b2072187486f80d121a24c140e140d1811a031c01690bf087603b486b409b88e63eac04d802d023242fa04dcfab03c64342046c72121be195c0468041050e41b2046c08d1dc640e47d58019013643442ba93050ea9026e0468ee30116195c13483e903663eac04d9038819f0d4c1a840c7a0ce0116864920f018e43140c280dd217201147d240c7805a42e486481851dba398421d80172196419c8648fa5019e01cc01f830b182a0be4189836b01a2031c7fa40dd9cc210ec7d285030532432a022c02d218a140c8648b1f20ce00fc907830b182a0be486680d72196431c76e8313076a0d4c73085110ec63fd403980dd04aa01140fe41179b9a497408b412381d241f2090c06720c9045e1fd813281570fec00681291cc501be315806f00ca0b8c69940998f720c94997815680731ee419489050a8a0bea017c039024e048c7ae800709fa045c7aa81211ea600bc04c856909de1f8c3ea934508a900be79e81271ea2048c7ae800709fa04847a9802f0156389474a84c7087606a2093c123163e3d72091c1211ea6048c00541218016014c74a8039024e389468a8120825300840d34127807206140054125813200ba091c1171eaa15c40918e95155a1f5c8d98dd51e2d048e9078038824320ac08b8f551eb604847a8851b0016305418980770d563d5c37a8f5c82433d6c7ab84e11ea6045c7aa884700162c7c1858f5d05f21bd42b886bc80ab015401c410382ae4b6c21e40ff950e0f2c35c405580aa046c02c405581d6045a015c7b9046a00ac08180548073048407f8f6500b218b401c8123053a08dc60f83bd08560b043448644824304847ac412382260162090c00d1e9103fe07f8f2b1e9200347ac859f1c56200c21d88270a423dda07fcf49001a3d6401a862b046e0e9c6a38c1f00ca03fc19582e307de07f416083910505045e08b864f04d23ccc0058f1700a63a540168f51023238940c28f588233006421d80ce822f3c5c00e802d1ea23d4c1118f5682271ee408992ad02e5044e956826d0506079a048c3b7012103fe19180fe820f231c4b58ae480f707f4989807a81ab035402c410393fe365c0b483a281ff0cac12a40e781ce40e2077c08101dd03ce028906281d7003400540e9832a101c2068298816f006c00e8ea28167125c90c40a988d2352c2334079a31a184a02ec107003e01e42bb835d01510096070800d001601742568d11001a002c96384ad0b42009202ec00d01c20fec02e8029016e04d484785030b8e18a48e180b280bb0034070802d00b902f60068066815302f40cb817d0aa21dbc13a87d7015101a6006806881c3003409940db850e0e3498b808b034a4824171830d0c31026645483bb1bed00be010802f0131020e143804f0ca213cc041826f055e085c15b831906ae331433481bb0c7a1a6a06cc287009e1944279808304de0abc10b83190c660d5a069c813109219ec3628681235902ae0118c1304ce02b410182450905027e24c87cb0fb61754407409984aa452c04c404f861a013a023c287034a16b499d9258805f091c606400d840a0034017864d00ee011c1ba828709e609b417d8383077a024616f82c280ef0c2c03b9209000a00fa03bc30b0dd21a54003920f109e071c1b681bb24b21ad412a4047813e011c029c18300a5011e017864d001a011c0308077012222e40f58c45013228ec29e4091805e01843268c45013214f42b480e080ef00bc02380490042027c073800d098a01dc45c8eed20863ed4802873505fa080411382bf21f901de00684c501a5011e01780d9008e003445c8b1f00ed011e06c809f0fba098c06d85691f9e00bc326853d0fba00048df872f0fd22c7c62280e70a0613b402380cd02ae095412281fd05fa416c8d18f0c808f140c017864d0a7a) (ReplayFast.packedGroup 6 0x4e8a9857b00120a3c00981df0a0e13dc08086930cc2454c2bd800903be141c27b810102a2120403f920f0032001c25480310c9e00b432580a9022e093a009c019000e12a40188297051e34442408009241e193c8bb86150162135426b8013267a000c00f824f02da192c3bd868d027d00c61ee83e506f63762004c00f006601143898067046e00c40ce8008808b009400e4033804a0ffc32786270c56007200ac033002a003c00c8045009a01260c2801c808b167c0334033802a0064019801d1cba42c40078019002a10ec0538fa1241e3b6408c80ed205e12a40634033801e019c01687b9023603fc1f985d314e1004e016864f00fe120468884a9015213641fa400f804a004c00792b1014d003e00980450066113400780a7120a0122022c013001e00cc2268713008a012608d8030808b004c3158713001e00cc2268059013a028c4518325120600c6003822a801f00cc2268009013a003c18f8716801f00cc226800900b20274018800f07ce44e41848d8f035a0d841cc839d01fe0124022805704360844324806502a2032a02bc0ef0d8604b408a4045889a00b425986870089003e00781570012028c02c4045800e00b402284d309ee1d4c3374031801e24141948703039a4c0c6c780568013003c00387b9012e046c12a823102ae00240fe92f5116a033c1718b9e801f0dac92a40098012001c08d80970f72095411881fd019e043c007857f0126121c310866f11460fbc1104009812e1ee40048003006200d40f087510316095411881fe806700b401984a92102046c016910c806700b402e80730066408202ec0bb005a0064871800722220d7477b910f221642043dc811b01fe3efc085856907e613ea019c64f0685004e01680192156001c86190c1217a02fc7d1805d0066193c02982691db640c41ae810b0ad20fa4002803f0025017601680bf1f4642f486080192156001c861823f005e01d476d8023241e017203ac02d017e3e8c00390c308e600740c2830b182a397c17c8313076a02e41a98ff3027a03348188255009d01be00680b6808b181c4e640078c9a029c1a180a7001a001c047801d014e1934374830b00de305417c816b25b60db412a8092800f029c0038803001a00b400e920f00de011476d82231dc1001e053800d0356092c953801d0cfa001c283812503921a1c223864a80df163c0b5406b843e21bc620405f8c0203d2025c2b10572055a023c68f01c6108448487110a5a161c27d403d873e14b43654037804a2a5200cc001002b0034053400f8c0e185410440018002044c06a8001801e0074000804700be031c00a801900de0c2c4038017125e46c47c3815d1f5100660508000802b0074008803f1529003e0239069003a011c02f80c700de483c18590351dbe201c17c8fa7002e0d4c09e4001816a01ac0238001007a3e9a000c03d008e000402f808300be011c0008edf0032031c867811d005d000602390cf07f6017c063807d050a008c0558523001e0054017803700023fdc39f807908da012a035cfa3003a011c85d805f018e037476d847300b702240f19030808f01ac0168047005e017c06380751db647fc3ed805a80eb01ac01680d080b700b437990bc808f00b4035805f00ea419402d8047003901d603584e7010e0d4c2798074810f00b4035801709ce017c063808700e901be18587a880d7007403d806b00be031c90780b70bdd01ae03d806b00b63b82035c05f018e0ffc239801b178600bc6ef8e65087606ba02fc05f00d6022c0379068811700b4037806b024101ee016812080df01bc0458657050e09c413781f700f501be045806b058a036c00e406b8226035202fc05f09ce044c028405f816a022c32b801d07160c2c17c828701b209bc0489312805700e40154041846e01ba019c00d0089005e838801d002e06147354017803a41c400b920f1dcd005e03580c721b615f4861802d21aa010400b805f005d005e03580c708e6436c2be90c30c52005c019802d21aa3ebc0528937117e2cba035d0db003a41c41fe80530c9e3b9c3c186272186032485b873b012a00bc86a806b207a04647d740c9850e036498b802f0536032204ac64f0f06438407490c2810302042914041a16e00f601e80b50082113401983fb181600b4041c0830039010607280c6807b002c143800b005e034c01e8041018e005c39787e90fb603c406b84c901ee11cc379809521b503de751921b1dcd03c62b9825124a63a8a06bc0c71d7e1bcc81b4041a62e0e340489313003900f602080c7262e0e340488353020a384c0168721007a4c4c7358e411c5e4c143b1404181ae384c71784730ca2140c02085811c81034e02d800a818b014483240c18722104a052c50321a9012e01180c1018a03dc0cb804b06aa0292043c00d217a430437a805b001a3b6c14386511f4600640789031010e09bc14d872f01a503c62bb810a81cf42fc06ed20f20c9034602d9064819f1d4c0cf84f880eb01d405fc02d20c902862088120813b00c402c409ba4ba200a049c66d0cd213745a3408d8c9e19b423486dd0ad23712027c04f06d602fc01f4089a17e4194907884f1db605d48614071804a031a036c62907f612d4063862907f609442b891c3216d007600e90d68093161c0e992a0803b41b4009806d018e039c03680c700a63b8c00d8089217e))) (q (ReplayFast.packedGroup 5 0x45898012800302f40004003802a000c01f8011002a003400580090026000c00d8e75003a10ec4268a4f20110046401800b8012004c00d8123001a007a004c0030012018c004800d00060042004c0070006006c079800b258e02048be907500d2002476584730f5d000e0018015805241e2001c0230042000c00c82370c56351c60f87b9023601941f7830700290066006801b1f42397476c85030032004c21d82992169006e0039077001a42bc08d800721f50066000806c8027009401b801300323a9c0038019001a004c76d80271006385c77f8ef9007200b401881091d6d004e0038039003600ac009823700620c942309114802700ac009811b1f85004e00984730a0600ac00d8019004e003c73f80070a1a009c3dc862b046e00b403281650996041c21b819a802700ac00d8039002600cc73d910f005a00c4084900c8057001c009800d018e42ec239805b1f45009e0108027005500d6003800d003a01dc00b4019801a4ac407340138026046c01d800d2062004c18582f906d600d401e8c15062611340198e5f009e006412a8ca1019a3fca01ec013001a046c7d14035800e004c006811b2175004e0039115223a286400690bf089a00cc0168013202100c68f4806a802700c428f932d0fc21f8c3f4875b22ae00f401a91c7002643a201ac2370f7200c401a8fb0807b08dc3dc80311cda00d60358325015a0534397402d806a00b201dc007007a00ec31591c90072445488f8fc300a628641ae87631df900f608d803b800e003485d90bf007e483c18580051db60be49048fa306a6057c00b4039801a00c4855811b21d100de00380c4806700cc01b800b003f007c024403781d600ce00f807100760094832401f800e007a018c0e1000100b61948d46804f001c028802100c2009c11a8039189627fc02580990439007e2cf8050803300948604015852607f2009c31300d5004601f801c801f001c08d8050801300345bb4007801e0024003811b00cd001e01280b5002600540128011018e00240078185007e3054185920f084a4c4c3ee800505f2089c1a9801f007a001c02a809f23d612ac77080f91cc9001e1da80190012238c003804700be0dec0a280c119fa13ea00fc0090616004c98982e5027d004e00a800904ea004c0c28295007e02bc3ee8c8e8027009405a4011804a0024009801f005a004401f80de805b09d400a80250012322c03d8353015e00fa00fc64f003e11e4343866a803f007c012807a803f007c00c8007095200c4004830b027d007e00480e303be13ec99486ce80270024327800f241e454c2408d11006e1224009866b09ae077c2838bf509ed) (q (ReplayFast.packedGroup 3 0xed4751837b08e61bbc97b8042802b001c03b4013800e00340638077000e003400b91b51cc6483c76f84730616305417c8353076a433c09e80b3206a004c02780970f060a3432d810280230034024400b813601ba002c0090016003400e805300de0014270800d002600440748fac8023001c0068fa6800b1384029800d007e0c2c0c2800505f20d4c00380130c9e004476f90d31cc6433c21d8d1517be211c24491410e650046009801101d239a2008c0030a0610ec0088299005e464486c40118006140c0429261191646c40748ffd04ea15a42ba903b039a1c64046400b806a0026012800700a202d2001c0030003) (ReplayFast.packedGroup 2 0x240008003064a003c3dc82550009000e00480010006167c4018030800b1ee411b8c4103fa0c94183804102ad00060048005000e002c006801d0022004c7d3800d018e003400a80170ae20004001800d0616483c17c8ea306a6013c23980c2800300347c38001001a0c2c60a920f05f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37251 : (runProg 6 (evenMask 217) (s37251,get4 s37251 0) p37251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h73 h74 h89 h98 h116 h118 h119 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37251 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3761,Z7334,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z933 u81 81) u114 114),Z5128,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5830,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2471 48),(R Z6705 u58 58),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u65 Z231 65),Z4742,(R Z7531 u18 18),(R u65 Z231 65)⟩,⟨(R u118 Z1125 118),Z5234,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1960 118),Z6068,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2840,Z6855,Z2840,Z2840⟩⟩,⟨⟨Z377,Z4851,(R (R Z7682 u58 58) u119 119),Z377⟩,⟨(R (R Z1330 u25 25) u58 58),Z5404,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u34 Z2141 34),Z6248,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3253,Z7008,Z3253,Z3253⟩⟩,⟨⟨Z647,Z4981,Z647,Z647⟩,⟨(R u32 Z1522 32),Z5670,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2330,(R Z6437 u58 58),Z2330,Z2330⟩,⟨Z3465,(R (R Z7185 u58 58) u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R Z7402 u18 18),(R u65 Z64 65)⟩,⟨(R Z985 u81 81),Z5147,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1798,Z5864,Z1798,Z1798⟩,⟨(R u113 Z2511 113),Z6730,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z276,Z4762,(R (R (R Z7562 u18 18) u119 119) u123 123),Z276⟩,⟨Z1159,Z5271,Z1159,Z1159⟩,⟨Z2001,Z6112,Z2001,Z2001⟩,⟨Z3009,(R (R Z6903 u18 18) u74 74),Z3009,Z3009⟩⟩,⟨⟨Z478,Z4878,(R Z7800 u58 58),Z478⟩,⟨(R u89 Z1389 89),Z5508,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2209,Z6298,Z2209,Z2209⟩,⟨Z3320,(R Z7054 u18 18),Z3320,Z3320⟩⟩,⟨⟨Z688,Z5032,Z688,Z688⟩,⟨(R u96 Z1561 96),Z5703,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2347,(R Z6482 u58 58),Z2347,Z2347⟩,⟨Z3525,(R Z7215 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z155,Z3868,Z7426,Z155⟩,⟨(R u116 Z1025 116),Z5172,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1851,(R Z5964 u74 74),Z1851,Z1851⟩,⟨(R u116 Z2674 116),Z6780,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z296,Z4781,(R Z7603 u123 123),Z296⟩,⟨(R Z1198 u119 119),Z5309,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u48 Z2032 48),(R Z6160 u58 58),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3115,Z6934,Z3115,Z3115⟩⟩,⟨⟨Z555,Z4910,Z555,Z555⟩,⟨(R u96 Z1444 96),Z5547,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),Z6346,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3352,(R Z7086 u18 18),Z3352,Z3352⟩⟩,⟨⟨Z739,Z5065,Z739,Z739⟩,⟨(R u96 Z1605 96),Z5743,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),(R Z6596 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3642,(R (R Z7261 u74 74) u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z182,Z3885,(R Z7487 u58 58),Z182⟩,⟨Z1071,Z5200,Z1071,Z1071⟩,⟨Z1912,(R Z6022 u123 123),Z1912,Z1912⟩,⟨(R u118 Z2775 118),Z6810,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z340,Z4817,(R Z7632 u123 123),Z340⟩,⟨(R u96 Z1235 96),Z5368,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R Z6206 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z6967 u119 119),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z591,Z4932,Z591,Z591⟩,⟨(R u89 Z1498 89),Z5574,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2285 112),(R (R Z6393 u18 18) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3430,(R Z7115 u58 58),Z3430,Z3430⟩⟩,⟨⟨Z775,Z5087,Z775,Z775⟩,⟨(R u96 Z1646 96),Z5791,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R Z6641 u58 58),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3699,(R Z7307 u18 18),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3820,(R Z7340 u58 58),(R u65 Z24 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5132,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5834,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2475 112),(R Z6712 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u65 Z238 65),Z4746,(R (R Z7537 u18 18) u123 123),(R u65 Z238 65)⟩,⟨(R u118 Z1131 118),Z5242,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1977,(R Z6086 u119 119),Z1977,Z1977⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R Z6878 u58 58) u119 119),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z382,Z4860,(R Z7687 u123 123),Z382⟩,⟨(R u89 Z1340 89),Z5414,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2168,Z6264,Z2168,Z2168⟩,⟨(R (R Z3262 u119 119) u123 123),Z7015,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z660,Z5002,Z660,Z660⟩,⟨(R u32 Z1532 32),Z5683,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R Z6442 u123 123),Z2335,Z2335⟩,⟨Z3501,(R Z7194 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R (R Z7408 u18 18) u58 58),(R u65 Z116 65)⟩,⟨Z995,Z5151,Z995,Z995⟩,⟨Z1808,Z5870,Z1808,Z1808⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6740,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z284,Z4767,(R (R Z7566 u18 18) u123 123),Z284⟩,⟨Z1165,Z5285,Z1165,Z1165⟩,⟨Z2010,Z6120,Z2010,Z2010⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6909 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z484 u9 9),Z4883,(R Z7816 u58 58),(R Z484 u9 9)⟩,⟨(R u89 Z1400 89),Z5524,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2224,Z6314,Z2224,Z2224⟩,⟨Z3324,(R Z7064 u119 119),Z3324,Z3324⟩⟩,⟨⟨Z697,Z5045,Z697,Z697⟩,⟨(R u32 Z1577 32),Z5712,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),Z6490,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3572,(R (R Z7223 u74 74) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3872,(R Z7432 u123 123),Z161⟩,⟨(R u116 Z1030 116),Z5179,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1864 116),(R Z5974 u18 18),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6790 u58 58),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z300,Z4789,(R Z7609 u58 58),Z300⟩,⟨(R u32 Z1203 32),Z5332,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z6168,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6946 u18 18),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z559 u73 73),Z4915,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1451 96),Z5554,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R Z6354 u18 18),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3385,(R (R Z7092 u18 18) u58 58),Z3385,Z3385⟩⟩,⟨⟨Z748,Z5069,Z748,Z748⟩,⟨(R u32 Z1629 32),Z5748,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,Z6604,Z2401,Z2401⟩,⟨Z3649,(R (R Z7269 u58 58) u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z186,Z4512,(R Z7494 u18 18),Z186⟩,⟨Z1083,Z5204,Z1083,Z1083⟩,⟨Z1922,(R Z6034 u74 74),Z1922,Z1922⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6816 u123 123),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z346,Z4821,(R Z7657 u58 58),Z346⟩,⟨(R u96 Z1242 96),Z5378,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R (R Z6222 u58 58) u74 74),Z2084,Z2084⟩,⟨(R u118 Z3189 118),Z6973,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z614 u74 74),Z4942,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u89 Z1503 89),Z5579,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2295,(R Z6398 u18 18),Z2295,Z2295⟩,⟨Z3439,(R Z7148 u119 119),Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5100,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5810,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R Z6646 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3706,(R Z7313 u18 18),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,(R Z7367 u58 58),Z35⟩,⟨Z967,Z5139,Z967,Z967⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R Z6717 u18 18),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z261,Z4751,(R (R Z7543 u18 18) u58 58),Z261⟩,⟨Z1138,Z5261,Z1138,Z1138⟩,⟨Z1984,(R Z6094 u123 123),Z1984,Z1984⟩,⟨Z2991,Z6885,Z2991,Z2991⟩⟩,⟨⟨Z403,Z4864,Z7775,Z403⟩,⟨(R Z1359 u74 74),Z5425,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6280 u119 119),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7034 u58 58) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z667 u73 73),Z5015,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1546 96),Z5689,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,Z6458,Z2339,Z2339⟩,⟨Z3510,(R (R Z7203 u18 18) u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,Z7414,(R u65 Z126 65)⟩,⟨Z1016,Z5157,Z1016,Z1016⟩,⟨Z1814,Z5903,Z1814,Z1814⟩,⟨(R u116 Z2660 116),(R Z6752 u74 74),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z288,Z4771,(R Z7574 u119 119),Z288⟩,⟨Z1180,Z5289,Z1180,Z1180⟩,⟨Z2021,Z6136,Z2021,Z2021⟩,⟨(R (R Z3078 u52 52) u58 58),(R (R Z6915 u74 74) u123 123),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z522,Z4892,(R Z7831 u58 58),Z522⟩,⟨(R u32 Z1419 32),Z5531,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2233,Z6322,Z2233,Z2233⟩,⟨Z3328,(R Z7068 u18 18),Z3328,Z3328⟩⟩,⟨⟨(R Z719 u74 74),Z5056,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1581 32),Z5727,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z6574,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3616,(R Z7229 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3876,Z7461,(R Z165 u3 3)⟩,⟨Z1042,Z5186,Z1042,Z1042⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5994,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6798 u18 18),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z320,Z4795,(R Z7615 u58 58),Z320⟩,⟨(R u32 Z1212 32),Z5342,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),(R (R Z6178 u18 18) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3152 u121 121),(R Z6952 u18 18),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z564 u73 73),Z4920,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1458 96),Z5561,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R Z6370 u18 18),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3395,Z7098,Z3395,Z3395⟩⟩,⟨⟨Z764,Z5076,Z764,Z764⟩,⟨(R u32 Z1636 32),Z5764,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),(R Z6618 u58 58),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3661,(R (R (R Z7288 u74 74) u119 119) u123 123),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z190,Z4720,(R Z7500 u18 18),Z190⟩,⟨(R Z1093 u81 81),Z5217,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1928,Z6042,Z1928,Z1928⟩,⟨Z2795,Z6822,Z2795,Z2795⟩⟩,⟨⟨Z350,Z4825,(R Z7663 u119 119),Z350⟩,⟨(R u89 Z1281 89),Z5391,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6232 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3207,(R Z6979 u58 58),Z3207,Z3207⟩⟩,⟨⟨Z621,Z4948,Z621,Z621⟩,⟨Z1508,Z5583,Z1508,Z1508⟩,⟨Z2312,Z6414,Z2312,Z2312⟩,⟨Z3447,(R Z7155 u58 58),Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5108,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5819,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R (R Z6690 u58 58) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3713,(R Z7319 u18 18),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3828,(R (R Z7395 u58 58) u123 123),(R u1 Z40 1)⟩,⟨Z979,Z5143,Z979,Z979⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5856,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6723,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z268 u5 5),Z4757,(R (R Z7549 u18 18) u58 58),(R Z268 u5 5)⟩,⟨Z1142,Z5265,Z1142,Z1142⟩,⟨Z1990,(R Z6104 u74 74),Z1990,Z1990⟩,⟨(R (R Z2997 u114 114) u121 121),Z6892,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z471,Z4870,(R (R Z7792 u119 119) u123 123),Z471⟩,⟨(R Z1381 u25 25),Z5472,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2199,(R Z6288 u123 123),Z2199,Z2199⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7041 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z676,Z5020,Z676,Z676⟩,⟨(R u96 Z1556 96),Z5694,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,Z6466,Z2343,Z2343⟩,⟨Z3519,(R (R (R Z7211 u18 18) u74 74) u119 119),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R Z7420 u58 58),(R u65 Z130 65)⟩,⟨Z1021,Z5165,Z1021,Z1021⟩,⟨(R u34 Z1820 34),Z5956,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u116 Z2664 116),(R (R Z6762 u74 74) u123 123),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z292,Z4775,Z7597,Z292⟩,⟨Z1191,Z5304,Z1191,Z1191⟩,⟨(R Z2027 u119 119),Z6144,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3101 u123 123),(R Z6928 u119 119),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4902,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5538,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2239 u123 123),(R Z6338 u58 58),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3337,(R Z7078 u119 119),Z3337,Z3337⟩⟩,⟨⟨Z724,Z5060,Z724,Z724⟩,⟨(R u96 Z1601 96),Z5733,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),(R Z6589 u58 58),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3620,(R (R Z7235 u58 58) u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z178,Z3880,(R Z7471 u58 58),Z178⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5192,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1901,(R Z6014 u119 119),Z1901,Z1901⟩,⟨(R u118 Z2764 118),(R (R Z6804 u18 18) u123 123),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z332,Z4803,(R (R Z7628 u119 119) u123 123),Z332⟩,⟨(R u32 Z1219 32),Z5359,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R Z6188 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3156 u121 121),Z6959,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z579,Z4927,Z579,Z579⟩,⟨Z1480,Z5565,Z1480,Z1480⟩,⟨(R u112 Z2275 112),(R (R Z6386 u18 18) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3417,(R Z7104 u58 58),Z3417,Z3417⟩⟩,⟨⟨Z770,Z5081,Z770,Z770⟩,⟨(R u32 Z1642 32),Z5772,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R Z6624 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3668,(R Z7293 u18 18),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4737,(R (R Z7508 u18 18) u119 119),(R u65 Z221 65)⟩,⟨Z1103,Z5230,Z1103,Z1103⟩,⟨(R u118 Z1953 118),Z6050,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6828,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z354,Z4839,(R Z7669 u119 119),Z354⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5397,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6240 u18 18),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3228,Z7002,Z3228,Z3228⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4969,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1512,Z5610,Z1512,Z1512⟩,⟨Z2318,Z6422,Z2318,Z2318⟩,⟨Z3455,(R Z7171 u58 58),Z3455,Z3455⟩⟩,⟨⟨Z923,Z5114,Z923,Z923⟩,⟨(R u96 Z1658 96),Z5826,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z6698 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3756,(R Z7328 u119 119),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z7335,(R u65 Z19 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5129,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u34 Z1725 34),Z5831,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2472 112),(R Z6706 u58 58),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u65 Z232 65),Z4743,(R Z7532 u18 18),(R u65 Z232 65)⟩,⟨Z1126,Z5236,Z1126,Z1126⟩,⟨(R u118 Z1966 118),Z6070,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2865 u52 52),(R Z6860 u58 58),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z378,Z4853,(R (R Z7683 u119 119) u123 123),Z378⟩,⟨(R u89 Z1335 89),Z5406,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u34 Z2145 34),Z6258,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7012 u119 119),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z648,Z4992,Z648,Z648⟩,⟨(R u32 Z1523 32),Z5671,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,(R Z6438 u58 58),Z2332,Z2332⟩,⟨Z3467,(R (R Z7186 u74 74) u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3852,(R Z7403 u18 18),(R u65 Z67 65)⟩,⟨(R Z986 u81 81),Z5148,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1799,Z5865,Z1799,Z1799⟩,⟨(R u113 Z2513 113),(R Z6734 u18 18),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z277,Z4763,(R (R Z7563 u18 18) u119 119),Z277⟩,⟨Z1160,Z5273,Z1160,Z1160⟩,⟨Z2002,(R Z6114 u18 18),Z2002,Z2002⟩,⟨Z3018,(R Z6904 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R Z480 u9 9),Z4880,(R (R Z7812 u58 58) u119 119),(R Z480 u9 9)⟩,⟨Z1394,Z5511,Z1394,Z1394⟩,⟨Z2214,Z6300,Z2214,Z2214⟩,⟨Z3321,Z7055,Z3321,Z3321⟩⟩,⟨⟨Z689,Z5035,Z689,Z689⟩,⟨(R u32 Z1574 32),Z5704,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z6484 u58 58),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3528,(R Z7218 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z158,Z3869,Z7427,Z158⟩,⟨Z1027,Z5173,Z1027,Z1027⟩,⟨(R u116 Z1852 116),Z5966,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6781,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z297,Z4782,Z7604,Z297⟩,⟨(R Z1199 u119 119),Z5312,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2035 48),(R Z6162 u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3121,Z6938,Z3121,Z3121⟩⟩,⟨⟨Z556,Z4911,Z556,Z556⟩,⟨(R u96 Z1445 96),Z5549,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z6348,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3372,(R Z7087 u18 18),Z3372,Z3372⟩⟩,⟨⟨Z740,Z5066,Z740,Z740⟩,⟨(R u96 Z1606 96),Z5744,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),Z6598,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3644,(R (R Z7262 u58 58) u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z183,Z3886,(R Z7489 u18 18),Z183⟩,⟨Z1076,Z5201,Z1076,Z1076⟩,⟨Z1918,(R Z6024 u123 123),Z1918,Z1918⟩,⟨(R u118 Z2776 118),Z6811,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z341,Z4818,Z7652,Z341⟩,⟨(R u96 Z1236 96),Z5374,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R (R Z6218 u74 74) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3181 u58 58),(R Z6968 u58 58),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z600,Z4935,Z600,Z600⟩,⟨(R u89 Z1499 89),Z5575,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2286 112),(R (R Z6394 u18 18) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3433,(R Z7141 u119 119),Z3433,Z3433⟩⟩,⟨⟨Z777,Z5091,Z777,Z777⟩,⟨(R u96 Z1647 96),Z5792,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R Z6642 u58 58),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3701,(R Z7308 u18 18),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R Z7341 u123 123),(R u65 Z27 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5134,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5836,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2476 112),Z6713,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u65 Z239 65),Z4747,(R Z7538 u18 18),(R u65 Z239 65)⟩,⟨Z1133,Z5252,Z1133,Z1133⟩,⟨Z1978,(R Z6088 u119 119),Z1978,Z1978⟩,⟨Z2984,(R (R Z6881 u58 58) u123 123),Z2984,Z2984⟩⟩,⟨⟨Z391,Z4861,(R Z7772 u119 119),Z391⟩,⟨(R u89 Z1342 89),Z5416,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6266,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3264,(R Z7019 u58 58),Z3264,Z3264⟩⟩,⟨⟨Z664,Z5007,Z664,Z664⟩,⟨(R u32 Z1533 32),Z5684,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,(R Z6444 u123 123),Z2336,Z2336⟩,⟨Z3503,(R (R Z7198 u74 74) u119 119),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3856,(R (R Z7409 u18 18) u123 123),(R u65 Z117 65)⟩,⟨Z997,Z5153,Z997,Z997⟩,⟨Z1809,Z5871,Z1809,Z1809⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6745 u58 58),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z285,Z4768,Z7569,Z285⟩,⟨Z1167,Z5286,Z1167,Z1167⟩,⟨Z2014,Z6122,Z2014,Z2014⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6910 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z4885,(R (R Z7827 u58 58) u119 119),Z512⟩,⟨Z1403,Z5526,Z1403,Z1403⟩,⟨Z2226,Z6316,Z2226,Z2226⟩,⟨Z3325,(R Z7065 u58 58),Z3325,Z3325⟩⟩,⟨⟨Z706,Z5049,Z706,Z706⟩,⟨(R u32 Z1578 32),Z5720,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z6492,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3579,(R (R Z7224 u58 58) u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3873,Z7453,(R Z162 u3 3)⟩,⟨(R u116 Z1031 116),Z5183,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1866 u98 98),(R Z5976 u18 18),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6793 u18 18),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z308,Z4791,(R Z7610 u123 123),Z308⟩,⟨(R u32 Z1206 32),Z5333,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),(R Z6170 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3141,(R Z6947 u18 18),Z3141,Z3141⟩⟩,⟨⟨(R Z560 u73 73),Z4916,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1452 96),Z5558,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R Z6356 u18 18),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3388,(R (R Z7093 u18 18) u123 123),Z3388,Z3388⟩⟩,⟨⟨Z749,Z5070,Z749,Z749⟩,⟨(R u32 Z1630 32),Z5749,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2402 48),(R Z6614 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3651,(R (R Z7274 u74 74) u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z187,Z4628,(R (R Z7497 u18 18) u119 119),Z187⟩,⟨(R Z1089 u81 81),Z5206,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1923,(R Z6036 u74 74),Z1923,Z1923⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6817,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z347,Z4822,(R Z7658 u123 123),Z347⟩,⟨(R u96 Z1244 96),Z5380,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6224 u58 58) u74 74),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3190,Z6974,Z3190,Z3190⟩⟩,⟨⟨Z616,Z4945,Z616,Z616⟩,⟨(R u89 Z1504 89),Z5580,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2300,(R Z6400 u18 18),Z2300,Z2300⟩,⟨Z3441,(R Z7149 u58 58),Z3441,Z3441⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5105,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5813,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R Z6648 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3708,(R (R Z7316 u18 18) u119 119),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3825,(R Z7374 u58 58),(R u1 Z36 1)⟩,⟨Z968,Z5140,Z968,Z968⟩,⟨Z1770,Z5849,Z1770,Z1770⟩,⟨(R u112 Z2480 112),Z6718,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z262,Z4752,(R (R Z7544 u18 18) u123 123),Z262⟩,⟨(R u118 Z1139 118),Z5262,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1987,Z6098,Z1987,Z1987⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6887 u18 18),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z404,Z4866,(R Z7778 u119 119),Z404⟩,⟨Z1360,Z5453,Z1360,Z1360⟩,⟨Z2189,(R Z6282 u58 58),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7035 u58 58),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z669 u73 73),Z5016,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1547 96),Z5691,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,Z6460,Z2340,Z2340⟩,⟨Z3512,(R (R Z7206 u18 18) u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7415,(R u65 Z127 65)⟩,⟨Z1017,Z5159,Z1017,Z1017⟩,⟨Z1815,Z5923,Z1815,Z1815⟩,⟨(R u116 Z2661 116),(R Z6755 u74 74),(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z289,Z4772,(R Z7575 u58 58),Z289⟩,⟨Z1185,Z5291,Z1185,Z1185⟩,⟨(R Z2024 u119 119),Z6138,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u116 Z3092 116),(R Z6916 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z531,Z4893,(R (R (R Z7849 u58 58) u119 119) u123 123),Z531⟩,⟨(R u32 Z1420 32),Z5534,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2236 u123 123),Z6324,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3331,Z7069,Z3331,Z3331⟩⟩,⟨⟨(R Z720 u74 74),Z5057,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1582 32),Z5728,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z6576,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3617,(R Z7230 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z173,Z3877,(R Z7464 u119 119),Z173⟩,⟨Z1044,Z5188,Z1044,Z1044⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5996,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),(R Z6799 u18 18),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4796,(R Z7616 u123 123),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z5353,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R (R Z6180 u18 18) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3153 u121 121),(R (R Z6955 u18 18) u119 119),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z565,Z4921,Z565,Z565⟩,⟨Z1466,Z5562,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R Z6372 u18 18),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3397,Z7099,Z3397,Z3397⟩⟩,⟨⟨Z765,Z5077,Z765,Z765⟩,⟨(R u32 Z1638 32),Z5766,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2406 48),(R Z6619 u58 58),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3663,(R (R (R Z7290 u58 58) u74 74) u123 123),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z191,Z4732,(R Z7503 u18 18),Z191⟩,⟨(R Z1094 u81 81),Z5225,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u34 Z1931 34),Z6044,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2796,(R Z6825 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z351,Z4828,(R Z7664 u58 58),Z351⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5393,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2110,Z6234,Z2110,Z2110⟩,⟨Z3211,(R Z6980 u123 123),Z3211,Z3211⟩⟩,⟨⟨Z622,Z4950,Z622,Z622⟩,⟨(R u89 Z1509 89),Z5585,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2313,Z6416,Z2313,Z2313⟩,⟨Z3449,(R (R Z7167 u58 58) u119 119),Z3449,Z3449⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5109,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5823,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),(R (R Z6692 u58 58) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3715,Z7323,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3829,(R Z7396 u58 58),(R u34 (R u1 Z42 1) 34)⟩,⟨Z980,Z5144,Z980,Z980⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5858,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z6727 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z269 u5 5),Z4758,(R (R Z7550 u18 18) u123 123),(R Z269 u5 5)⟩,⟨Z1148,Z5266,Z1148,Z1148⟩,⟨Z1993,Z6106,Z1993,Z1993⟩,⟨(R Z2998 u114 114),Z6893,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z472,Z4875,(R Z7793 u119 119),Z472⟩,⟨(R Z1383 u25 25),Z5473,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2203,Z6290,Z2203,Z2203⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7045 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z678,Z5024,Z678,Z678⟩,⟨(R u96 Z1557 96),Z5695,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2344,Z6468,Z2344,Z2344⟩,⟨Z3521,(R (R (R Z7212 u18 18) u58 58) u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R Z7421 u123 123),Z139⟩,⟨(R u116 Z1022 116),Z5166,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u34 Z1822 34),Z5958,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 Z2671 116),(R Z6765 u18 18),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z293,Z4778,Z7598,Z293⟩,⟨Z1195,Z5305,Z1195,Z1195⟩,⟨(R Z2028 u119 119),(R Z6154 u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3105,(R Z6929 u58 58),Z3105,Z3105⟩⟩,⟨⟨Z545,Z4903,Z545,Z545⟩,⟨(R u32 Z1431 32),Z5540,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2240 u123 123),(R Z6340 u58 58),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3339,(R Z7079 u58 58),Z3339,Z3339⟩⟩,⟨⟨Z735,Z5062,Z735,Z735⟩,⟨(R u96 Z1602 96),Z5738,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),(R Z6591 u58 58),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3632,(R (R Z7236 u74 74) u123 123),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z179,Z3881,(R (R Z7483 u58 58) u119 119),Z179⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5194,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1905,(R Z6016 u119 119),Z1905,Z1905⟩,⟨(R u118 Z2769 118),(R Z6805 u18 18),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z333,Z4805,(R Z7629 u119 119),Z333⟩,⟨(R u32 Z1221 32),Z5361,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R Z6198 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3157 u121 121),Z6962,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z580,Z4928,Z580,Z580⟩,⟨Z1481,Z5568,Z1481,Z1481⟩,⟨(R u112 Z2279 112),(R (R Z6388 u18 18) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3424,(R Z7105 u123 123),Z3424,Z3424⟩⟩,⟨⟨Z771,Z5082,Z771,Z771⟩,⟨(R u96 Z1643 96),Z5784,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),Z6626,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3670,Z7299,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4739,(R (R Z7509 u18 18) u58 58),(R u65 Z225 65)⟩,⟨(R Z1119 u54 54),Z5231,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1954,Z6054,Z1954,Z1954⟩,⟨(R (R Z2809 u51 51) u53 53),Z6848,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z356,Z4843,(R Z7670 u58 58),Z356⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5399,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6242,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3234,(R Z7005 u119 119),Z3234,Z3234⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4971,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1516,Z5624,Z1516,Z1516⟩,⟨Z2326,Z6424,Z2326,Z2326⟩,⟨Z3456,(R (R Z7174 u18 18) u74 74),Z3456,Z3456⟩⟩,⟨⟨Z926,Z5116,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5827,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2465 48),(R Z6700 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3758,(R Z7329 u58 58),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7336,(R u65 Z20 65)⟩,⟨Z936,Z5130,Z936,Z936⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5832,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2473 112),(R Z6707 u58 58),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u65 Z233 65),Z4744,(R (R Z7535 u18 18) u119 119),(R u65 Z233 65)⟩,⟨Z1127,Z5237,Z1127,Z1127⟩,⟨(R u118 Z1970 118),Z6074,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6865 u119 119),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z379,Z4854,(R (R Z7685 u58 58) u123 123),Z379⟩,⟨(R u89 Z1337 89),Z5407,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2159 u58 58),Z6260,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3259 u119 119) u123 123),(R Z7013 u58 58),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z654,Z4998,Z654,Z654⟩,⟨(R u32 Z1530 32),Z5679,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R Z6439 u58 58),Z2333,Z2333⟩,⟨Z3498,(R (R Z7188 u18 18) u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3853,(R Z7404 u18 18),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z988 u81 81),Z5149,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1800,Z5867,Z1800,Z1800⟩,⟨(R u113 Z2516 113),Z6735,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z281,Z4764,(R (R (R Z7564 u18 18) u58 58) u123 123),Z281⟩,⟨Z1161,Z5277,Z1161,Z1161⟩,⟨Z2004,(R Z6116 u18 18),Z2004,Z2004⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6905 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z481 u9 9),Z4881,(R (R Z7813 u119 119) u123 123),(R Z481 u9 9)⟩,⟨(R u89 Z1397 89),Z5513,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2217,Z6302,Z2217,Z2217⟩,⟨Z3322,Z7056,Z3322,Z3322⟩⟩,⟨⟨Z694,Z5037,Z694,Z694⟩,⟨(R u32 Z1575 32),Z5706,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z6486 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3531,(R Z7219 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z159,Z3870,(R Z7430 u119 119),Z159⟩,⟨(R u116 Z1028 116),Z5174,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1854 116),Z5968,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6785,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z298,Z4783,Z7605,Z298⟩,⟨(R Z1200 u119 119),Z5328,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u48 Z2038 48),(R Z6164 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6942 u119 119),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z557,Z4912,Z557,Z557⟩,⟨(R u96 Z1446 96),Z5550,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R Z6350 u18 18),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3375,(R Z7088 u18 18),Z3375,Z3375⟩⟩,⟨⟨Z742,Z5067,Z742,Z742⟩,⟨(R u96 Z1607 96),Z5745,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z6600,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3645,(R Z7264 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z184,Z4156,(R Z7492 u18 18),Z184⟩,⟨Z1077,Z5202,Z1077,Z1077⟩,⟨Z1919,Z6026,Z1919,Z1919⟩,⟨(R u118 Z2780 118),(R Z6814 u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z343,Z4819,Z7653,Z343⟩,⟨(R u96 Z1238 96),Z5375,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R (R Z6220 u74 74) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3182 u54 54),(R Z6969 u123 123),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z612 u74 74),Z4940,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1500,Z5576,Z1500,Z1500⟩,⟨(R u112 Z2287 112),(R (R Z6395 u18 18) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3434,(R Z7142 u58 58),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5092,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5794,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R Z6643 u58 58),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3703,(R Z7311 u18 18),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3822,Z7362,(R u65 Z30 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5136,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5837,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2477 112),(R Z6714 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z244,Z4749,(R Z7539 u18 18),Z244⟩,⟨(R u118 Z1134 118),Z5254,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1980,(R Z6090 u58 58),Z1980,Z1980⟩,⟨Z2985,(R Z6882 u58 58),Z2985,Z2985⟩⟩,⟨⟨Z392,Z4862,(R Z7773 u58 58),Z392⟩,⟨Z1348,Z5417,Z1348,Z1348⟩,⟨(R (R Z2186 u74 74) u98 98),Z6268,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7031 u58 58) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z665 u73 73),Z5011,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1534 32),Z5685,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,Z6446,Z2337,Z2337⟩,⟨Z3505,(R (R Z7199 u58 58) u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3857,(R Z7410 u18 18),(R u65 Z118 65)⟩,⟨(R Z1014 u52 52),Z5155,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1812,Z5872,Z1812,Z1812⟩,⟨(R u113 Z2617 113),(R (R Z6750 u18 18) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z4769,Z7570,Z286⟩,⟨Z1175,Z5287,Z1175,Z1175⟩,⟨Z2016,Z6124,Z2016,Z2016⟩,⟨Z3052,(R (R Z6913 u74 74) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z518,Z4887,(R (R Z7828 u119 119) u123 123),Z518⟩,⟨(R Z1411 u123 123),Z5528,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2228,Z6318,Z2228,Z2228⟩,⟨Z3326,(R Z7066 u123 123),Z3326,Z3326⟩⟩,⟨⟨Z707,Z5052,Z707,Z707⟩,⟨(R u32 Z1579 32),Z5724,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z6570,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3613,(R (R Z7225 u74 74) u123 123),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3874,(R Z7457 u119 119),(R Z163 u3 3)⟩,⟨(R u116 Z1034 116),Z5184,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6794 u18 18),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z309,Z4792,Z7611,Z309⟩,⟨(R u32 Z1209 32),Z5338,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),(R Z6174 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3147,(R Z6950 u18 18),Z3147,Z3147⟩⟩,⟨⟨(R Z561 u73 73),Z4917,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1456 96),Z5559,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),(R Z6366 u18 18),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3393,(R Z7094 u18 18),Z3393,Z3393⟩⟩,⟨⟨Z761,Z5071,Z761,Z761⟩,⟨(R u32 Z1632 32),Z5751,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),(R Z6616 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3658,(R (R Z7275 u58 58) u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z188,Z4676,(R (R Z7498 u18 18) u58 58),Z188⟩,⟨(R Z1090 u81 81),Z5211,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6820,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z348,Z4823,Z7659,Z348⟩,⟨(R u96 Z1245 96),Z5381,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6226 u74 74) u123 123),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z3193 118),Z6975,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z617 u74 74),Z4946,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1505 89),Z5581,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2305,Z6402,Z2305,Z2305⟩,⟨Z3445,(R Z7150 u123 123),Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5106,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5815,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),Z6650,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3710,(R (R Z7317 u18 18) u58 58),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3826,(R Z7379 u119 119),(R u1 Z37 1)⟩,⟨Z970,Z5141,Z970,Z970⟩,⟨(R (R Z1786 u33 33) u51 51),Z5852,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6719,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z263,Z4754,(R Z7545 u18 18),Z263⟩,⟨(R u118 Z1140 118),Z5263,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1988,Z6100,Z1988,Z1988⟩,⟨(R (R Z2994 u114 114) u121 121),Z6888,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z405,Z4867,(R Z7779 u58 58),Z405⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨Z2191,(R Z6284 u58 58),Z2191,Z2191⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7039 u18 18) u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z670 u73 73),Z5017,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1548 96),Z5692,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,Z6462,Z2341,Z2341⟩,⟨Z3514,(R (R Z7207 u18 18) u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7416,(R u65 Z128 65)⟩,⟨Z1018,Z5160,Z1018,Z1018⟩,⟨Z1817,(R Z5938 u119 119),Z1817,Z1817⟩,⟨(R u116 Z2662 116),(R Z6757 u74 74),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z290,Z4773,(R Z7576 u123 123),Z290⟩,⟨Z1186,Z5294,Z1186,Z1186⟩,⟨Z2025,Z6140,Z2025,Z2025⟩,⟨(R u116 Z3093 116),(R Z6918 u18 18),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4899,(R (R Z7850 u58 58) u119 119),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5536,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2237,(R Z6334 u119 119),Z2237,Z2237⟩,⟨Z3333,Z7073,Z3333,Z3333⟩⟩,⟨⟨Z721,Z5058,Z721,Z721⟩,⟨(R u96 Z1599 96),Z5730,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),(R Z6586 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3618,(R Z7231 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z174,Z3878,(R Z7465 u58 58),Z174⟩,⟨(R (R Z1063 u5 5) u17 17),Z5189,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5998,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2725 113),(R (R Z6802 u18 18) u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4797,Z7617,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z5356,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R Z6182 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3154 u121 121),(R (R Z6957 u18 18) u123 123),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z567,Z4923,Z567,Z567⟩,⟨Z1475,Z5563,Z1475,Z1475⟩,⟨(R u112 Z2273 112),(R Z6374 u18 18),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3399,Z7100,Z3399,Z3399⟩⟩,⟨⟨Z767,Z5078,Z767,Z767⟩,⟨(R u32 Z1639 32),Z5767,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2407 48),(R Z6620 u58 58),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3665,(R (R Z7291 u58 58) u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z192,Z4733,(R Z7504 u18 18),Z192⟩,⟨Z1095,Z5227,Z1095,Z1095⟩,⟨Z1933,(R Z6046 u18 18),Z1933,Z1933⟩,⟨Z2797,(R Z6826 u58 58),Z2797,Z2797⟩⟩,⟨⟨Z352,Z4830,(R Z7665 u123 123),Z352⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5395,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z6236,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3222,Z6981,Z3222,Z3222⟩⟩,⟨⟨Z628,Z4960,Z628,Z628⟩,⟨(R u89 Z1510 89),Z5586,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2314,Z6418,Z2314,Z2314⟩,⟨Z3451,(R (R Z7168 u119 119) u123 123),Z3451,Z3451⟩⟩,⟨⟨Z920,Z5111,Z920,Z920⟩,⟨(R u96 Z1656 96),Z5824,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),(R (R Z6694 u119 119) u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3716,Z7324,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3830,(R Z7398 u18 18),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z983 u81 81),Z5145,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5859,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6728 u58 58),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z270 u5 5),Z4760,(R Z7551 u18 18),(R Z270 u5 5)⟩,⟨Z1149,Z5267,Z1149,Z1149⟩,⟨Z1996,Z6108,Z1996,Z1996⟩,⟨Z3005,(R Z6897 u119 119),Z3005,Z3005⟩⟩,⟨⟨Z475,Z4876,(R (R Z7794 u58 58) u123 123),Z475⟩,⟨Z1385,Z5483,Z1385,Z1385⟩,⟨Z2204,(R Z6294 u18 18),Z2204,Z2204⟩,⟨Z3317,(R (R Z7049 u74 74) u119 119),Z3317,Z3317⟩⟩,⟨⟨Z679,Z5028,Z679,Z679⟩,⟨(R u96 Z1558 96),Z5696,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2345,(R Z6478 u119 119),Z2345,Z2345⟩,⟨Z3522,(R (R (R Z7213 u18 18) u74 74) u123 123),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7422,Z141⟩,⟨Z1023,Z5167,Z1023,Z1023⟩,⟨(R Z1843 u52 52),Z5960,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2672 116),(R Z6775 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z294,Z4779,(R Z7601 u119 119),Z294⟩,⟨(R Z1196 u119 119),Z5306,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R Z2029 u119 119),(R Z6156 u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3108,(R Z6932 u18 18),Z3108,Z3108⟩⟩,⟨⟨Z547,Z4904,Z547,Z547⟩,⟨(R u32 Z1432 32),Z5541,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2241 u123 123),(R Z6342 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3341,(R Z7082 u18 18),Z3341,Z3341⟩⟩,⟨⟨Z737,Z5063,Z737,Z737⟩,⟨(R u96 Z1603 96),Z5741,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),(R Z6592 u58 58),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3639,(R Z7237 u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z180,Z3882,(R (R Z7484 u119 119) u123 123),Z180⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5196,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1906,(R Z6018 u58 58),Z1906,Z1906⟩,⟨(R u118 Z2770 118),Z6806,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z335,Z4807,(R (R Z7630 u58 58) u123 123),Z335⟩,⟨(R u96 Z1229 96),Z5362,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6200 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3158,Z6963,Z3158,Z3158⟩⟩,⟨⟨Z588,Z4929,Z588,Z588⟩,⟨Z1486,Z5570,Z1486,Z1486⟩,⟨(R u112 Z2280 112),(R (R Z6390 u18 18) u58 58),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3427,Z7106,Z3427,Z3427⟩⟩,⟨⟨Z773,Z5083,Z773,Z773⟩,⟨(R u96 Z1644 96),Z5785,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6628,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3672,(R Z7303 u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4740,(R (R Z7510 u18 18) u123 123),(R u65 Z226 65)⟩,⟨(R (R Z1121 u18 18) u54 54),Z5232,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u118 Z1958 118),Z6056,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6852 u119 119),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z359,Z4847,(R Z7671 u123 123),Z359⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨Z3235,(R Z7006 u58 58),Z3235,Z3235⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4975,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5649,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,(R Z6434 u119 119),Z2327,Z2327⟩,⟨Z3460,(R Z7179 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5117,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5828,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2468 48),(R (R Z6702 u58 58) u123 123),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3759,(R Z7330 u123 123),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R Z7339 u119 119),(R u65 Z23 65)⟩,⟨Z941,Z5131,Z941,Z941⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5833,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2474 112),(R Z6708 u58 58),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u65 Z237 65),Z4745,(R (R Z7536 u18 18) u58 58),(R u65 Z237 65)⟩,⟨(R u118 Z1128 118),Z5239,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1972 u98 98),Z6076,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z6866 u58 58),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z380,Z4859,(R Z7686 u58 58),Z380⟩,⟨(R u89 Z1338 89),Z5413,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2165,Z6262,Z2165,Z2165⟩,⟨(R Z3260 u123 123),(R Z7014 u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z659,Z5001,Z659,Z659⟩,⟨(R u32 Z1531 32),Z5681,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,(R Z6440 u58 58),Z2334,Z2334⟩,⟨Z3500,(R Z7189 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R (R Z7407 u18 18) u119 119),(R u65 Z115 65)⟩,⟨Z989,Z5150,Z989,Z989⟩,⟨Z1801,Z5868,Z1801,Z1801⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z6739,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨Z283,Z4766,(R (R Z7565 u18 18) u58 58),Z283⟩,⟨Z1164,Z5280,Z1164,Z1164⟩,⟨Z2007,Z6118,Z2007,Z2007⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6908 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z483 u9 9),Z4882,(R (R Z7815 u58 58) u123 123),(R Z483 u9 9)⟩,⟨(R u89 Z1398 89),Z5520,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2219,Z6304,Z2219,Z2219⟩,⟨Z3323,Z7060,Z3323,Z3323⟩⟩,⟨⟨Z695,Z5043,Z695,Z695⟩,⟨(R u32 Z1576 32),Z5707,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R Z6488 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3564,(R Z7220 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z160,Z3871,(R Z7431 u58 58),Z160⟩,⟨Z1029,Z5177,Z1029,Z1029⟩,⟨(R u116 Z1863 116),Z5970,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6789 u119 119),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z299,Z4786,(R Z7608 u119 119),Z299⟩,⟨Z1201,Z5330,Z1201,Z1201⟩,⟨(R u48 Z2039 48),Z6166,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6943 u58 58),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z558,Z4914,Z558,Z558⟩,⟨(R u96 Z1450 96),Z5551,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),(R Z6352 u18 18),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3384,(R (R Z7091 u18 18) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z747,Z5068,Z747,Z747⟩,⟨(R u96 Z1608 96),Z5746,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),Z6602,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3647,(R (R Z7268 u74 74) u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z185,Z4392,(R Z7493 u18 18),Z185⟩,⟨Z1082,Z5203,Z1082,Z1082⟩,⟨Z1920,Z6030,Z1920,Z1920⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6815 u58 58),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z344,Z4820,(R Z7656 u119 119),Z344⟩,⟨(R u96 Z1241 96),Z5376,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R (R Z6221 u58 58) u74 74),Z2083,Z2083⟩,⟨(R (R Z3184 u54 54) u58 58),Z6970,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R Z613 u74 74),Z4941,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1502,Z5577,Z1502,Z1502⟩,⟨Z2292,(R (R Z6396 u18 18) u123 123),Z2292,Z2292⟩,⟨Z3437,(R Z7143 u123 123),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5097,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5795,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R Z6644 u58 58),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3704,(R Z7312 u18 18),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3823,(R Z7366 u119 119),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5137,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5846,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2478 112),Z6716,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z247,Z4750,(R (R Z7542 u18 18) u119 119),Z247⟩,⟨(R u118 Z1137 118),Z5259,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1983,(R Z6092 u58 58),Z1983,Z1983⟩,⟨Z2988,(R Z6884 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z401,Z4863,(R Z7774 u123 123),Z401⟩,⟨Z1351,Z5422,Z1351,Z1351⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6278 u119 119),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7032 u119 119) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z666 u73 73),Z5014,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1535 32),Z5686,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,Z6448,Z2338,Z2338⟩,⟨Z3506,(R (R Z7202 u18 18) u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,Z7411,(R u65 Z125 65)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5156,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1813,Z5883,Z1813,Z1813⟩,⟨(R u116 Z2659 116),(R Z6751 u74 74),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z287,Z4770,Z7571,Z287⟩,⟨Z1177,Z5288,Z1177,Z1177⟩,⟨Z2018,Z6134,Z2018,Z2018⟩,⟨(R (R Z3074 u52 52) u58 58),(R (R Z6914 u58 58) u74 74),(R (R Z3074 u52 52) u58 58),(R (R Z3074 u52 52) u58 58)⟩⟩,⟨⟨Z519,Z4888,(R (R Z7830 u58 58) u123 123),Z519⟩,⟨(R u32 Z1418 32),Z5529,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2230,Z6320,Z2230,Z2230⟩,⟨Z3327,Z7067,Z3327,Z3327⟩⟩,⟨⟨(R Z718 u74 74),Z5053,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1580 32),Z5726,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z6572,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3615,(R Z7226 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3875,(R Z7458 u58 58),(R Z164 u3 3)⟩,⟨Z1036,Z5185,Z1036,Z1036⟩,⟨(R (R Z1893 u5 5) u33 33),Z5982,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6797 u18 18),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z310,Z4793,(R Z7614 u119 119),Z310⟩,⟨(R u32 Z1210 32),Z5339,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),(R Z6176 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3151,(R Z6951 u18 18),Z3151,Z3151⟩⟩,⟨⟨(R Z562 u73 73),Z4919,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1457 96),Z5560,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),(R Z6368 u18 18),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3394,Z7095,Z3394,Z3394⟩⟩,⟨⟨Z762,Z5072,Z762,Z762⟩,⟨(R u32 Z1633 32),Z5752,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),(R Z6617 u58 58),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3660,(R (R (R Z7287 u58 58) u74 74) u119 119),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z189,Z4708,(R (R Z7499 u18 18) u123 123),Z189⟩,⟨(R Z1091 u81 81),Z5213,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u34 Z1925 34),Z6040,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6821,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z349,Z4824,Z7660,Z349⟩,⟨(R u96 Z1247 96),Z5390,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6230 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z3202 118),(R Z6978 u119 119),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z618,Z4947,Z618,Z618⟩,⟨Z1507,Z5582,Z1507,Z1507⟩,⟨Z2311,Z6404,Z2311,Z2311⟩,⟨Z3446,Z7151,Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5107,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5816,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z6652,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3712,(R (R Z7318 u18 18) u123 123),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3827,(R (R Z7392 u58 58) u119 119),(R u34 (R u1 Z39 1) 34)⟩,⟨Z971,Z5142,Z971,Z971⟩,⟨(R (R Z1787 u3 3) u33 33),Z5855,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2482 112),Z6722,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z267,Z4755,(R (R Z7548 u18 18) u119 119),Z267⟩,⟨(R u118 Z1141 118),Z5264,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1989,(R Z6102 u74 74),Z1989,Z1989⟩,⟨(R (R Z2996 u114 114) u121 121),Z6889,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z470,Z4868,(R (R Z7791 u58 58) u119 119),Z470⟩,⟨Z1380,Z5464,Z1380,Z1380⟩,⟨Z2198,(R Z6286 u123 123),Z2198,Z2198⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7040 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z671,Z5019,Z671,Z671⟩,⟨(R u96 Z1549 96),Z5693,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,Z6464,Z2342,Z2342⟩,⟨Z3515,(R (R Z7208 u18 18) u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R Z7419 u119 119),(R u65 Z129 65)⟩,⟨(R u116 Z1019 116),Z5164,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨(R u116 Z2663 116),(R (R Z6761 u58 58) u74 74),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z291,Z4774,Z7577,Z291⟩,⟨Z1188,Z5303,Z1188,Z1188⟩,⟨(R Z2026 u119 119),Z6142,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3094,Z6923,Z3094,Z3094⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4900,(R (R Z7852 u58 58) u123 123),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5537,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2238 u123 123),(R Z6336 u119 119),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3335,Z7074,Z3335,Z3335⟩⟩,⟨⟨(R Z723 u74 74),Z5059,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1600 96),Z5731,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),(R Z6588 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3619,(R (R Z7234 u74 74) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z177,Z3879,(R Z7466 u123 123),Z177⟩,⟨(R (R Z1064 u17 17) u53 53),Z5191,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1899,Z6002,Z1899,Z1899⟩,⟨(R u113 Z2726 113),(R (R Z6803 u18 18) u58 58),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z330,Z4799,(R (R Z7627 u58 58) u119 119),Z330⟩,⟨(R u32 Z1218 32),Z5357,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z6186 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3155,(R Z6958 u18 18),Z3155,Z3155⟩⟩,⟨⟨Z568,Z4926,Z568,Z568⟩,⟨Z1476,Z5564,Z1476,Z1476⟩,⟨(R u112 Z2274 112),(R Z6376 u18 18),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3412,(R Z7103 u119 119),Z3412,Z3412⟩⟩,⟨⟨Z768,Z5080,Z768,Z768⟩,⟨(R u32 Z1640 32),Z5770,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2408 48),(R Z6622 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3666,(R (R Z7292 u74 74) u123 123),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z193,Z4734,(R Z7505 u18 18),Z193⟩,⟨Z1098,Z5229,Z1098,Z1098⟩,⟨(R Z1948 u54 54),(R Z6048 u18 18),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2807,(R Z6827 u123 123),Z2807,Z2807⟩⟩,⟨⟨Z353,Z4837,Z7666,Z353⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5396,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6238 u18 18),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3223,Z7001,Z3223,Z3223⟩⟩,⟨⟨Z634,Z4965,Z634,Z634⟩,⟨(R u89 Z1511 89),Z5603,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2315,Z6420,Z2315,Z2315⟩,⟨Z3452,(R (R Z7170 u58 58) u123 123),Z3452,Z3452⟩⟩,⟨⟨Z921,Z5113,Z921,Z921⟩,⟨(R u96 Z1657 96),Z5825,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2460 48),(R (R Z6696 u119 119) u123 123),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3738,Z7325,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3831,(R Z7399 u18 18),(R u65 Z62 65)⟩,⟨(R Z984 u81 81),Z5146,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1796,Z5862,Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R Z6729 u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z272 u5 5),Z4761,(R (R (R Z7561 u18 18) u58 58) u119 119),(R Z272 u5 5)⟩,⟨Z1154,Z5269,Z1154,Z1154⟩,⟨Z1997,Z6110,Z1997,Z1997⟩,⟨Z3006,(R Z6898 u58 58),Z3006,Z3006⟩⟩,⟨⟨Z477,Z4877,(R Z7795 u58 58),Z477⟩,⟨(R u89 Z1388 89),Z5505,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2205,(R Z6296 u18 18),Z2205,Z2205⟩,⟨Z3319,(R (R Z7050 u58 58) u74 74),Z3319,Z3319⟩⟩,⟨⟨Z680,Z5030,Z680,Z680⟩,⟨(R u96 Z1559 96),Z5701,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2346,(R Z6480 u119 119),Z2346,Z2346⟩,⟨Z3524,(R (R Z7214 u18 18) u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z153,Z3867,Z7425,Z153⟩,⟨(R u116 Z1024 116),Z5168,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1850 116),(R Z5962 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2673 116),(R Z6779 u18 18),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z295,Z4780,(R Z7602 u58 58),Z295⟩,⟨(R Z1197 u119 119),Z5308,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2030,(R Z6158 u58 58),Z2030,Z2030⟩,⟨Z3109,Z6933,Z3109,Z3109⟩⟩,⟨⟨Z548,Z4905,Z548,Z548⟩,⟨(R u96 Z1440 96),Z5543,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R Z6344 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3351,(R Z7083 u18 18),Z3351,Z3351⟩⟩,⟨⟨Z738,Z5064,Z738,Z738⟩,⟨(R u96 Z1604 96),Z5742,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),(R Z6594 u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3641,(R Z7257 u74 74),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z181,Z3884,(R (R Z7486 u58 58) u123 123),Z181⟩,⟨Z1070,Z5198,Z1070,Z1070⟩,⟨Z1907,(R Z6020 u58 58),Z1907,Z1907⟩,⟨(R u118 Z2774 118),Z6809,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z336,Z4816,(R Z7631 u58 58),Z336⟩,⟨(R u96 Z1232 96),Z5363,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R Z6202 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3179 u54 54) u58 58),Z6964,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z590,Z4931,Z590,Z590⟩,⟨(R u89 Z1497 89),Z5573,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2281 112),(R (R Z6392 u18 18) u58 58),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3428,Z7110,Z3428,Z3428⟩⟩,⟨⟨Z774,Z5086,Z774,Z774⟩,⟨(R u96 Z1645 96),Z5788,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R Z6640 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3680,(R Z7304 u58 58),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4741,(R Z7511 u18 18),(R u65 Z227 65)⟩,⟨Z1122,Z5233,Z1122,Z1122⟩,⟨Z1959,Z6066,Z1959,Z1959⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6853 u58 58),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z366,Z4848,Z7672,Z366⟩,⟨(R (R (R Z1329 u18 18) u25 25) u58 58),Z5402,(R (R (R Z1329 u18 18) u25 25) u58 58),(R (R (R Z1329 u18 18) u25 25) u58 58)⟩,⟨(R u34 Z2138 34),Z6246,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3236,(R Z7007 u123 123),Z3236,Z3236⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4978,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5652,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2328,(R Z6436 u119 119),Z2328,Z2328⟩,⟨Z3462,(R Z7181 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5122,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5829,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2469 48),(R (R Z6704 u58 58) u123 123),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3760,Z7331,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37251 ok37251)
