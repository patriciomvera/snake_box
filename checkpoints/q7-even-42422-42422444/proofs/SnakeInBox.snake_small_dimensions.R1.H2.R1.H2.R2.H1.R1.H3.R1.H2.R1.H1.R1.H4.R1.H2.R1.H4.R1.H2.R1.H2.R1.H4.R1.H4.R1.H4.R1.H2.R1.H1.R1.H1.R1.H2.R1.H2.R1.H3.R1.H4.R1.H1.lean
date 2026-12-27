import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s33618 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162451) (lf 909817289648668686) (lf 90117)) (node (lf 133053390700723) (lf 8855256894083166552088) (lf 1126030756914511940) (lf 133053390700723)) (node (lf 14564368595) (lf 8043600166933097791534) (lf 14564368595) (lf 14564368595)) (node (lf 16846348531) (lf 90170758561828) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849055752) (lf 3277179) (lf 1071946878649925654) (lf 82209907429036952849055752)) (node (lf 4228341787) (lf 9297915703657241051164) (lf 4228341787) (lf 4228341787)) (node (lf 122610245066955) (lf 7896134305132256542774) (lf 122610245066955) (lf 122610245066955)) (node (lf 113643749955258445145505848) (lf 1157559260223012968) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939724) (lf 5756068777307456864272) (lf 9076599809669085937690) (lf 8117414157133615939724)) (node (lf 499761) (lf 7379481342685233922078) (lf 499761) (lf 499761)) (node (lf 106390194915959185433296928) (lf 8855401042256591503444) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1056881) (lf 1071946878649925640) (lf 1056881) (lf 1056881))) (node (node (lf 3154485259) (lf 6420169582758764707864) (lf 1107983372787269670) (lf 3154485259)) (node (lf 42336231399437) (lf 8043591156435308150824) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 10804707342) (lf 16846282987) (lf 16846282987)) (node (lf 3178789) (lf 7453223273088327909388) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 97861098684430) (lf 40134926082057)) (node (lf 12685058213) (lf 8043681219631762702360) (lf 9076843034835289964626) (lf 12685058213)) (node (lf 16577667287) (lf 8043681231726390607918) (lf 16577667287) (lf 16577667287)) (node (lf 139104664576181) (lf 111061479538726) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447000599) (lf 711647910458277904) (lf 1044932977064558614) (lf 47832447000599)) (node (lf 9224227824150620029082) (lf 9371765730346996776988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869901) (lf 7822320309438543102010) (lf 6241869901) (lf 6241869901)) (node (lf 1702428837122097210) (lf 801717702841434120) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 999903581619609754) (lf 6715326490739862650896) (lf 9076743924857162055706) (lf 999903581619609754)) (node (lf 2105529) (lf 7527109338470707314718) (lf 2105529) (lf 2105529)) (node (lf 2900034) (lf 9372081028500401651824) (lf 2900034) (lf 2900034)) (node (lf 3350935) (lf 1071954575231434760) (lf 3350935) (lf 3350935))) (node (node (lf 11611185293) (lf 7600770210677578252312) (lf 1071972167417741350) (lf 11611185293)) (node (lf 14027448523) (lf 7896107275837910876200) (lf 14027448523) (lf 14027448523)) (node (lf 16980418733) (lf 127554154201102) (lf 16980418733) (lf 16980418733)) (node (lf 3260715) (lf 8781451896792614846476) (lf 3260715) (lf 3260715)))) (node (node (node (lf 42333143965709) (lf 3342697) (lf 1044946171204288526) (lf 42333143965709)) (node (lf 135802102669491) (lf 9298113859841822457880) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901657) (lf 9298113871936450363438) (lf 8120901657) (lf 8120901657)) (node (lf 66528440148023) (lf 1071954578654478386) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029725442059) (lf 963857187447791646) (lf 1044950569250865174) (lf 50029725442059)) (node (lf 12685107373) (lf 9371864809538799108124) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 9298276008120105762874) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 127550328258568) (lf 2072701) (lf 2072701))) (node (node (lf 1315079681447624741) (lf 7379481334988652527632) (lf 7748434241857140441124) (lf 1315079681447624741)) (node (lf 1695945) (lf 7600977379558972555294) (lf 1695945) (lf 1695945)) (node (lf 1908967) (lf 141302814277640) (lf 1908967) (lf 1908967)) (node (lf 3293455) (lf 1108000964973576200) (lf 3293455) (lf 3293455))) (node (node (lf 15973466287) (lf 8043537104443686584344) (lf 8781560004074392862770) (lf 15973466287)) (node (lf 7583965201) (lf 8043744278822639026216) (lf 7583965201) (lf 7583965201)) (node (lf 1648386740299874350) (lf 141301337702422) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3359035) (lf 8781596011980690964492) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112161730035853) (lf 3162487) (lf 1108019656671526926) (lf 112161730035853)) (node (lf 8120639513) (lf 7379409283991684235292) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195859) (lf 9371765743541136310324) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204310421687) (lf 141303619682372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 119859250954395) (lf 1144009971319988270) (lf 9076536759274302636058) (lf 119859250954395)) (node (lf 8523341871) (lf 6641584558137745408030) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 9372062992111659581512) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711701987074490430) (lf 137447140933640) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1384489) (lf 7822320286348798918672) (lf 9224281854147646013476) (lf 1384489)) (node (lf 127557846040777) (lf 8043555127638289121320) (lf 127557846040777) (lf 127557846040777)) (node (lf 132506789388489) (lf 141296639967244) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490073) (lf 738667307118805004) (lf 3490073) (lf 3490073))) (node (node (lf 11879653521) (lf 7895990173451506008088) (lf 945866977925742660) (lf 11879653521)) (node (lf 1522266157846519874) (lf 8043618180232095678508) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9372022478413690945710) (lf 88521021358106) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3424585) (lf 135247849242638) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 872488965) (lf 3293523) (lf 1098968476816801806) (lf 872488965)) (node (lf 64325524299813) (lf 7379535382582227583000) (lf 9002956974950468698186) (lf 64325524299813)) (node (lf 16443449557) (lf 9371765740242601426990) (lf 16443449557) (lf 16443449557)) (node (lf 16846315699) (lf 1157552658589745188) (lf 16846315699) (lf 16846315699))) (node (node (lf 936845490254913676) (lf 3391869) (lf 97859890626582) (lf 936845490254913676)) (node (lf 8254873651) (lf 8043555121041219354652) (lf 8254873651) (lf 8254873651)) (node (lf 122610245001371) (lf 8855392018564662329398) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775456473) (lf 1108016361022341230) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52228882915351) (lf 7600743184681767469072) (lf 1044919782925172762) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 9371729702649489375262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 9298239993616737894484) (lf 2105567) (lf 2105567)) (node (lf 2105585) (lf 97859890626568) (lf 2105585) (lf 2105585))) (node (node (lf 163831125229612) (lf 7526974227183351070744) (lf 127550328700966) (lf 163831125229612)) (node (lf 14027432139) (lf 7896026211044618059816) (lf 14027432139) (lf 14027432139)) (node (lf 16175161549) (lf 141298250317838) (lf 16175161549) (lf 16175161549)) (node (lf 3309861) (lf 9002749775282748817420) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1812045835) (lf 3514795) (lf 1071954575231434766) (lf 1812045835)) (node (lf 1499191) (lf 9371846792941266337816) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 9371846805035894243374) (lf 16577716439) (lf 16577716439)) (node (lf 136905641205973) (lf 141301337702438) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1252047979033067543) (lf 963849490866397200) (lf 115454224400406) (lf 1252047979033067543)) (node (lf 1548349) (lf 8043618171436002656284) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 8043699252721969889338) (lf 8389369941) (lf 8389369941)) (node (lf 139105067229371) (lf 1044912086343319560) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 270365) (lf 8043492064049366286352) (lf 9224416956638909235226) (lf 270365)) (node (lf 9445588753034933305504) (lf 8855274911780210950174) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925351) (lf 141302814277665) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 111055641018376) (lf 3514795) (lf 3514795))) (node (node (lf 3288719399) (lf 8855148807692109463576) (lf 1071984262045827110) (lf 3288719399)) (node (lf 16040714443) (lf 9298059825442386935848) (lf 16040714443) (lf 16040714443)) (node (lf 1135039063198040236) (lf 134151224066062) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3440941) (lf 909804095509397516) (lf 3440941) (lf 3440941)))) (node (node (node (lf 42334217805837) (lf 3309935) (lf 1126010965704917006) (lf 42334217805837)) (node (lf 135252279746738) (lf 9371909843336049639448) (lf 135252279746738) (lf 135252279746738)) (node (lf 14564384921) (lf 9371909855430677545006) (lf 14564384921) (lf 14564384921)) (node (lf 1684412239320891446) (lf 1125997774183022642) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50031738740763) (lf 1080956277062393896) (lf 1108016358136594454) (lf 50031738740763)) (node (lf 12685058205) (lf 8855392004271011168284) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 8855365006862502707272) (lf 6376087639) (lf 6376087639)) (node (lf 114852675792889672658288700) (lf 137447140868104) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413531813) (lf 9371729694952907980816) (lf 9076599815166644076580) (lf 99517413531813)) (node (lf 15503909071) (lf 7896161313535881281566) (lf 15503909071) (lf 15503909071)) (node (lf 1908841) (lf 141303753916424) (lf 1908841) (lf 1908841)) (node (lf 3440913) (lf 76967290454028) (lf 3440913) (lf 3440913))) (node (node (lf 3288703017) (lf 9371702677753190219800) (lf 8560235103986494619698) (lf 3288703017)) (node (lf 14027448465) (lf 9150666016837537234984) (lf 14027448465) (lf 14027448465)) (node (lf 132507192058031) (lf 141303216979990) (lf 132507192058031) (lf 132507192058031)) (node (lf 3408193) (lf 9224470992137856385036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 43433863553039) (lf 3277175) (lf 801725399422943254) (lf 43433863553039)) (node (lf 16711622839) (lf 8043492070646436053020) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 8043681235024925491252) (lf 67626072694859) (lf 67626072694859)) (node (lf 135805189939383) (lf 1044946175029739594) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 51129237069837) (lf 1144016568389754938) (lf 909811792090546202) (lf 51129237069837)) (node (lf 12819325087) (lf 7527028273677414498334) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 9371927886321861476428) (lf 14967038111) (lf 14967038111)) (node (lf 140204578824415) (lf 84666958954504) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 57727112241161) (lf 7600977371862391160848) (lf 9224317882944665042980) (lf 57727112241161)) (node (lf 12175202411205714526218) (lf 7600842277067709333544) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136905372803241) (lf 1044923633632083980) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277083) (lf 1098955282677153804) (lf 3277083) (lf 3277083))) (node (node (lf 32439284441139) (lf 9371729699350954491928) (lf 1107996566926999620) (lf 32439284441139)) (node (lf 133605361377491) (lf 8855364991469339918380) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991730552880) (lf 945844442769276954) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3244363) (lf 801725399422943246) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 4630618117) (lf 3424597) (lf 4563714062) (lf 4630618117)) (node (lf 101716973740197) (lf 7896044216647034552344) (lf 9003056054142271029322) (lf 101716973740197)) (node (lf 52232641470487) (lf 8855274920576303972398) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727597867093) (lf 1157560355171254308) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295670941) (lf 3506557) (lf 127550328455190) (lf 14295670941)) (node (lf 103916399648923) (lf 7379481341585722294300) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855771) (lf 9371909859828724056118) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302006923448) (lf 1157562559563251828) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 34636696838159) (lf 6198808649475800924176) (lf 1125984577425801242) (lf 34636696838159)) (node (lf 1564833) (lf 7379517371482252951582) (lf 1564833) (lf 1564833)) (node (lf 2105565) (lf 9372026971011221946454) (lf 2105565) (lf 2105565)) (node (lf 3219847) (lf 130849265991688) (lf 3219847) (lf 3219847))) (node (node (lf 1417261) (lf 6198817661073102192664) (lf 137447141310502) (lf 1417261)) (node (lf 13758980237) (lf 7379535391378320605224) (lf 13758980237) (lf 13758980237)) (node (lf 15772262573) (lf 97867339808782) (lf 15772262573) (lf 15772262573)) (node (lf 3227943) (lf 76970377658380) (lf 3227943) (lf 3227943)))) (node (node (node (lf 122891) (lf 3228003) (lf 111055641018382) (lf 122891)) (node (lf 34638307680279) (lf 7896134288639582126104) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401673) (lf 8855364992568851546158) (lf 5973401673) (lf 5973401673)) (node (lf 9298276040563618513076) (lf 141303619682342) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330573028833030774806) (lf 711654507528044572) (lf 135247849619478) (lf 10330573028833030774806)) (node (lf 8389107771) (lf 9371783744745506291740) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 9371873833230728282170) (lf 8389369885) (lf 8389369885)) (node (lf 138005018534075) (lf 1476509704) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1319069) (lf 9297915697060171284496) (lf 801730896981180452) (lf 1319069)) (node (lf 46734412161093) (lf 7527172388865490616350) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908965) (lf 88520081375240) (lf 1908965) (lf 1908965)) (node (lf 3211529) (lf 134148203773960) (lf 3211529) (lf 3211529))) (node (node (lf 4228243471) (lf 6420223625954293252120) (lf 909824986230325298) (lf 4228243471)) (node (lf 5436465225) (lf 8855364989270316662824) (lf 5436465225) (lf 5436465225)) (node (lf 1135039062795190444) (lf 88521021014038) (lf 1135039062795190444) (lf 1135039062795190444)) (node (lf 3195187) (lf 1107962482066489356) (lf 3195187) (lf 3195187)))) (node (node (node (lf 81000834017453136196747268) (lf 3441009) (lf 1108000964973576206) (lf 81000834017453136196747268)) (node (lf 3825655861) (lf 9372062965723380514840) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 9371927869829187059758) (lf 16711885001) (lf 16711885001)) (node (lf 136905775538359) (lf 115454224400417) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10404369013426366930954) (lf 837765192699297838) (lf 738675003834531866) (lf 10404369013426366930954)) (node (lf 1564735) (lf 8855419025868775440412) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 8855392028460266979400) (lf 6376054863) (lf 6376054863)) (node (lf 16980549853) (lf 97859890495496) (lf 16980549853) (lf 16980549853))) (node (node (lf 125355869667493) (lf 9371765723749927010320) (lf 1044925280483311652) (lf 125355869667493)) (node (lf 126458200178888) (lf 8855419026968287068190) (lf 126458200178888) (lf 126458200178888)) (node (lf 66527500509225) (lf 725164211797442572) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211543) (lf 801717702841450508) (lf 3211543) (lf 3211543))) (node (node (lf 7583703081) (lf 7600833261072361553944) (lf 9224317890641246437426) (lf 7583703081)) (node (lf 16174948553) (lf 9372080988917983051816) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485263) (lf 141303753916438) (lf 140203773485263) (lf 140203773485263)) (node (lf 3522881) (lf 2550317070) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9961593105863934074890) (lf 3408249) (lf 1098962979258581014) (lf 9961593105863934074890)) (node (lf 12416524441) (lf 9371657643955939688476) (lf 12416524441) (lf 12416524441)) (node (lf 104575551798932480008470554) (lf 8043618185729653817398) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9150697582724241866934) (lf 1157560357721391178) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 1144026463994478659) (lf 1098962979258679322) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 9150341752166807830558) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 8855392031758801862734) (lf 778333) (lf 778333)) (node (lf 9445881521099734106334) (lf 1071941381091704840) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128105521160357) (lf 9150566924451595370512) (lf 9076897052742051069988) (lf 128105521160357)) (node (lf 129207314784459) (lf 9150368779262130241576) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052579048063144) (lf 1098955282677243916) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391773) (lf 6567734521552385032204) (lf 3391773) (lf 3391773))) (node (node (lf 168229171806259) (lf 7896017195049270280216) (lf 1098993765584617540) (lf 168229171806259)) (node (lf 133055538446547) (lf 9372026947921477763116) (lf 133055538446547) (lf 133055538446547)) (node (lf 16175194289) (lf 1071945232335880218) (lf 16175194289) (lf 16175194289)) (node (lf 3375437) (lf 1044919782924828686) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 40133315338245) (lf 3539287) (lf 130849265991694) (lf 40133315338245)) (node (lf 12148170917) (lf 7527172385566955733016) (lf 9076897073632771997770) (lf 12148170917)) (node (lf 103367511432038939215151126) (lf 7527172397661583638574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675407239156768820) (lf 1157562554194542628) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14228553884) (lf 3473791) (lf 137447141064726) (lf 14228553884)) (node (lf 138001528610971) (lf 6862999529118679597084) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029675162) (lf 9372026953419035902006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827377979451) (lf 76967290437640) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664369572614550765582) (lf 7600761199080276983824) (lf 9002920919765170602010) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 8043600158137004769310) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 9298276025712291807322) (lf 1777825) (lf 1777825)) (node (lf 3285391) (lf 97861098684424) (lf 3285391) (lf 3285391))) (node (node (lf 11068316686594672459788) (lf 6715326495137909162008) (lf 1098989367538040870) (lf 11068316686594672459788)) (node (lf 1695823) (lf 8043618178033072422952) (lf 1695823) (lf 1695823)) (node (lf 16980517069) (lf 17247535118) (lf 16980517069) (lf 16980517069)) (node (lf 3506473) (lf 1107962482066243596) (lf 3506473) (lf 3506473)))) (node (node (node (lf 614411) (lf 3178857) (lf 134148203773966) (lf 614411)) (node (lf 65425170161703) (lf 9298086838244058185752) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901717) (lf 7896161322331974303790) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040562678857908) (lf 141299190104114) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269787) (lf 783713201077731358) (lf 1071967769371164694) (lf 1269787)) (node (lf 4094009373) (lf 8043681221830785957916) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 9298140900131284402234) (lf 14832853149) (lf 14832853149)) (node (lf 9372081034555501002938) (lf 97859890429960) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 29140078370853) (lf 8043555114444149587984) (lf 1071946878649942052) (lf 29140078370853)) (node (lf 11953868501719538221060) (lf 8043681222930297585694) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876133) (lf 88521021014024) (lf 1876133) (lf 1876133)) (node (lf 3244301) (lf 1044946171204288520) (lf 3244301) (lf 3244301))) (node (node (lf 130854635831471) (lf 7379454317788934766616) (lf 1107983372787417138) (lf 130854635831471)) (node (lf 7583965261) (lf 8043735271623384268840) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 97867339808790) (lf 62129856700463) (lf 62129856700463)) (node (lf 3326259) (lf 9002920912068589207564) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112711552966797) (lf 3539313) (lf 1126027458379579406) (lf 112711552966797)) (node (lf 3825639449) (lf 6420178592157042720796) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978131) (lf 9298276001523035996206) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775440087) (lf 141302814277700) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 120409073885339) (lf 963865983540813870) (lf 7748371185964799000602) (lf 120409073885339)) (node (lf 4228309039) (lf 9298239962830412316700) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 9150548940839411433544) (lf 6375989279) (lf 6375989279)) (node (lf 69827243728991) (lf 127550328324104) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1324087980348211239) (lf 8855274904083629555728) (lf 1125990074983940132) (lf 1324087980348211239)) (node (lf 12101532535098593320968) (lf 9372026940224896368670) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1621361843598065704) (lf 801717702841606156) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375385) (lf 1044912086343335948) (lf 3375385) (lf 3375385))) (node (node (lf 16174686383) (lf 6862972505321892069400) (lf 9076870038840868192306) (lf 16174686383)) (node (lf 50033618231379) (lf 9371729710346070769708) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372026984762366017710) (lf 1157515274522755098) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3227973) (lf 115454224023566) (lf 3227973) (lf 3227973)))) (node (node (node (lf 26939175854089) (lf 3539321) (lf 801730896981164054) (lf 26939175854089)) (node (lf 4094124059) (lf 7600815248872875294748) (lf 4094124059) (lf 4094124059)) (node (lf 121510733439131) (lf 8043681236124437119030) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440393833) (lf 1157559258746617938) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14832345243) (lf 1144030862041055299) (lf 7453286331179692605466) (lf 14832345243)) (node (lf 516157) (lf 7527046288075924013086) (lf 516157) (lf 516157)) (node (lf 761937) (lf 9298239990318203011150) (lf 761937) (lf 761937)) (node (lf 2105473) (lf 801730896981164040) (lf 2105473) (lf 2105473))) (node (node (lf 127555698237604) (lf 9372026932528314974224) (lf 909824986230177830) (lf 127555698237604)) (node (lf 128656686547147) (lf 7379508369780556333096) (lf 128656686547147) (lf 128656686547147)) (node (lf 9150666052578913616040) (lf 1107974028415385612) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522845) (lf 9224065668171392303116) (lf 3522845) (lf 3522845))) (node (node (lf 102266796671155) (lf 7600878297068635340824) (lf 1099005860212703300) (lf 102266796671155)) (node (lf 64327672045637) (lf 7379517380278345973806) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577896691) (lf 1157560354500165658) (lf 16577896691) (lf 16577896691)) (node (lf 3490125) (lf 1125984577425457166) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548869) (lf 3195219) (lf 945846087204503566) (lf 548869)) (node (lf 1482805) (lf 9150404799263056248856) (lf 1126034055449444420) (lf 1482805)) (node (lf 134705007206611) (lf 8855256906177794457646) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880275) (lf 141298250580004) (lf 16577880275) (lf 16577880275))) (node (node (lf 114359947894924) (lf 3309947) (lf 1098968476816801814) (lf 114359947894924)) (node (lf 8254906427) (lf 6862963500321660567580) (lf 8254906427) (lf 8254906427)) (node (lf 138003676356819) (lf 8855364996966898057270) (lf 138003676356819) (lf 138003676356819)) (node (lf 113643749955257345633878072) (lf 1157560359734657128) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 6862873421732043227152) (lf 9224173762259030786074) (lf 1302559)) (node (lf 466993) (lf 7600842271570151194654) (lf 466993) (lf 466993)) (node (lf 1827037) (lf 9298122900026426048596) (lf 1827037) (lf 1827037)) (node (lf 2105599) (lf 1098968476816801800) (lf 2105599) (lf 2105599))) (node (node (lf 3959791627) (lf 6715317487938654404632) (lf 1125997771565187110) (lf 3959791627)) (node (lf 12249052440094493458500) (lf 7379517376979811090472) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943819) (lf 17247158286) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 7748371178268217606156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152083120300036) (lf 3440993) (lf 909824986230177806) (lf 9740205152083120300036)) (node (lf 16443220149) (lf 8855337958876459368472) (lf 9076870056433054236754) (lf 16443220149)) (node (lf 14967038163) (lf 8855337970971087274030) (lf 14967038163) (lf 14967038163)) (node (lf 134706483601589) (lf 141300800765990) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447049751) (lf 783705504496336912) (lf 1071954575231434774) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 7379535384781250838556) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369947) (lf 7896107285733515526202) (lf 8389369947) (lf 8389369947)) (node (lf 1702429936633724986) (lf 76970377445384) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 122058542678175) (lf 6862900443329807499280) (lf 8781695098869074690074) (lf 122058542678175)) (node (lf 1450145) (lf 7600896314765679738910) (lf 1450145) (lf 1450145)) (node (lf 1892581) (lf 9372081032898448162936) (lf 1892581) (lf 1892581)) (node (lf 3416479) (lf 1098976173398310920) (lf 3416479) (lf 3416479))) (node (node (lf 12684992653) (lf 7822131139562495524888) (lf 1098993765584617510) (lf 12684992653)) (node (lf 131405666967755) (lf 8043681228427855724584) (lf 131405666967755) (lf 131405666967755)) (node (lf 15369609389) (lf 141302814277646) (lf 15369609389) (lf 15369609389)) (node (lf 3309867) (lf 9002812825677532119052) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217707533) (lf 3211631) (lf 1071967769371164686) (lf 42334217707533)) (node (lf 104465954169010) (lf 8043744270026546003992) (lf 104465954169010) (lf 104465954169010)) (node (lf 14564384981) (lf 9371900848231422787630) (lf 14564384981) (lf 14564384981)) (node (lf 69826975031351) (lf 1157555958064201778) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738724379) (lf 981871586225709086) (lf 1108000964973576214) (lf 50031738724379)) (node (lf 12685107357) (lf 8043708243428550230044) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 9372062984415078187066) (lf 14832738461) (lf 14832738461)) (node (lf 68727732084797) (lf 130849265795080) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1315075283132653572) (lf 7527055287578597376016) (lf 8560090981101837107236) (lf 1315075283132653572)) (node (lf 15503909065) (lf 8043699237328807100446) (lf 15503909065) (lf 15503909065)) (node (lf 16577847527) (lf 130852689133576) (lf 16577847527) (lf 16577847527)) (node (lf 3326223) (lf 1071984262045827080) (lf 3326223) (lf 3326223))) (node (node (lf 3288719401) (lf 8855193843688383250456) (lf 9002920932959310135346) (lf 3288719401)) (node (lf 14027448525) (lf 8855401018067335692328) (lf 14027448525) (lf 14027448525)) (node (lf 132507192090831) (lf 127554154201110) (lf 132507192090831) (lf 132507192090831)) (node (lf 3391803) (lf 9002956940865608237068) (lf 3391803) (lf 3391803)))) (node (node (node (lf 918828892453732493) (lf 3211639) (lf 1126034055449444366) (lf 918828892453732493)) (node (lf 12416639157) (lf 7526983236581629083676) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195851) (lf 8043618184630142189620) (lf 67626341195851) (lf 67626341195851)) (node (lf 135805995245751) (lf 141303753916484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119859250970779) (lf 1144014369366499382) (lf 9224110711864247484442) (lf 119859250970779)) (node (lf 8523341855) (lf 6715371534432717832222) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 9372081006510169096264) (lf 14967070879) (lf 14967070879)) (node (lf 140204578889967) (lf 738675003700232200) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 31338833174565) (lf 7896107262643771342864) (lf 8560235096289913225252) (lf 31338833174565)) (node (lf 1663051) (lf 6641611585233067819048) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 909815644810723340) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522841) (lf 801717702841516044) (lf 3522841) (lf 3522841))) (node (node (lf 16174686377) (lf 8043564126041450856472) (lf 1044946171204288580) (lf 16174686377)) (node (lf 120410953392339) (lf 7822320301741961707564) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 141297579491354) (lf 1974385) (lf 1974385)) (node (lf 3457353) (lf 137447140933646) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 2483101701) (lf 3342675) (lf 1107975676205760526) (lf 2483101701)) (node (lf 11363464596172608782372) (lf 7527109335172172431384) (lf 9076743951245441122378) (lf 11363464596172608782372)) (node (lf 1098999269854716114) (lf 7600896323561772761134) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16309182643) (lf 1157555957124677668) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147990681) (lf 3416479) (lf 4563714070) (lf 12147990681)) (node (lf 67623924949019) (lf 9297933718055750565916) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003676356763) (lf 9150539923744552026166) (lf 138003676356763) (lf 138003676356763)) (node (lf 136905641238745) (lf 1157560360137310318) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870927) (lf 7895891089861657165840) (lf 1071941381092048922) (lf 34636696870927)) (node (lf 1564861) (lf 7379508364282998194206) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 9372026969911710318676) (lf 1826977) (lf 1826977)) (node (lf 3162371) (lf 4563714056) (lf 3162371) (lf 3162371))) (node (node (lf 163830319906826) (lf 7600761203478323494936) (lf 130849266237478) (lf 163830319906826)) (node (lf 114912724082829) (lf 8043600163634562908200) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175161517) (lf 10804838414) (lf 16175161517) (lf 16175161517)) (node (lf 3326245) (lf 9076536751577721241612) (lf 3326245) (lf 3326245)))) (node (node (node (lf 106507) (lf 3539297) (lf 1098976173398310926) (lf 106507)) (node (lf 31339772796967) (lf 7600977376260437671960) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568621101266) (lf 9371864819434403758126) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905641074869) (lf 141302814277670) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047979033116695) (lf 1143993478645571600) (lf 127550328700950) (lf 1252047979033116695)) (node (lf 4094124085) (lf 8855274910680699322396) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 9371864826031473524794) (lf 6241820701) (lf 6241820701)) (node (lf 139105067032763) (lf 1098955282677071880) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270361) (lf 7379454313390888255504) (lf 9076870025646728658970) (lf 270361)) (node (lf 565315) (lf 9150422816960100646942) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 141303216980001) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 115454224400392) (lf 3547567) (lf 3547567))) (node (node (lf 61026184060967) (lf 9150296712871999160344) (lf 1099005860212703270) (lf 61026184060967)) (node (lf 16040845519) (lf 9371846801737359360040) (lf 16040845519) (lf 16040845519)) (node (lf 1080992568731861164) (lf 141303619682318) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 3457325) (lf 945832893065232396) (lf 3457325) (lf 3457325)))) (node (node (node (lf 80999653353768227677749252) (lf 3342703) (lf 1044950569250865166) (lf 80999653353768227677749252)) (node (lf 135252682408119) (lf 9298140881439586730008) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564368585) (lf 8855419035764380090414) (lf 14564368585) (lf 14564368585)) (node (lf 1684415537855774774) (lf 1157562555134066738) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50031738707979) (lf 1116985074618228776) (lf 1126030756914511894) (lf 50031738707979)) (node (lf 16980091061) (lf 8043744272225569259548) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 9150512912042392404040) (lf 6376087631) (lf 6376087631)) (node (lf 14020102025499227422780) (lf 84664140349448) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 125906229502117) (lf 6862999522521609830416) (lf 9224173767756588924964) (lf 125906229502117)) (node (lf 1761487) (lf 8043735266125826129950) (lf 1761487) (lf 1761487)) (node (lf 66528037642313) (lf 137449758998536) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 693631310173945868) (lf 3457297) (lf 3457297))) (node (node (lf 3288702993) (lf 6420241640352802766872) (lf 8781596032871411892274) (lf 3288702993)) (node (lf 14027432137) (lf 9298239969427482083368) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735759) (lf 134151224066070) (lf 140203907735759) (lf 140203907735759)) (node (lf 3440961) (lf 9224479999337111142412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 43433863667727) (lf 3309943) (lf 84666958954518) (lf 43433863667727)) (node (lf 12416622761) (lf 8855148809891132719132) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 9371864822732938641460) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372063017957968363734) (lf 1157552661139882058) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10478020867438799962124) (lf 1080973869248479299) (lf 945840589646381082) (lf 10478020867438799962124)) (node (lf 17114325179) (lf 7822176178857304195102) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 9372026965513663807564) (lf 17114587343) (lf 17114587343)) (node (lf 140204578824383) (lf 909811792090447880) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112224777) (lf 9371864802941729341456) (lf 9003056033251550101540) (lf 57727112224777)) (node (lf 12175256454401242972170) (lf 7895990182247599030312) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 132506789159081) (lf 1157552656979132428) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293467) (lf 1125976880844029964) (lf 3293467) (lf 3293467))) (node (node (lf 1378133375436881971) (lf 6715425574329711493144) (lf 1126010965704917060) (lf 1378133375436881971)) (node (lf 119861130461395) (lf 9371873825534146887724) (lf 119861130461395) (lf 119861130461395)) (node (lf 13577380161131920359472) (lf 1157540563290570778) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3260747) (lf 84666958954510) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 4630814725) (lf 3490133) (lf 111055640772622) (lf 4630814725)) (node (lf 12416622771) (lf 8043618169236979400728) (lf 9076843030437243453514) (lf 12416622771)) (node (lf 65426781003799) (lf 9150422825756193669166) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727597867061) (lf 1125990074983677985) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12080873624) (lf 3539325) (lf 130849265991702) (lf 12080873624)) (node (lf 138001394393267) (lf 7527055294175667142684) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407790235) (lf 9298140897932261146678) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854496202495295672) (lf 1126035157578367094) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52228882882575) (lf 6420169578360718196752) (lf 7748542322750639390746) (lf 52228882882575)) (node (lf 2105535) (lf 7527091324072197799966) (lf 2105535) (lf 2105535)) (node (lf 1810593) (lf 9372081014206750490710) (lf 1810593) (lf 1810593)) (node (lf 3227907) (lf 134148203528200) (lf 3227907) (lf 3227907))) (node (node (lf 3288703013) (lf 6346391613663047041048) (lf 945866977925742630) (lf 3288703013)) (node (lf 14027432077) (lf 7600896320263237877800) (lf 14027432077) (lf 14027432077)) (node (lf 16980517093) (lf 97865192325134) (lf 16980517093) (lf 16980517093)) (node (lf 3260711) (lf 909804095509151756) (lf 3260711) (lf 3260711)))) (node (node (node (lf 5033287691) (lf 3260771) (lf 115454224400398) (lf 5033287691)) (node (lf 30239992635415) (lf 8043708241229526974488) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 9150512897748741242926) (lf 8120901719) (lf 8120901719)) (node (lf 9298276040563618382004) (lf 141303753916454) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 84628054252200188107210760) (lf 837755297094647836) (lf 137447141310486) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 7600959364060951412764) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 8043735281518988918842) (lf 14832853205) (lf 14832853205)) (node (lf 138004481663163) (lf 84664140283912) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319065) (lf 6420241635954756255760) (lf 90164517191716) (lf 1319065)) (node (lf 42336097181701) (lf 7600959365160463040542) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 10804641800) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 135247849619464) (lf 3293449) (lf 3293449))) (node (node (lf 7449468943) (lf 6641584554839210524696) (lf 945853783786160178) (lf 7449468943)) (node (lf 7583965263) (lf 9150512894450206359592) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 90170758299670) (lf 1957999) (lf 1957999)) (node (lf 3227955) (lf 1125976880844406796) (lf 3227955) (lf 3227955)))) (node (node (node (lf 95118293082253) (lf 3457393) (lf 1071984262045827086) (lf 95118293082253)) (node (lf 3825655849) (lf 9372080980121890029592) (lf 3825655849) (lf 3825655849)) (node (lf 14564270233) (lf 9150666020136072118318) (lf 14564270233) (lf 14564270233)) (node (lf 140204444672231) (lf 115459526115396) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10404369013426501148682) (lf 900815587818102830) (lf 6567779565245240213530) (lf 10404369013426501148682)) (node (lf 4228341815) (lf 9150566931048665137180) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 9150539933640156676168) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345000124) (lf 4563582984) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125356406538405) (lf 7527109330774125920272) (lf 1071946878650187812) (lf 125356406538405)) (node (lf 1646665) (lf 9150566932148176764958) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098120) (lf 1157509776025010188) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3277079) (lf 76970377461772) (lf 3277079) (lf 3277079))) (node (node (lf 7583703057) (lf 7895981166252251250712) (lf 8781695112063214223410) (lf 7583703057)) (node (lf 14027399313) (lf 7527055302971760164908) (lf 14027399313) (lf 14027399313)) (node (lf 140203773452495) (lf 137449758998550) (lf 140203773452495) (lf 140203773452495)) (node (lf 3547567) (lf 97859890495502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9961593105864873598986) (lf 3424633) (lf 1107970178647539734) (lf 9961593105864873598986)) (node (lf 16711622825) (lf 6420223628153316507676) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 9371783759039157452854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372063017957162926262) (lf 1157562556744679498) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10478164998020239958028) (lf 963883575726948419) (lf 1107970178647638042) (lf 10478164998020239958028)) (node (lf 12819226783) (lf 6420241643651337650206) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 9150548944137946316878) (lf 778329) (lf 778329)) (node (lf 9445881521099733975230) (lf 1098962979258581000) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101166882300068) (lf 9298140877041540218896) (lf 9224471005331995918372) (lf 101166882300068)) (node (lf 129207314800843) (lf 9297942731852075089960) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855486620552901755048) (lf 1098966829160628236) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440925) (lf 693631312992616460) (lf 3440925) (lf 3440925))) (node (node (lf 102816619602099) (lf 6863008534118911098904) (lf 1108000964973576260) (lf 102816619602099)) (node (lf 1744981) (lf 7379508373079091216430) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 1098966830100152346) (lf 16175145169) (lf 16175145169)) (node (lf 3391821) (lf 1071941381091704846) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 22541666230281) (lf 3359067) (lf 134148203528206) (lf 22541666230281)) (node (lf 134702322573477) (lf 7600959361861928157208) (lf 9224471026222716846154) (lf 134702322573477)) (node (lf 12618104422856248672278) (lf 7600959373956556062766) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1675405039931916340) (lf 141299189956646) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 116560313417880) (lf 3506559) (lf 97861098684438) (lf 116560313417880)) (node (lf 138001260109979) (lf 8043591149838238384156) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 9298276005921082507318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727731871803) (lf 693631310173929480) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 122608365592731) (lf 8043483056850111528976) (lf 9076707896060143026202) (lf 122608365592731)) (node (lf 2105533) (lf 8855256897381701435422) (lf 2105533) (lf 2105533)) (node (lf 2105553) (lf 9372063002007264231514) (lf 2105553) (lf 2105553)) (node (lf 3293443) (lf 909824986230177800) (lf 3293443) (lf 3293443))) (node (node (lf 97318390243469) (lf 6862900447727854010392) (lf 1107996566926999590) (lf 97318390243469)) (node (lf 61028197556239) (lf 7527172394363048755240) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980517037) (lf 111061479538702) (lf 16980517037) (lf 16980517037)) (node (lf 3162411) (lf 801717704049704972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155085) (lf 3211625) (lf 135247849619470) (lf 1155085)) (node (lf 65425170161687) (lf 9371873814539030609944) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973385241) (lf 8043735274921919152174) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 1157536166854606898) (lf 2023543) (lf 2023543))) (node (node (lf 17044376608779) (lf 837756396606275614) (lf 1098989367538040854) (lf 17044376608779)) (node (lf 8389107757) (lf 8855337961075482624028) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 9371927876426256826426) (lf 14832804045) (lf 14832804045)) (node (lf 9372081034554964132026) (lf 4563517448) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 24741763391493) (lf 9371720687753653223440) (lf 1125990074983694372) (lf 24741763391493)) (node (lf 11953868503918561476612) (lf 8855337962174994251806) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443547813) (lf 90170758299656) (lf 16443547813) (lf 16443547813)) (node (lf 3293453) (lf 1107996566926999560) (lf 3293453) (lf 3293453))) (node (node (lf 15973351599) (lf 7600815246673852039192) (lf 1125997771565334578) (lf 15973351599)) (node (lf 5436448785) (lf 8855392010868080934952) (lf 5436448785) (lf 5436448785)) (node (lf 69826438094895) (lf 141299189956630) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391797) (lf 9076707888363561631756) (lf 3391797) (lf 3391797)))) (node (node (node (lf 94568470151309) (lf 3178869) (lf 1099009158747635726) (lf 94568470151309)) (node (lf 8120639541) (lf 6641539521041959993372) (lf 8120639541) (lf 8120639541)) (node (lf 51133398278171) (lf 9372062977818008420398) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775440055) (lf 130852689133636) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 102265185861787) (lf 1080959575597277230) (lf 8560027925209495666714) (lf 102265185861787)) (node (lf 4228309023) (lf 9372026939125384740892) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 9298122893429356281928) (lf 8523603999) (lf 8523603999)) (node (lf 69826975227999) (lf 130849265860616) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 161631296618535) (lf 9297996761853464100880) (lf 7748542328248197529636) (lf 161631296618535)) (node (lf 99135754527527676485861384) (lf 9372080983420424912926) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803303) (lf 801729253753634828) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408153) (lf 1098955282677088268) (lf 3408153) (lf 3408153))) (node (node (lf 11879686313) (lf 7379481339386699038744) (lf 9224443991430813040690) (lf 11879686313)) (node (lf 12470404365078758056002) (lf 9371765739143089799212) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 8855513644349823500462) (lf 88521021112346) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 127550328324110) (lf 3260741) (lf 3260741)))) (node (node (node (lf 44531361898505) (lf 3187075) (lf 90164517175318) (lf 44531361898505)) (node (lf 8254890043) (lf 7822176177757792567324) (lf 8254890043) (lf 8254890043)) (node (lf 138003542139083) (lf 9150485880549023481910) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393817) (lf 1157560358258262098) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 121506572230797) (lf 1117012562409111619) (lf 7748434236359582302234) (lf 121506572230797)) (node (lf 516153) (lf 8043555122140730982430) (lf 516153) (lf 516153)) (node (lf 729169) (lf 9372026966613175435342) (lf 729169) (lf 729169)) (node (lf 1056895) (lf 90164517175304) (lf 1056895) (lf 1056895))) (node (node (lf 127555698294953) (lf 9372080975723843518480) (lf 945853783786012710) (lf 127555698294953)) (node (lf 128657491853515) (lf 7600869298665473605672) (lf 128657491853515) (lf 128657491853515)) (node (lf 1958123) (lf 1157560353560641548) (lf 1958123) (lf 1958123)) (node (lf 3359007) (lf 738667307253137420) (lf 3359007) (lf 3359007))) (node (node (lf 1089973376620331187) (lf 7822239225953552613400) (lf 1108013059601662020) (lf 1089973376620331187)) (node (lf 12544200349672429731908) (lf 7600878309163263246382) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846332147) (lf 1125988427864424474) (lf 16846332147) (lf 16846332147)) (node (lf 3539277) (lf 90162503909390) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 548875) (lf 3227987) (lf 1044925280483049486) (lf 548875)) (node (lf 64324987412517) (lf 9297978751853001097240) (lf 1126035154961088580) (lf 64324987412517)) (node (lf 14832804051) (lf 9150404811357684154414) (lf 14832804051) (lf 14832804051)) (node (lf 16577880243) (lf 909817295487451172) (lf 16577880243) (lf 16577880243))) (node (node (lf 936845490254913676) (lf 3342715) (lf 1107975676205760534) (lf 936845490254913676)) (node (lf 67624193450011) (lf 7379472334386467536924) (lf 67624193450011) (lf 67624193450011)) (node (lf 122610245066907) (lf 9150512902146787754038) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775554793) (lf 1157562558757945448) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 17044242358287) (lf 7379382255796850196496) (lf 909811792090791962) (lf 17044242358287)) (node (lf 1056825) (lf 8043564129339985739806) (lf 1056825) (lf 1056825)) (node (lf 1827033) (lf 9371909876321398472788) (lf 1827033) (lf 1827033)) (node (lf 2105597) (lf 1107975676205760520) (lf 2105597) (lf 2105597))) (node (node (lf 3959808011) (lf 6862891440528599253016) (lf 111055641018406) (lf 3959808011)) (node (lf 12249052440094493458444) (lf 7600878305864728363048) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846250187) (lf 88521021014030) (lf 16846250187) (lf 16846250187)) (node (lf 3227941) (lf 8560027917512914272268) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083657170948) (lf 3473761) (lf 945853783786012686) (lf 9740205152083657170948)) (node (lf 16443154597) (lf 9150485864056349065240) (lf 9076870068527682142312) (lf 16443154597)) (node (lf 135804653068499) (lf 9150485876150976970798) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104933028053) (lf 115454224154657) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252030385236410391) (lf 819734301515366416) (lf 1125997771565187094) (lf 1252030385236410391)) (node (lf 1126003273486450842) (lf 7527109337371195686940) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241869853) (lf 8043681238323460374586) (lf 6241869853) (lf 6241869853)) (node (lf 140204713140467) (lf 909804095508938760) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1318945) (lf 7379409277394614468624) (lf 9003056027753991962650) (lf 1318945)) (node (lf 2105521) (lf 7896044219945569435678) (lf 2105521) (lf 2105521)) (node (lf 1925349) (lf 88520082333708) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 1107983372787269640) (lf 3449251) (lf 3449251))) (node (node (lf 846773498580074636) (lf 7895918115857467949080) (lf 1108000964973576230) (lf 846773498580074636)) (node (lf 16040730831) (lf 8855337967672552390696) (lf 16040730831) (lf 16040730831)) (node (lf 16980222125) (lf 130852689133582) (lf 16980222125) (lf 16980222125)) (node (lf 3326251) (lf 9076599801972504543244) (lf 3326251) (lf 3326251)))) (node (node (node (lf 24740957888517) (lf 3244399) (lf 1098989367538040846) (lf 24740957888517)) (node (lf 1107989974287311026) (lf 8855401009271242670104) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564384969) (lf 8855401021365870575662) (lf 14564384969) (lf 14564384969)) (node (lf 1684415537923154006) (lf 1157559256599134258) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 32437673615371) (lf 1144001175226966046) (lf 1126015363751493654) (lf 32437673615371)) (node (lf 16980091067) (lf 8855364982673246896156) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 9372080998813587701818) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025499227619420) (lf 134148203331592) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1315079681179164676) (lf 8855220860888101011472) (lf 8781451909986754379812) (lf 1315079681179164676)) (node (lf 1761481) (lf 8043708244528061857822) (lf 1761481) (lf 1761481)) (node (lf 1958119) (lf 134151224066056) (lf 1958119) (lf 1958119)) (node (lf 3375377) (lf 1099005860212703240) (lf 3375377) (lf 3375377))) (node (node (lf 3288719377) (lf 9150341748868272947224) (lf 9076707909254282559538) (lf 3288719377)) (node (lf 14027448521) (lf 9150548923247225389096) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735783) (lf 141302814277654) (lf 140203907735783) (lf 140203907735783)) (node (lf 3350935) (lf 9076743917160580661260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 25840603766799) (lf 3228023) (lf 738675003700232214) (lf 25840603766799)) (node (lf 12416639145) (lf 7600770212876601507868) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 7822320306140008218676) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310323415) (lf 137449758998596) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286173) (lf 918836583665786938) (lf 801725399423041562) (lf 1286173)) (node (lf 12819325111) (lf 6862945487022662680606) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 9371873843126332932172) (lf 14967038159) (lf 14967038159)) (node (lf 140204578889951) (lf 84664945688584) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 22542605918217) (lf 8043681215233716191248) (lf 8781596025174830497828) (lf 22542605918217)) (node (lf 50033081294923) (lf 6715398561528040243240) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108474212521) (lf 945844441829752844) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195163) (lf 76970377527308) (lf 3195163) (lf 3195163))) (node (node (lf 16174686353) (lf 9150368770466037219352) (lf 1071967769371164740) (lf 16174686353)) (node (lf 133605092925651) (lf 7896107278036934131756) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323209264) (lf 909815645750247450) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3490121) (lf 738675003700232206) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 1125990074983677966) (lf 4630585349)) (node (lf 11363716799950966136882) (lf 7600896311467144855576) (lf 9224317903835385970762) (lf 11363716799950966136882)) (node (lf 1761367) (lf 7896044228741662457902) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1098968479837356068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295474329) (lf 3441021) (lf 111055640772630) (lf 14295474329)) (node (lf 8254873627) (lf 9371720694350722990108) (lf 8254873627) (lf 8254873627)) (node (lf 138003407855819) (lf 9371900852629469298742) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360920) (lf 1157562559160598638) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 52228882915343) (lf 9297843639466133225488) (lf 1098962979258925082) (lf 52228882915343)) (node (lf 1564857) (lf 8043591150937750011934) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 9298140915524447191126) (lf 1810649) (lf 1810649)) (node (lf 3187075) (lf 111055640772616) (lf 3187075) (lf 3187075))) (node (node (lf 163831125213194) (lf 7822122132363240767512) (lf 134148203773990) (lf 163831125213194)) (node (lf 14832738507) (lf 9150404808059149271080) (lf 14832738507) (lf 14832738507)) (node (lf 16980467917) (lf 17247289358) (lf 16980467917) (lf 16980467917)) (node (lf 3162407) (lf 9224110704167666089996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033271307) (lf 3162467) (lf 1107983372787269646) (lf 5033271307)) (node (lf 31339772796951) (lf 9371864807339775852568) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 7822347324439237607470) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 130852689133606) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 783709902542848024) (lf 130849266237462) (lf 1253401)) (node (lf 4094124077) (lf 9150422815860589019164) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 8043708259921224646714) (lf 8389369933) (lf 8389369933)) (node (lf 140204578857179) (lf 1107962482066030600) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 270353) (lf 7600815242275805528080) (lf 9076897047244492931098) (lf 270353)) (node (lf 614467) (lf 9297996769550045495326) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 134151224172660) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 127550328700936) (lf 3383707) (lf 3383707))) (node (node (lf 3154436111) (lf 9297870665461944008728) (lf 1108016358136594470) (lf 3154436111)) (node (lf 1071978771065200842) (lf 9371864816135868874792) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1135039063197843628) (lf 141303753916430) (lf 1135039063197843628) (lf 1135039063197843628)) (node (lf 3506477) (lf 1044912086343778316) (lf 3506477) (lf 3506477)))) (node (node (node (lf 81000833945388945089052676) (lf 3375473) (lf 1071972167417741326) (lf 81000833945388945089052676)) (node (lf 135252682399922) (lf 9298239960631389061144) (lf 135252682399922) (lf 135252682399922)) (node (lf 16711885013) (lf 9150566940944269787182) (lf 16711885013) (lf 16711885013)) (node (lf 140204444672243) (lf 111061479538756) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10404224882845128286218) (lf 837764093187670060) (lf 1126034055449444374) (lf 10404224882845128286218)) (node (lf 12684992669) (lf 8855401011470265925660) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 9371873840927309676616) (lf 8523604059) (lf 8523604059)) (node (lf 14020102025498824769596) (lf 90162369576968) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 98967590600869) (lf 7600878292670588829712) (lf 909817289648930852) (lf 98967590600869)) (node (lf 1892559) (lf 8043744273325080887326) (lf 1892559) (lf 1892559)) (node (lf 66528037642281) (lf 88520081391628) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490065) (lf 738667307118739468) (lf 3490065) (lf 3490065))) (node (node (lf 7583703085) (lf 7379472332187444281368) (lf 9002956961756329164850) (lf 7583703085)) (node (lf 16174948557) (lf 9372026945722454507560) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 141303619682326) (lf 140203907735727) (lf 140203907735727)) (node (lf 3473729) (lf 84664140349454) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9961448981879765196810) (lf 3342711) (lf 909811792090447894) (lf 9961448981879765196810)) (node (lf 12416622745) (lf 9150296715071022415900) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 9372026952319524274228) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372063017957968363702) (lf 1157555959674814538) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478164982626875817996) (lf 1117002666804314179) (lf 1044919782924927002) (lf 10478164982626875817996)) (node (lf 12819292335) (lf 7895963155152276619294) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 9372062994310682837068) (lf 14966972575) (lf 14966972575)) (node (lf 140204578693311) (lf 945840589646282760) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 89464347826477860678582280) (lf 9371873810140984098832) (lf 9003083054849314373668) (lf 89464347826477860678582280)) (node (lf 12175256455500754599946) (lf 8043564134837543878696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835670185) (lf 1071945231396356108) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326235) (lf 6051225687487578062860) (lf 3326235) (lf 3326235))) (node (node (lf 168228903354419) (lf 7379508360984463310872) (lf 1044950569250865220) (lf 168228903354419)) (node (lf 133055269994707) (lf 7896161321232462676012) (lf 133055269994707) (lf 133055269994707)) (node (lf 16175194345) (lf 1044923634571608090) (lf 16175194345) (lf 16175194345)) (node (lf 3293515) (lf 909811792090447886) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 13745036271621) (lf 3424599) (lf 115454224154638) (lf 13745036271621)) (node (lf 103915996995749) (lf 9297996766251510611992) (lf 9076870052035007725642) (lf 103915996995749)) (node (lf 65427317907479) (lf 9297996778346138517550) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528305913909) (lf 1125990077601628196) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14228357272) (lf 3359103) (lf 134148203528214) (lf 14228357272)) (node (lf 138001394393243) (lf 7600842270470639566876) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675210) (lf 9371927874227233570870) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 1157562559697469558) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798358) (lf 6862891436130552741904) (lf 8560199061995336056858) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 7600878300367170224158) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 9150666044325327929434) (lf 1777873) (lf 1777873)) (node (lf 3252619) (lf 135247849373704) (lf 3252619) (lf 3252619))) (node (node (lf 4094009381) (lf 6420178589958019465240) (lf 1044946171204288550) (lf 4094009381)) (node (lf 14832738445) (lf 7822257249148155150376) (lf 14832738445) (lf 14832738445)) (node (lf 16175112397) (lf 141299189956622) (lf 16175112397) (lf 16175112397)) (node (lf 3309863) (lf 945832893064986636) (lf 3309863) (lf 3309863)))) (node (node (node (lf 221195) (lf 3309923) (lf 127550328700942) (lf 221195)) (node (lf 65424633258023) (lf 8855364980474223640600) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 9298086850338686091310) (lf 5973401625) (lf 5973401625)) (node (lf 9150688575524852891828) (lf 141304022384678) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10330573028833030774792) (lf 981870486714081308) (lf 945866977925742614) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 7822320292945868685340) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 8855419042361449857082) (lf 14832853197) (lf 14832853197)) (node (lf 9372081034555501134042) (lf 90162369511432) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319057) (lf 6862963493724590800912) (lf 909817289648685092) (lf 1319057)) (node (lf 46734412128261) (lf 7822320294045380313118) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 17247092744) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 137447141310472) (lf 3326217) (lf 3326217))) (node (node (lf 61026049777679) (lf 6715371531134182948888) (lf 1044932977064706098) (lf 61026049777679)) (node (lf 5436465169) (lf 9298086847040151207976) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 10804838422) (lf 69826572574799) (lf 69826572574799)) (node (lf 3277107) (lf 7748542315054057996300) (lf 3277107) (lf 3277107)))) (node (node (node (lf 112710479126669) (lf 3482023) (lf 1099005860212703246) (lf 112710479126669)) (node (lf 3825655833) (lf 6198817663272125448220) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 9298239972726016966702) (lf 16711884953) (lf 16711884953)) (node (lf 140204444672215) (lf 115457378631748) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 102815008792731) (lf 918829986596020270) (lf 738675005847797786) (lf 102815008792731)) (node (lf 4228341791) (lf 9298140883638609985564) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 9298113886230101524552) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 111055640641544) (lf 2089087) (lf 2089087))) (node (node (lf 125356406571173) (lf 7822257235954015617040) (lf 1098968476817063972) (lf 125356406571173)) (node (lf 57729259970569) (lf 9298140884738121613342) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361844068098088) (lf 738678858970333196) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293463) (lf 909804095508955148) (lf 3293463) (lf 3293463))) (node (node (lf 11879702701) (lf 6641611576436974796824) (lf 9003056040948131495986) (lf 11879702701)) (node (lf 16174948497) (lf 7600842279266732589100) (lf 16174948497) (lf 16174948497)) (node (lf 140203773255855) (lf 141304022384662) (lf 140203773255855) (lf 140203773255855)) (node (lf 3178821) (lf 4563582990) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187857) (lf 3449251) (lf 1125984577425457174) (lf 1187857)) (node (lf 16711622809) (lf 6862945485923151052828) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 7822320307239519846454) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372058511608756486326) (lf 1157552661676752978) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10537361549) (lf 1144027563506122819) (lf 1125984577425555482) (lf 10537361549)) (node (lf 17114325167) (lf 6862963501421172195358) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 9371909873022863589454) (lf 778321) (lf 778321)) (node (lf 9445881521099197104318) (lf 1125984577425457160) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1044936280432255140) (lf 9371927853336512643088) (lf 9224480012531250675748) (lf 1044936280432255140)) (node (lf 1053962173398221003) (lf 9371729708147047514152) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9150634525732254580904) (lf 1098955283550339084) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473693) (lf 7748326142271943819276) (lf 3473693) (lf 3473693))) (node (node (lf 133602945179827) (lf 7379517368183718068248) (lf 1126015363751493700) (lf 133602945179827)) (node (lf 64327135158341) (lf 7822230230848925761582) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175145137) (lf 1157559254988521498) (lf 16175145137) (lf 16175145137)) (node (lf 3440973) (lf 1098962979258581006) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 40133852274697) (lf 3318163) (lf 135247849373710) (lf 40133852274697)) (node (lf 16443154611) (lf 7822320290746845429784) (lf 9224480033421971603530) (lf 16443154611)) (node (lf 14564384979) (lf 7822320302841473335342) (lf 14564384979) (lf 14564384979)) (node (lf 1675407238955171892) (lf 10805084198) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 30238650343447) (lf 3539327) (lf 909824986230177814) (lf 30238650343447)) (node (lf 855787295844221082) (lf 6863008536317934354460) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810525) (lf 9372062982216054931510) (lf 1810525) (lf 1810525)) (node (lf 69827243499579) (lf 738667307118723080) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 104464343359642) (lf 9371648630159615164432) (lf 8560235090792355086362) (lf 104464343359642)) (node (lf 1515697) (lf 9297978755151535980574) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 9372081016405773746266) (lf 1712289) (lf 1712289)) (node (lf 3318163) (lf 945853783786012680) (lf 3318163) (lf 3318163))) (node (node (lf 11879686285) (lf 7379409281792660979736) (lf 1126010965704917030) (lf 11879686285)) (node (lf 61029271330831) (lf 7600959370658021179432) (lf 61029271330831) (lf 61029271330831)) (node (lf 16174915757) (lf 115459526115342) (lf 16174915757) (lf 16174915757)) (node (lf 3195179) (lf 7453286323483111211020) (lf 3195179) (lf 3195179)))) (node (node (node (lf 24740152582149) (lf 3260777) (lf 137447141310478) (lf 24740152582149)) (node (lf 65424633159703) (lf 7896161310237346398232) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 8855392014166615818286) (lf 8120901705) (lf 8120901705)) (node (lf 69827109511255) (lf 1157540564901183538) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 32437673631771) (lf 918821190502998046) (lf 1107996566926999574) (lf 32437673631771)) (node (lf 8389107741) (lf 9298059818845317169180) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 9298239979323086733370) (lf 16980353237) (lf 16980353237)) (node (lf 9298289549712696230074) (lf 111055640576008) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29139809902597) (lf 6715398548333900709904) (lf 801730898189238308) (lf 29139809902597)) (node (lf 14430101705) (lf 9150485867354883948574) (lf 14430101705) (lf 14430101705)) (node (lf 16040927463) (lf 10805084168) (lf 16040927463) (lf 16040927463)) (node (lf 3211535) (lf 1126010965704917000) (lf 3211535) (lf 3211535))) (node (node (lf 130854635831471) (lf 7822176175558769311768) (lf 7748542335944778924082) (lf 130854635831471)) (node (lf 7583965257) (lf 9150539916047970631720) (lf 7583965257) (lf 7583965257)) (node (lf 1648386740367253550) (lf 10805084182) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3424565) (lf 9224281840953506480140) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112160656195725) (lf 3277173) (lf 1108016358136594446) (lf 112160656195725)) (node (lf 3825541145) (lf 6715326497336932417564) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978123) (lf 9372080992216517935150) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775308983) (lf 141303216980036) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119857371906203) (lf 1116988373153112110) (lf 8781388854094412939290) (lf 119857371906203)) (node (lf 8523341879) (lf 6346436652957855711262) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 9298239987019668127816) (lf 14967070935) (lf 14967070935)) (node (lf 115457138711704186634616894) (lf 134148203397128) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 161631833489447) (lf 9371783738148436525072) (lf 8781559996377811468324) (lf 161631833489447)) (node (lf 15638077641) (lf 7379472340983537303592) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404841) (lf 801717708143345676) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424537) (lf 1107962482066046988) (lf 3424537) (lf 3424537))) (node (node (lf 11879686289) (lf 7600842268271616311320) (lf 9224471013028577312818) (lf 11879686289)) (node (lf 1522263958689046594) (lf 7379535393577343860780) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9372026984762365821102) (lf 801729254693158938) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3293509) (lf 130849265860622) (lf 3293509) (lf 3293509)))) (node (node (node (lf 82209907429036952849072140) (lf 3219847) (lf 909817289648668694) (lf 82209907429036952849072140)) (node (lf 67624059232283) (lf 7895963154052764991516) (lf 67624059232283) (lf 67624059232283)) (node (lf 121510733373595) (lf 9371846809433940754486) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440393785) (lf 1126015366369067090) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12684861581) (lf 1117024657037197379) (lf 8560090975604278968346) (lf 12684861581)) (node (lf 516145) (lf 6715398556030482104350) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 9372062995410194464846) (lf 1056857) (lf 1056857)) (node (lf 1056893) (lf 909817289648668680) (lf 1056893) (lf 1056893))) (node (node (lf 1044936280432255140) (lf 5829873772398985314328) (lf 1044932977064558630) (lf 1044936280432255140)) (node (lf 128657491869899) (lf 7822230227550390878248) (lf 128657491869899) (lf 128657491869899)) (node (lf 2056427) (lf 1125988426924900364) (lf 2056427) (lf 2056427)) (node (lf 3490079) (lf 6567779557548658819084) (lf 3490079) (lf 3490079))) (node (node (lf 133053122248883) (lf 7896026202248525037592) (lf 1126027458379579460) (lf 133053122248883)) (node (lf 12544308438262711230546) (lf 7822239238048180518958) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16443662547) (lf 1157562553523453978) (lf 16443662547) (lf 16443662547)) (node (lf 3359055) (lf 801730896981164046) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 141841429250052) (lf 3277139) (lf 1071946878649925646) (lf 141841429250052)) (node (lf 64325255864357) (lf 9371765728147973521432) (lf 8560235117180634153034) (lf 64325255864357)) (node (lf 16443416787) (lf 9297978763947629002798) (lf 16443416787) (lf 16443416787)) (node (lf 16846315731) (lf 1157540563961659428) (lf 16846315731) (lf 16846315731))) (node (node (lf 114361021759633) (lf 3375485) (lf 1125990074983677974) (lf 114361021759633)) (node (lf 3959840795) (lf 7527046286976412385308) (lf 3959840795) (lf 3959840795)) (node (lf 138003676356811) (lf 9371873831031705026614) (lf 138003676356811) (lf 138003676356811)) (node (lf 136905775554777) (lf 1157559260625666158) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 34636696870935) (lf 7526956208386795044880) (lf 945840589646626842) (lf 34636696870935)) (node (lf 1056817) (lf 8855220868584682405918) (lf 1056817) (lf 1056817)) (node (lf 1827025) (lf 9150666041026793046100) (lf 1827025) (lf 1827025)) (node (lf 2105593) (lf 1125990074983677960) (lf 2105593) (lf 2105593))) (node (node (lf 1342104577880981514) (lf 7379400274593406222360) (lf 115454224400422) (lf 1342104577880981514)) (node (lf 12249052440094493409292) (lf 7822239234749645635624) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517099) (lf 90170758299662) (lf 16980517099) (lf 16980517099)) (node (lf 3260709) (lf 8781388846397831544844) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006739467) (lf 3490145) (lf 1044932977064558606) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 9298059816646293913624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650899) (lf 9298059828740921819182) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028021) (lf 115457378631718) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252047977422454807) (lf 837748700024881168) (lf 111055641018390) (lf 1252047977422454807)) (node (lf 1126004372998078618) (lf 7600896313666168111132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820749) (lf 9150485882748046737466) (lf 6241820749) (lf 6241820749)) (node (lf 140204713140443) (lf 945832893064773640) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270367) (lf 7526983229984559317008) (lf 9076843004048964386842) (lf 270367)) (node (lf 2105505) (lf 8043618172535514284062) (lf 2105505) (lf 2105505)) (node (lf 1990885) (lf 88521021857818) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 1125997771565187080) (lf 3482023) (lf 3482023))) (node (node (lf 1433647) (lf 8043492068447412797464) (lf 1126015363751493670) (lf 1433647)) (node (lf 14966972619) (lf 9150485872852442087464) (lf 14966972619) (lf 14966972619)) (node (lf 1135039063198040268) (lf 141303216979982) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3391789) (lf 9224173754562449391628) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42334217674757) (lf 3285391) (lf 1107996566926999566) (lf 42334217674757)) (node (lf 1107989974287311026) (lf 9150548914451132366872) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711885015) (lf 9150548926545760272430) (lf 16711885015) (lf 16711885015)) (node (lf 1684415537923153974) (lf 1157560356110778418) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 50029859659787) (lf 900812289283219496) (lf 1071984262045827094) (lf 50029859659787)) (node (lf 12685058221) (lf 8043735265026314502172) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 7822347338732888768584) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619388) (lf 135247849177096) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1315079681447600132) (lf 9297942718657935556624) (lf 9002812838871671652388) (lf 1315079681447600132)) (node (lf 1892553) (lf 9371873817837565493278) (lf 1892553) (lf 1892553)) (node (lf 2023655) (lf 135250735710216) (lf 2023655) (lf 2023655)) (node (lf 3408145) (lf 1108013059601661960) (lf 3408145) (lf 3408145))) (node (node (lf 7583703087) (lf 9297915701458217795608) (lf 9224281861844227407922) (lf 7583703087)) (node (lf 16174948559) (lf 9298122875837170237480) (lf 16174948559) (lf 16174948559)) (node (lf 132507192058063) (lf 130852689133590) (lf 132507192058063) (lf 132507192058063)) (node (lf 3375425) (lf 9076897039547911536652) (lf 3375425) (lf 3375425)))) (node (node (node (lf 43432789811215) (lf 3252619) (lf 84664945688598) (lf 43432789811215)) (node (lf 12416639129) (lf 7895918118056491204636) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195803) (lf 7896107282434980642868) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204310192311) (lf 141304022384708) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 33537051025421) (lf 981886979388497978) (lf 84666959052826) (lf 33537051025421)) (node (lf 12819325103) (lf 7379454321087469649950) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 9371900864724097204300) (lf 17114587351) (lf 17114587351)) (node (lf 140204578889919) (lf 801725399422943240) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 57727112241189) (lf 8855337954478412857360) (lf 9076743930354720194596) (lf 57727112241189)) (node (lf 50032947060747) (lf 7379481348182792060968) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803273) (lf 1157540562351046668) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244315) (lf 945832893064855564) (lf 3244315) (lf 3244315))) (node (node (lf 1466419) (lf 9297942723055982067736) (lf 1098989367538040900) (lf 1466419)) (node (lf 133605361361107) (lf 9150485875051465343020) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323012656) (lf 1157536165243994138) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3195211) (lf 84664945688590) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 2483134469) (lf 3391829) (lf 97859890626574) (lf 2483134469)) (node (lf 11363716799950966136868) (lf 7822257240352062128152) (lf 8781695125257353756746) (lf 11363716799950966136868)) (node (lf 48934106587159) (lf 8043618181331607306286) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 1157559255659610148) (lf 2007157) (lf 2007157))) (node (node (lf 14295670937) (lf 3473789) (lf 115454224154646) (lf 14295670937)) (node (lf 94905178124558541550665754) (lf 6862972507520915324956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 8855401025763917086774) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812229816) (lf 1157560360539963508) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52231030431771) (lf 5829873768000938803216) (lf 1107970178647883802) (lf 52231030431771)) (node (lf 1564849) (lf 6863008537417445982238) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 9298239994716249522262) (lf 1810641) (lf 1810641)) (node (lf 3195139) (lf 115454224154632) (lf 3195139) (lf 3195139))) (node (node (lf 163831125229578) (lf 8043483061248158040088) (lf 135247849619494) (lf 163831125229578)) (node (lf 121509793849485) (lf 9371765736944066543656) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980467885) (lf 97859890585614) (lf 16980467885) (lf 16980467885)) (node (lf 3211559) (lf 801717702841647116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1812062219) (lf 3195235) (lf 1125997771565187086) (lf 1812062219)) (node (lf 65424767508519) (lf 7822347312344609701912) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 8043708253324154880046) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040563618513108) (lf 141303216980006) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330428900450345598984) (lf 1143997876692082712) (lf 134148203773974) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 9297996768450533867548) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 8855364999165921312826) (lf 6241755165) (lf 6241755165)) (node (lf 140204578660539) (lf 1125976880843948040) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319071) (lf 7895963147455695224848) (lf 9224480007033692536858) (lf 1319071)) (node (lf 680003) (lf 9371783745845017919518) (lf 680003) (lf 680003)) (node (lf 133056612319460) (lf 137449759055994) (lf 133056612319460) (lf 133056612319460)) (node (lf 3178761) (lf 130849266237448) (lf 3178761) (lf 3178761))) (node (node (lf 7449468967) (lf 9371657641756916432920) (lf 1126030756914511910) (lf 7449468967)) (node (lf 5436465229) (lf 7822347321140702724136) (lf 5436465229) (lf 5436465229)) (node (lf 1135035764260307116) (lf 141304022384654) (lf 1135035764260307116) (lf 1135035764260307116)) (node (lf 3162419) (lf 1098955282677530636) (lf 3162419) (lf 3162419)))) (node (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 1098993765584617486) (lf 81000834017446539126980612)) (node (lf 1515577) (lf 9372026936926361485336) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 9298140893534214635566) (lf 14564368537) (lf 14564368537)) (node (lf 136905775538391) (lf 141300800766020) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10404368998033204142090) (lf 819750794189783086) (lf 1126035154961088534) (lf 10404368998033204142090)) (node (lf 16980091037) (lf 9298122869240100470812) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 7896161336625625464904) (lf 6376087583) (lf 6376087583)) (node (lf 16980599029) (lf 2550317064) (lf 16980599029) (lf 16980599029))) (node (node (lf 1026919682631073957) (lf 7896026197850478526480) (lf 945846087204765732) (lf 1026919682631073957)) (node (lf 1892567) (lf 9298122870339612098590) (lf 1892567) (lf 1892567)) (node (lf 62129453998121) (lf 88520081457164) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522833) (lf 76968364195852) (lf 3522833) (lf 3522833))) (node (node (lf 3288670225) (lf 7527046284777389129752) (lf 9076743938051301589042) (lf 3288670225)) (node (lf 14027432081) (lf 9372062974519473537064) (lf 14027432081) (lf 14027432081)) (node (lf 132507191861423) (lf 135250735710230) (lf 132507191861423) (lf 132507191861423)) (node (lf 3506497) (lf 90162369576974) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9961593097067841052682) (lf 3375481) (lf 1071941381091704854) (lf 9961593097067841052682)) (node (lf 16711622837) (lf 9297870667660967264284) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 7379535399074901999670) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372063017957968232630) (lf 1107996569813041226) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10478164998020239958042) (lf 1144024264971190339) (lf 1071941381091803162) (lf 10478164998020239958042)) (node (lf 12819292319) (lf 8043537107742221467678) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 9372081008709192351820) (lf 17114587295) (lf 17114587295)) (node (lf 140204310388959) (lf 1044919782924828680) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 128104984289445) (lf 8855391997673941401616) (lf 9224443983734231646244) (lf 128104984289445)) (node (lf 120410416455883) (lf 8855220874082240544808) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063176) (lf 1157555955514064908) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375389) (lf 693631310979350540) (lf 3375389) (lf 3375389))) (node (node (lf 168229171789875) (lf 7600869289869380583448) (lf 1071972167417741380) (lf 168229171789875)) (node (lf 133055538430163) (lf 8855419034664868462636) (lf 133055538430163) (lf 133055538430163)) (node (lf 16175194321) (lf 1157552657918656538) (lf 16175194321) (lf 16175194321)) (node (lf 3342667) (lf 945840589646282766) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 22541129293829) (lf 3473751) (lf 127550328455182) (lf 22541129293829)) (node (lf 12685058227) (lf 9371783742546483036184) (lf 9224444004624952574026) (lf 12685058227)) (node (lf 12617996333166656897046) (lf 9371783754641110941742) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 68727329169461) (lf 1125990075454144548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14228553880) (lf 3383707) (lf 135247849373718) (lf 14228553880)) (node (lf 105015911276699) (lf 8043564128240474112028) (lf 105015911276699) (lf 105015911276699)) (node (lf 8191345281055680184474) (lf 9150666024534118629430) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827377979483) (lf 76966753566728) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550798350) (lf 7379400270195359711248) (lf 8781559990880253329434) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 7896026205547059920926) (lf 1548465) (lf 1548465)) (node (lf 2105561) (lf 9298239996915272777818) (lf 2105561) (lf 2105561)) (node (lf 3260675) (lf 137447141064712) (lf 3260675) (lf 3260675))) (node (node (lf 3020201997) (lf 6641539518842936737816) (lf 1071967769371164710) (lf 3020201997)) (node (lf 990906280989769868) (lf 7896044225443127574568) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175112365) (lf 10805084174) (lf 16175112365) (lf 16175112365)) (node (lf 3326247) (lf 1098955282677284876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5033385995) (lf 3342691) (lf 130849266237454) (lf 5033385995)) (node (lf 65424633258007) (lf 9150512885654113337368) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385289) (lf 9371873826633658515502) (lf 5973385289) (lf 5973385289)) (node (lf 9298262528114529304756) (lf 97867339956274) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118759605141657) (lf 756691603313459230) (lf 1044946171204288534) (lf 118759605141657)) (node (lf 8389107765) (lf 7896107269240841109532) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 9150566947541339553850) (lf 16980353243) (lf 16980353243)) (node (lf 9372081034555501134010) (lf 2550251528) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1351717) (lf 7600833256674315042832) (lf 945846087204519972) (lf 1351717)) (node (lf 11953832472922519257092) (lf 7896107270340352737310) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2007269) (lf 10804707336) (lf 2007269) (lf 2007269)) (node (lf 3178765) (lf 945866977925742600) (lf 3178765) (lf 3178765))) (node (node (lf 12752126127) (lf 6862945483724127797272) (lf 1071954575231582258) (lf 12752126127)) (node (lf 5436448841) (lf 7896161319033439420456) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 17247289366) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309875) (lf 8560199054298754662412) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112711552868493) (lf 3506545) (lf 1108013059601661966) (lf 112711552868493)) (node (lf 8120639543) (lf 6346391615862070296604) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 9372026949020989390894) (lf 1794139) (lf 1794139)) (node (lf 140204444672183) (lf 141301337702468) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120407194837147) (lf 927837185984978990) (lf 7453223280784909303834) (lf 120407194837147)) (node (lf 8523341883) (lf 9371927859933582409756) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 8855401035659521736776) (lf 8523604047) (lf 8523604047)) (node (lf 69827243729007) (lf 115454224023560) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 30239724216359) (lf 8043618164838932889616) (lf 1107975676206022692) (lf 30239724216359)) (node (lf 12101532535098593321028) (lf 9371927861033094037534) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1621357445551554600) (lf 88520081588236) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3326231) (lf 945832893064790028) (lf 3326231) (lf 3326231))) (node (node (lf 11879702697) (lf 6715398552731947221016) (lf 9076843017243103920178) (lf 11879702697)) (node (lf 1728595) (lf 8855220876281263800364) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 738678859909857306) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3195205) (lf 111055640641550) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9346855575561) (lf 3506553) (lf 90162503909398) (lf 9346855575561)) (node (lf 1531963) (lf 7379454319987958022172) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 7896107283534492270646) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 1157555960211685458) (lf 2039929) (lf 2039929))) (node (node (lf 12684861595) (lf 1117009263874179139) (lf 801725400631099418) (lf 12684861595)) (node (lf 17114325151) (lf 7379472335485979164702) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 9150666037728258162766) (lf 761945) (lf 761945)) (node (lf 9445881518900173848766) (lf 90162503909384) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 127555161366692) (lf 9298239956233342550032) (lf 97861098684454) (lf 127555161366692)) (node (lf 119860593524939) (lf 6715425583125804515368) (lf 119860593524939) (lf 119860593524939)) (node (lf 9150666052579047833768) (lf 1157559254048997388) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490077) (lf 8559982881516640485388) (lf 3490077) (lf 3490077))) (node (node (lf 133603213615283) (lf 7527091320773662916632) (lf 1071984262045827140) (lf 133603213615283)) (node (lf 64327403610181) (lf 6863008546213539004462) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818464106941382832) (lf 1107974029354909722) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3457357) (lf 1107970178647539726) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 40134926016521) (lf 3375457) (lf 137447141064718) (lf 40134926016521)) (node (lf 12416622757) (lf 7896107267041817853976) (lf 8781695129655400267858) (lf 12416622757)) (node (lf 135804250415315) (lf 7896107279136445759534) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641320629) (lf 17247535142) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47830836387863) (lf 684626312694005776) (lf 945853783786012694) (lf 47830836387863)) (node (lf 1126004373065261234) (lf 8043600157037493141532) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869909) (lf 9372080996614564446262) (lf 6241869909) (lf 6241869909)) (node (lf 1702429936701104218) (lf 76968364179464) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 122056529404058) (lf 6346391609265000529936) (lf 8781596019677272358938) (lf 122056529404058)) (node (lf 1515681) (lf 7379535385880762466334) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 9372063014101892137072) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326211) (lf 1044932977064558600) (lf 3326211) (lf 3326211))) (node (node (lf 103915460010125) (lf 7526983234382605828120) (lf 1044950569250865190) (lf 103915460010125)) (node (lf 12322848423588720623630) (lf 7822320299542938452008) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16980418765) (lf 141301337702414) (lf 16980418765) (lf 16980418765)) (node (lf 3244331) (lf 7748434228663000907788) (lf 3244331) (lf 3244331)))) (node (node (node (lf 24740957921293) (lf 3309929) (lf 945866977925742606) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 8855392002071987912728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 9150539919346505515054) (lf 5973286937) (lf 5973286937)) (node (lf 69827109511223) (lf 1157552659529269298) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029859676187) (lf 954849988058832926) (lf 1126010965704917014) (lf 50029859676187)) (node (lf 12685107381) (lf 8043699236229295472668) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 9372026955618059157562) (lf 14832803997) (lf 14832803997)) (node (lf 9372076526007534436538) (lf 115454223958024) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 29140078338053) (lf 6862972500923845558288) (lf 7453286336677250744356) (lf 29140078338053)) (node (lf 15503843529) (lf 9298059819944828796958) (lf 15503843529) (lf 15503843529)) (node (lf 16577798375) (lf 111061479538696) (lf 16577798375) (lf 16577798375)) (node (lf 3244303) (lf 1044950569250865160) (lf 3244303) (lf 3244303))) (node (node (lf 130854635831471) (lf 7895963151853741735960) (lf 8560199075189475590194) (lf 130854635831471)) (node (lf 5436416017) (lf 9298113868637915480104) (lf 5436416017) (lf 5436416017)) (node (lf 1648379043718479918) (lf 111061479538710) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3522871) (lf 8560235083095773691916) (lf 3522871) (lf 3522871)))) (node (node (node (lf 112161729937549) (lf 3309941) (lf 1126030756914511886) (lf 112161729937549)) (node (lf 8120639529) (lf 6862900449926877265948) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978075) (lf 7379517383576880857140) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204310421719) (lf 134151224066116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 981886983952629915) (lf 1135002771931029550) (lf 9002749782979330211866) (lf 981886983952629915)) (node (lf 4228243487) (lf 6420223629252828135454) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 9372026963314640552008) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186097745982) (lf 135247849242632) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 161631833538599) (lf 7600959357463881646096) (lf 9076707901557701165092) (lf 161631833538599)) (node (lf 15638143177) (lf 7600833269868454576168) (lf 15638143177) (lf 15638143177)) (node (lf 128108608430249) (lf 88520081833996) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473689) (lf 1125976880843964428) (lf 3473689) (lf 3473689))) (node (node (lf 16174686381) (lf 7822203197156533583896) (lf 9224480020227832070194) (lf 16174686381)) (node (lf 1522266157712302146) (lf 7527109346167288709164) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9372026984762097385646) (lf 1157522971104264218) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3342661) (lf 134148203397134) (lf 3342661) (lf 3342661)))) (node (node (node (lf 82209907429036952849072136) (lf 3244411) (lf 945846087204503574) (lf 82209907429036952849072136)) (node (lf 4228341811) (lf 8043537106642709839900) (lf 4228341811) (lf 4228341811)) (node (lf 138003542139035) (lf 9371864823832450269238) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950812216) (lf 1157555961688080488) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832345229) (lf 1144050653250650179) (lf 8781451904489196240922) (lf 14832345229)) (node (lf 499769) (lf 6862972508620426952734) (lf 499769) (lf 499769)) (node (lf 1056849) (lf 9372081009808703979598) (lf 1056849) (lf 1056849)) (node (lf 1056889) (lf 945846087204503560) (lf 1056889) (lf 1056889))) (node (node (lf 3959808045) (lf 6198808653873847435288) (lf 1071954575231434790) (lf 3959808045)) (node (lf 1679437) (lf 7896017203845363302440) (lf 1679437) (lf 1679437)) (node (lf 1925323) (lf 1157562552583929868) (lf 1925323) (lf 1925323)) (node (lf 3522847) (lf 738667309266403340) (lf 3522847) (lf 3522847))) (node (node (lf 133053390684339) (lf 8043600154838469885976) (lf 1108016358136594500) (lf 133053390684339)) (node (lf 12544308438262711230532) (lf 7896026214343152943150) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16443662515) (lf 801730904430362660) (lf 16443662515) (lf 16443662515)) (node (lf 3457359) (lf 90164517175310) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p33618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4408f82e905e6141427692d925e7283403489d8a5e32b94138899aa5df1ddc18487290f9d4bb61439176a5c3024c9708098a5d72c0496d8994a5d31da4973c8470f414b96955800d001644ca971c21903fd4b8622792d8a5bf086404952dd8c1214ba96dc13308a602da96cc133016d4b5e09782e902391cf639e887d0fcd322e645878ea5ab1fa440252d38a8a14ba6bcc5270c0a35e47c582190132024c0a9844f25a309c405b52c3857a4b0a967c5430a5d4b3603987918f224b2e433873ea59310442078500a58f1b8c2a186748e3308f438c52c58b0214ba370c6fb0dc14b0e37e84b1061203cc3e492c191161dc295fc7010bd24af6184885310aa1f323a9c60307e11c6605287530e321e4c0ae52bb90ce21fa95cc219043a3e2295bc53b0a5d4ad6302852ea567181433847fd912e1ff2958c1f904021814304821922e94abe92e818aa4c3498493252ad844a0552955c017035a000c954d29f02b520be4178520a54f1e4c952c8470ea54a8628d8327064a489e02b808487bf1c24381832506260f7c2c09227036e176294bd26906d91c4e3898006a5130db4930818ea50f00c4925c1ad031d48ee93d878c8e431c843d252278a8a0f7a6f3c7a30e3b001c38dc71d0e35376639087969aa721f439e4c9ba512057a645c87d10051fa643387e887bf1c14381831b062615f41ef86bb0d6a182414e483386761c363ea870d0e171c2c00348318026051a3cfce77065e3a1c38387030a2e14442058e5d07ea0f74645863d19190f7e2be87050e06115c6f388310a4e1adc41983de8e2b004c3cf81430e2a1e125dec32f07ea4a721efce77065e397438387050a2e144419283210a6e14e4298840b1d0e382c0ba8e7f07ea004c0b38bbf177a0f7c309880b028a1e2e390878a906709dc4198deb1cae00d41959227248520ce13b85110a12125c29c8c9b1066376264dc1af0e121c1464d8191032e16b41c888331aa5326e1979239031120ce197923a906320c464d85111bce115c2be87070e06145c1928321062606e429785fb0c0218242058e47048a38f47218e451c7206bc1fa92a1188618fc61f48319bce15f438287030a561adc13b88331bd639dc914879f0e2a20c49438e56906715f438287030a561adc94b85230a2214246f384970e0e492c4195299865e0f7a6fad27b0f3520ce197845710663a1c94e83f51cb920ce1978277106648ec6fa483388ae20ca6b0d255100120ce291832f0a4220c441987150e321e7c4038d6107ea0f7a94bc57d0e0a1c0c2959296a48f001c9238146990716ec2db8c82a51f0cbc309861103de4a4c1ef4809903a20226f1c847100d326e6f392990bf618043588c9b1bd639ec11a8e7703ce0c4c1908245064a06fc6cf81b5050e2fda64bc7090e0e1c0c64e8c970b6a321264dcc9b1bea3a3c19782872515326e94781e706260c841228c9a9ac31c2438285a70b520e440c88de31ac200a4951c1af0315326e22b8c9b0e3220cc197852099370cbc38387050f6a201c0f68c9b07bd4a8619787070e0606bc2908c09180a20cc31e8719100e0f8294fc5210f1e21f4417529d87be4a6e403871924f94a660f3857d0e0a1c0c94bc31b06260a7435b5295865e0f840f89293901220743db5291836a057a6f3c57d0e0a1c0c303848d1bce1ada947c2351ba14a360b3815ca51708d4936c52124da07c292fc37f24bd326e30a861719354a263c787110f6207c2940c23325014a1e1958520a50b48ac3d85281a50207aa941c1ed25031ec4388878f02b937461198dd0a4ff08d40f8527d906614823d7c7af24f721ec3c05279a4ea49de9368520a4eb08140f7473790f61cda939c32d24bd49c63838705080e18ba937c52103de49b6419926b908e1ed2934c0070fd237be43387129bcf115c38487051bde148c6f385a71cda0cb41bf925924c9379e6f782771bcd499e3218c5aa4cb0cb401c836aa4a3190467e4de7a4a220c438a879f1bcd49462a38313064a06e4290832d035e4942931c7070e0a086c318525ba4b20db26f7c2770a5e37bc92d52618f461fb640e87eca4bf49641b5525d8f3a1c443c7815a9bdf0c4c19281b90e0e1c0c29b85390a6237bc3368229035e48bc6f34defa4ba06bc6f3879f0e2a20c47358def1c22059c7414def8e0e37bc46e85209cd7383c0b38e809bcf06bc914818f0072379a6f7c6791bde0cb4735525d86420c940ba8bc924ba393c7318e61065a37ba92ec321064a05d45e487090e0a0cac92e8df91c223a3c74181af2452004c5b78b730f36152c308870d0faa0ce292ecbc90e0637bc6fa81af24522dd43ce863f0e221e3c0ac4def8cf248ec6f74bc98e121c1c3818bcf179216dc5b8525b8a5e115c38487051cda00e419685390a6239747058e7f0026059c290882d10621c3438a87810fd2050c1b5819106fe16b292cd23f0fd1495e100822902bd495643d87d4a4a71c1c38184270cd5494619083131ce2148412587070e06233c470863f11b9493e0c8821902a9493619687090e06312c62885b506d9492e10e8630a493051400392478f0221ec3855245806a063a921c521246e063a920c8670f3d48fe38a923d9062148291dd2292473148491bc79f246b219c4185233835e48c6914922f82be48b63ce922b90fa1e3a914c035035e063a913ce77035e38a21edc32f07b5) (ReplayFast.packedGroup 6 0x13bc27485090a0a1d4400c801500ea002400592ff00b6272c37d8a51170228a24e5c00b001201e400a8019014e1d445b289cb25f604bc09184e301c1187e2b6930f0d22187c4e8c5470ce9272e097812309de13b427485090a0a131c0968075057e0ca40ed81d700b64c7c59889811702272c15c80eb0ede1dc43968723112a1f244e889d503e6090a4e8c2dd263a1b8418481b304ae27924e5c9cb00d227425c0c56d261e1a44307861f0a8e4ae4121867494a31bec37f8a5096fb1cac4154b658ea2024a5b1c6250da51ea637d89f513da03f45044751825e029c00c801700f201ec096800d0012002c3a8824f061a0c74136827104ce09d497d812309c613a427684ef16c61ea406a808d16ca2df407e8b8b17121fe45c34b7d972e2e643fc8b9496cb2e045be87f916fd1ea600b87a916c71bec37f8bce8f53029c00b80790012002c0db87a895d316cc0de4a918e4a21ca539c0ed102314043b8888b10411ea609687a910220ad407587710ee61c8c39287c90f7a0c241058231171e0b845b2481194f201a453947a996c601a45bd4751825e4b642168505089e114c22a8449023e048c16882e905de0bcc17b87a901ae022c4088a850ea21bec37f8ce08ea32a4424f875118ce4c6463b4a9198d24c6463c4a8599a6319463a86ff2631204665386ff1942328c65287f9893e1d423d4c2d10f522e445d38b8314ee0abc37f82570f5b4bbc07547a981320c3c3d48a91154605cc0a4817f15091e9e44587a68f530c3c3d480eb0ee21dcc3ba87230e4a1c9c41088110f5605cc0a487ad09560fec0cc8be517ce1bfc96447ad97c632840bf8c1c8f530c3c15782b9266e2f723b2c49d097212fc4d389a30ea3132499940fd85a64c62053c12d00f601e400b80150032041495580fd01720c3497d80a70e23267418e830d036e4c8c4ca40a7862a093c05c800d00160004136827104ce09d452a8ae315c22bc40468aeb0c2a10e408e82b305562b7406693350eca2ba438884a70ea21054053411d8dfe083c3dd87230f9221c4184823b0cfd03f6082801500160034096807b00f2005c00c80b925562bdc08e899101fa26743d487f9061e0b444ce812d00d24bac17682f5133226bc0bd85490ad615b44d489ab0b6a095c95f47a980160034096807b00f2005c00a8019017204149558af7023a1eb407e8991061e4cdc4c9899d055a1ea299bc14902e54cd609884c300b204023d6c00b001a04b403d8079002e005400c80b9020a4aac57b811d0f5a265a999c42f07b214041fd93319042203e445880e904f1ca44138500a64f0b9c998899a8f5b03f4082801500160034096807b00f2005c00c80b925562bdc08e899d0f5a4c9c998c2d105da0bd44cc89af265f1bec98c47ad80160034096807b00f2005c00a8019017204149558af7023a267407e87a993360b9c99344c585761eb207ec105002a002c004800d025a01ec03c8017003202e49558af7023a25f407e82c9026226744c88091134613144c987a90652075c993d2eb264701a43fcc34113411ea63828707135a26ac25482bb0c2210e41ff8199102221d43d444c58592076c0a48e0281fb041400a800b00120034096807b00f2005c00c80b925562bdc08e8997133a26444be84c505520b3416780fd132626b43d6899f07961fe47bf83610aca05523fcc42d088a114422589a51356268c12d8615095210523d6c4ad03320e1c3d688290ff113160968079002a0414955800b0012003403d8017003202e457b811d132e4c8c4be8131133a264419481db03c6075c4c989a925d60acc380806913424cbc9938101093a12fc26289a3135a185c0cc86cd0f5621544475327826203fc993532f8e020acc00084c709d613944d789a505c216dc99780a50ea21c443b2817f01994cbe1288643265b0c24370932b8f8e4ca644b8894a64f0f1428f93258896025a991c00b00021be438187050e0e26bc4d689ab056e184c12d820f0f761c8c3e4830905ae0b7406680a50eca4c8643e8750a5eb1be438187050e0e26bc4d689ab05c20adc12d87198c264c6a08ec00b001a04b403d8079002e005400c80b9020a4aac57b812f023a047c17782f305ee4bd416885050a0e13a427689d516621bec98c898b263e1c644d8806913754c7e4ed806914351c66189830f0e3205ca98ec63f0c86291a976d16908d6458238cc015002e003410c8225261e0d842af867325da1c6411991b8a6330aac12881e906124c641054b3f91161eea598c9e900d228ea4eac9d700d227e24c5c9d500d227ba4c0c98100d2262a57bc13325b210b4282850d0a2e113c22984550892047c5738b37166a2cf453086ff01162c2c30a825b0362105425384a916622cfc167832902020b4402c8af705664c6e107830926331eec44587c8882b1bfc1ff880f0e4620844388501082a19fa0d8c1db03ae2bdc97582b3041e1eec39187c903620c2298bc4510d211d9e43387669c07380c7008328a62b0694972c53902a54aae004800d25564b947c853138afa16ba988c60904014c3e2b68692a61b15f42d5530b83b60b1c0a481a4a613385470c8328a60f04cc96c851706514c16300852ea60705241638226a5fb09ac04952e5a5fa4b92980c5310a5d4bfe16381db06514bf607280750342016a97dc12f02394be622583cb06c14bde2be852ea5eb)) (q (ReplayFast.packedGroup 6 0x308460c836f01f203d41cb40f990de125a07bd2d908921154046808b25b6039459b8b3515ee2c2c59e861501ee096c37f81b10ff24c1c59c82d101b22c7c155931a81d703540538019002a005c03c812d001203e412780eb041626e45738a7704da09d40888b7914962e9a105c24f04d609c413989ed133a261c5398a2481d703e412780d5014e005400b8079025a00240058a2101d626444bf80650222019c4d889bb04161eb415a89b304c626d4051833d137d082e1e28321063a1bec37f8701139227144e185d50ace17da075c24f025a09b4133827501d60444033834104152cc629a815296030c54186829d054608c630481fc84172dec5d98a4b14f103ae52a8ae115e22b8c15a86ff01d61dc43b987230e4a1f243de83090462082a539c11114970ad437f87ac932b01a40338994944303e413892fc81f303540538019002a005c03d812d001203e451089b915ce29dc96c8113085a113c22a8b9f174e12ac37f8a72944303e406a8015002e4b6c4c8811b80ce046a50cc2e7065119ce2fd852e81f3035400c801501f219cc50c899d00ca276c0eb80db05ce06da50cca190ce603e406a8019002a2882514c4df0a3d288606d82e713ad271e4e389c0943303e406a8019002a1d444eb4a0989ba147a4ebc9c7068227024eac237047a3e3a4e6c4bb072d272e26f83c506260c4425a851f06be05ea4e3c06900ce4baa3d4c2f505ce0bb43d449c1934201944ee49bd8f920c224dbc521246e062a339c9b7014e0034004800b1ee601d433990d4936f03e4049498b814627e23a8c1d7036d08b64cc806513ad03e606a80a7003201d4006800900164b64227845308aa112411680f9061e1d4404c80db052e0b944c5866f1f363ec411b8c7b18ee18f463e498ba66e016a437c3eb07da181c24d4751a1aa01d43a840f9a5b2113c28b813301aa029c00b8075001a002407c809925fe016c06d8277001a00240058f7f0406003400482191f364a047c840f9a5b2113c28b813300ea03e2116c075045a0bac06d90d50ea34b847b986738292016a116d2d9089e145c099822d01324bfc02d92d9089e026422484550a2e141406e80db0d5e0afc37986f50c76150c339867103e60a7a339cd79053d11ce239806900ce2c02239cb3300ca306a116d2d9089e145c09980f981324bfc02d8f7281ab029c00a801700f201ec096800d0012002c097875101f2093c18692fb0246131c27184e909da13bc11680d508e627244e089bf136e1bec16b869d0ce609a413189c5136618f415587f18dba19fe99583088ce7272437d89bf0ff226f44da80fd012226ca239c31d061a09ac132827314a206dc096898b13aa03f4979422d825e0c3409184ef09d2138c28184c706420c5409692fd12fe27244e089bf0df612943fc80ed137a1dbc3b8872d0e46206c4108501259210cc23989c50d2a1a5c5b189c681f31d4400c8015002e19cc17980f9137226c4034811b868226ea07cc22d0ce60bdc17982ef05d20c4c18582d10ea204bc00c801500f201ec096800d0012002c08d84ed023e035c1a08a291412276c4fa87a914421bec34e84cd01f21fc428f842d1396289431f825714961b7444a872d0f8e21bc184867f055a183c98189cc939711342238a1d0ff2287a3f8c4cd0df60f1c1e18a23143216dc25086df112a1cb43f883868c3f05240be411b8ce60bdc17982ef05d20c4c3a880a70032005403c812d001a002c4ea931f16624bcc37d80fd1316272c28284e90236187c98e866f221d272e00a87510ce60bcc17782f700324c7c187822d025e0034004811f166227543e089cb16ca18fc4c04b65868a19ba4c0c0f51f611f062b6817a845b19cc17b82f305de0ba418982d10ea204bc0538019002a005c03c812d001226044dc897f139226dc4da89b10df60abc03480eb13761dbc3b884ed078a1cb439187c10f920c2412b822d138a0a3c228869d0d32147c4e084b7138d260633982f705de0ba4189830b05a21d4409780a70032005403c812d00122d945f2898109da2e0408f498185ee0bcc17782e906260c3c168898097cb261c5148a0913ea1bec15780eb0ede1dc439687230f821f241848257045a289414786950d3a1a645108a270c4e12dc3694b819702112c04a4b81878a147c07084b30129260609689d5263e2cc497989810df60abc07587710e461f241848257139615b40be8451044a4c3a4e5ca3700d227923d4c7a9145119ce3a8812f0032005400b807900f604b4006800900164bec09185030a0a141c28484e309d213b427789cb01aa2e0433989c9138226fc37d87f9012226f2339c2c90652075c98f867317ba090c0fa824b17c7151c3354bdd8ada0d82339c1d725e62cc416489d50c3e4c7452580f517ba19be337852b0ce52f767d282331f31292e10092b10bfe182434e86990da6292a5c0c12d170226cc4e489b70df603f45cb89b4972b18140ff4b81972a1bec5288b8114512e560968b9503ae262c97980fd13aa2e5e12181ff0c0a092a5cac0f706512e062b6930f0d2217e42a3867503fe090a4e5c12f024613bc27484e30a12140c2638751014e005400b807b025a00340048b65139625fc4e489c1137e1bec25287f901da26f43b787710e5a1c8c40d88210a024b242198473138a1a5434e86970c5626dc4e382bf0da5272e5b2812f0246) (ReplayFast.packedGroup 6 0x182414d820087a314ec2ff9262870f0a2494a42cf8e121c142bd85a685530f8412bc007100e211c38b424f8a86175a116c29b01b5082e011878d036321ec397411da53e057a08dc7050e061ad424883de81fb0c9418981b681f308cc64d40f7832226da075c5690d2503560ed9336814f029c15882ad1515029e54182bb155d023640880f280f72c540348afc80f306b47c840198626142409040178032005400b807900f6003400580d501d6029c04680f901ee0c7418681b681ef09940468995045a270407b80650146276c19e89e081ef1c44046c31d062a093c096826d04e2099c13a811b0226019c0d88b7917062e9c37f80fd172202345cf84390c2a047415980f716b906c613a826704e209b4190824f08a602340d883c50e32082c19e8b7f178a2edc5e086ff0872185424f83d08417028c5c58b77170e2e3424f84390c2a10520d8c31d062a093c5d98b7b170a2ebc37f84390c2a03f408e8b93056603dc5af411b84ea099c138826d063a0c541278ae115c62bc437f80fd011a4bc457584390c2a04741598add01ef2c0407a9314814f03ac06a8019002a005c03d800d0012002c05380f701f3264408d89b881ef04c409692d925b6022c046842d0a0a143428a851708aa11245738b79173e2e9c5d0806500ce185437f825b01461fe45b38b9d082a2e0c5d184a9094e0bb45d48b9b059e0dbc19483ad01f207542ea80f5029a092c1218f890bfe2f8a053c0eb0262035400c8015002e01e403d812d001a002c07b80a7133a0194089806713b6286c0eb81b10592082c19482ed13ea028c1a58a1e84171be43828707144e289404883ff143906c63d48750814f002c004800d00f601e400b80150032035407580f70262029c0d882c904ae0aa428b844508a2275c0eb832905ea0bb4337838713fa292498e820a870f0bd4176866f0146281c501863d04150aa60338113022204b415483870df21c143838091098e0cf451b8a39145e0ffe21c83fe898f260438387030cde131c4fe8a49263a26c2263c7070e06028c5038a030c7a1fc4887438783ae0b24098832905ea0b9c17687c114a2131c19e8a3b141a27e451b863f012228bc21c897f146612e426e851f079628ac253850110421c8c3f98386898f0b2409881d706520bd417382ed0f8229443e483c50e32024426389fd148e29245088a3d148610e498e897e898f028c4fd87f913fd0aa60898065025a271c19e89e10122277c21782a90df21c1438389e713ca0ffe30884a907a3140499883fe85530f1438c89e30ff21bf437f89e713ca189c9874257859204c409689d703ae26044cc82570a2e11142288329134a26ac17a86410f59095e4c0899904ae268419e89a5055226ac32087bb0eca269212bc9811332075c1e886f90e061c143838709135e26b44d589a909ae0b7412b863f0b6a1b8444a872d0f8e213418485e90576152430f899287a326044cc81d7059204c419482d105ea0b9c4d7899b09ae261c26389ab0c7e02444d1843907a225fc4d384b9141125fe37d849f0d3a14044bf86dc898f1bec2b6930f0c561a443078627134618ec4d682b10d3212a42634987859204c40eb832905ea26bc4c08999134a190c3e087ac87a3135c37d83cb07a2267c4d484a70b6a1404370897fa652207a3e0c1d70f811eee381866f13611d964d586ff078a1c644d387f90122268a38cc1310f750aa61e28bdc8363002c004800d00f601e400b80150032035407580f7014e04b40d881110226019c4eb8719085a145c22284510896261c3e4898103ae04c43b289fd148e28f412886ff0c2a03f408e8a11055228623b2c1d70262028c50189fb0dfe096c3b286150ff20ca420a89ff094e272c4fb47c9946226044c5471983ae265c38c83c512fe0cf44c081310f9227f452386ff01fa284416182e706521c0c3378a490c7e26c23e4c0a314061d943e48703140e19bc31e89b19bf21fc607a8d7a8f9304c419482f505ce281c4f9863d0fe227fc3ddc4b914511d9612d86ff05520b3c1848a050f92184c39187bb041d1c660eb8131130227e412889b10eca28dc37f80fd141a0b0c19487050e3228e24d8c2f505ce28ec9978a0c932f27bc19e898793e2028c4f5898185da1d424bfc1d70e0e15b49878765067a1a442fc82f505da274238cc2b70e311fc612d86ff0fe106c60058009001a01ec03c8017002a006406a80eb01ee029c096899703624c9c3a8476582621c1c2b6930f065205f429d82cd02a906c609689c703624baa263c6dd0d92225444b888683634c94098899725ea06c44d586ff078a0cf44d2897f098e1d9428f44c784b61bfc26384df09d6269c4d7863d05c226044c3899b0fe30aac34e87f0930f04c416182e506512606170825b0dfe076c0f1899313520acc2db932c92ff265c09892f5036226ac37f825b078a2694219897f1346185420a87f9093a28a44d3497f935626644d28641078a04c425f851f09d61eb6337820b9302443a0d8c3c508a22f7207bc12d25b24b6c045808d085a1414286851508aa112407b8065022206c40eb898712fe082c3d6825104b631ea4bfc2ed172d1eb610587ad12fe1bfc66c80a318f5261e16182e7260d25fe98c8a85055631ec30a931a8f5b31bc0518ca28417317c0518c66836304b42398c1d183e2fcc612861504b61bfc20a87f9094e))) (q (q (ReplayFast.packedGroup 6 0xb3e12f87050e061c1c6768cef18d616c430985790a720b3c7438703064a0c4c0dc8e31035e30aa2bcc7050e1215e42d646398e5a050a2d8c7090e0e1c1429b86310a5a169a21cc77111161d6a12fc7070e0633b43828cef04be184c2d88c6a84bf1c1438485ad03421c1c3818ced19d60c94190843902fa2eb42a68e810a6e169c296825f0c6110e638287090b5a00ec3818ceb0df2146c28483250626152429885a7059e15f42bf84391582014c4b5812d03a60f042f588570e521d3403e81bd075a30ac0348ce488731c0c3828cef0df21444284831b062604a425882bd0d9a2244394877701e202e4151849b1956030c674425f8e0a1c242d687070e0633b46778ceb0df2097c0e8854d0872014c56084b1057a10f436684fb111e17ac319c72710a510e6383870319da1c24675854d03a2097c37c896b00ba0f042f588510e4a21cc34184390122339a2d8c70500761c0c3838ced19de146c19383250c22339c048808f158228b409484b1057a03cc22082610ee21c8c3ad80b50b622eb400d808712d516c638283210e1203542d6c5b10a4a16b22bcc325063606922bbc5790a4615da219c8550fc5105631c85270c65096e04081cd8e921c943ae80b483571c0c3838c9d0e0a327c37c832106360c4c20a81ab0a46149c29c85310a6e19b46948e831d0219f430886130cf632346308091044e023c5508201140e12c415e81cd016a1d6c3918771111203bc36580b90d2a0a8a0e6c7030e0a327c3838c9d035614c420a85371d021844646861318c2145c0478a070a72146c19283210ea106ae3818707193a1c1428b85110a1206ac0e68433087211046488c8d140e102c04786310bf210aa0e6c1ab0e0a1c0c3838c9d193e145c28881cd0c1e18442058c8c839b10543818707193a1c2464c8705193e1be428d8327064a0734550812909620af421e86cd0606222444887230e52213c3bb85eb01e60f0401d808912a107363848705039a169c2d484150e061c1c64e8c990df2096c34188730e4a214495089510f7b074c1e085ea8f5b0adc366425b84c2096c503808b18c110f615e84b10d061b344388343911622220d5c7030e0e32740d58b8f04be0f5c3848705039a169c2d48415193e1be43de8c8d0f820d0c341861318c210f495089510036023c503443d8e121c1c3d68d4086871be43828703193e1c1c64e841507ae06ac5c7825f0f7a32340e68433087a324463e83e5068614ba3e0c7030e1232640e88705039a169c2d484150df2146c193832510e61c9442885eb0782489c4a847bd8c2210e4254868307fa203c43847bb8e0e1c243d6c5410ae11d963ef878b028d06ae0d585fd24e11cbe91d815c8e5b1e2426bc81d0fb906ae38184d70356318438281cd0e1216a419080d483571c0c3838c9d18fa10f43848c99077a1c1420a8c9f0df20c94189861304b63a04341856f0a7a21cc7188e870e4a21442f581ab0372302226bc7090e0a07342d487030e0e327464f832106360c4c26b87650abe14bc305860726063184309872f0e591d9638181cd0e121c142d484d7082a1c1c64e8c9f1d02184c3b28c6089af17f4297855f09ad1eae26b85a88f530c94190817a8ecb1c2438283250642187c2d447638e561d8a26bc7070e0a0c94190861f0c6110563818707193a1c2464c854b18fa146c2a4851706c1083e2bf85290a4a1c2438387050a3615c40a489cd0b61073629287030e0e32743828c9f0df2105409b81cd18c2055430982b704b616441078c7f0f7a12b4392888d0d99073620a84d7039a15f42bf85290a4a1c0c3838c9d0e1232643828c9f0a360c6c1898219053e31cc3978611191a27342d88149171e15c42a685dd9c7e0a2474244d78a5a14943838705044a18c220ac57d0a5a14943818707193a1c1464f86f906360c4c26b841518c218c430982b704b63a442ee859118fe12b4366888d0e4a1ef410681e705121cb614f8c728bbb1c0c3838c9d0e0a327c26b841518c2184c292852d0c621c2464c88e30b6217741bf8e810a961cb226bc57f0a4a1c24382851b0a220c9418d81a5072e16c220ac57f0af614b429287070e0a1d9431784d7082a3a1a3b2c57d0afe1c143818c9f0a22142418d8313011e02445038aa10eca0a8c24d8c73192a030c34d8dfc89af15f429685250e061c1c64e8705193e0c8418d83130c22184c6468c61011e02441138201140e0a8c26b87658e061c1c64e844104c204ac3828c9f154212c415e80b901de1dc4391875b016a146c19383250eca1644043805c8ecb1494381851b0a2e0c9419085dd0ea30d840be8c7d00422e3a0e6c57d0a4a00ec3818707193a1c2464c8705193e0c6c189813703422f6c0aa81cd0576066410c87ab053e1c9c63987750e5e1844646808f0122281c550812b096203ca397ce91051239122eec4d7007615243818707193a1c1464f88e30e121be45ed85a90b620aec294852d06fe15bc1a985dd0e5a18bc318808f0122281c550812b04c21104258868301e64b04438472d9cc2383c0098719866e1c4629087d50bbf21ec41645dd8e061c1c64e8705193e146c19383250c22184c6468c610122021c02d44d78e0a1c2428d8511064a0c6c0d285a90b6215fc1cb44c78bbe14a42ee44158e061c2464c851b0a120c9418985b3037a0eb460485b9190d046e303811a87ff) (ReplayFast.packedGroup 6 0x1c0c00c87c1141a153c6704a398e121c1c51c4a498a9a153c6124a478e0a1c0c5ba8b730d2e2db2521cc5316de15446114a3b9b5e0c4c19082451b4e36346d68d950dae0f4251ccc4716d615346224a378b721c243818caf0b6e32c23d2c7a50d461f144424a3390fa1e3c92b4a2d8e121c1c3818c0b182e304c6088bf70c7e16d47454a2ba5360f82514c67d046a08f46dd4a25a53e05724ffc54713fd288601c832d0e0a1c0c61b8c350d321a5c9444a1997622ecc2a58b9c941b1c1c38187c1179d2826119926c93ff15144ff49c38dae1702320c7070e06270c320863f0c7a2ffa320c7030e0e270c0d586411891280e6f3818e908721f442149ff864a0c4c6d78da71b5a06f436b87ab131706bc6c647ab803214ac29485230e121c1c382870318b615046d1898b0a9a1eac5ba49fd906e14824fdc69d0d3602da4fbc37f24c927ce0b38b6093e31c0c05b8c510d36305a4a2c5b5128a019c58349ef97ae16d45ea49ed97be27ae54180411269279e195923893cb146c28485450759278e930818c8b7316ec2dc801892d30cb492c4943928625a4035892693c3012448d49df80ce01a458249db843202624ebcc1b199a16dc664473f820a01cc0038def0e7d2746094825d0169272e00e81cb007e096a4e4c70103a2153c2f5408583ba02124e3c5bf06d21fb442449c589c21bda4e1cc0524ce311a4e0d22d031126ee1ea81e5010d26e61e584b50a3d17a638085e89367071c2f3462d8c5a12f436949b18e0a09bc313868e935718141f849a9857a1b2a4cfc57b0bc1266618e830d0a8a06fa438c50110e204624cbc129055e030c0774979932e25240e38978932f074c0e28c5681e704b402084af01e5265609482b9007e03ca4c9c5fd080e0fba3a5c261088214043a580b0839b04b41308441039a01fa193c547064d262e6d58da30cf236b2193c60324a5052e255874e816f006438287030e0e348c4c98ce30a960c9c28d85170a120c941908313010e25ec05b812314a62d6c00e8d351a8201944c587090e0e052c2bb499386821c143818cff13261d444bd8709064e1424189812316b6019c6d380fd098d1d36414874c93271c143818019064a0c4c2d985b9131706fc62e498783a60f0403e493b8bf214cc48ec53f0a5d22562af852e911312c444a88730d9921de25882bd0d9a03bc439c8910eef20a43bb471986561c62429c5f90a5d1dc63b88ad71562032453847718ee22cbc05f8cba8eff214c14682871c951cae395877e90a737f41448dde8f9714dc2d447a9a57a17aa3b8c0c3017a2d5a396c28d031904462a285d68113022448e80491275022602080431519014e11281a480331c0c384832506260c6c1909307149e146c1938019011225e43968053003604445e640538e061c2428d8325064e0064044805312f11cb63818709064a0c4c18d8321260e293c28d8327003202244bc81110e591d8615e84b10ebb04a4079474f8256214a394c30901661f2c391c8750eb90ade3e5830882971c243838325064214f42b7853502e5044638487030e0e1424193832506420c4c091817b02e62d642a08535130e15bc6888341013e33ec0338d8280a71c243818509064e0c4c1a08cfb1a6a048c0338b5880331c0c38387091a3e1d3c5278261088200ec3828d2106420c6c00c8301057a0adc15d8adb18da2fc407a933500a6052c4bc83bb04b6006c06a8bcc80331c0c38387091a3e1d3c5278261088200ec3828d210df20c9c39184f9096212a42568adb1a16052c07a809100b201546368bf112f2184c0e5801916b20444341854904b6006c3d48bcc84b704ac12d47258eba21d43a44111825621cc43b87250e521d243e5876100fa0c2408880b08e471c0c384850906260c9c0918b590e0e347c3a78a4f04c2110409587051a42262c688809f01621dc43ad860f0e4622224c5c7030e121424189832702462d643a78987149d204e3948812930f1c24381851b064e0c941a5834519f6021c66f8979003a019c69a47718e061c1c3848d1f0e9e293c1308441025600ec3828d211b9a02c430886130eb6342c636872301221dc444a8ada8f7f1cac3df4981836638ba444c6f911121b324bfc8290ec1254672e81af1c3d225615e80f28f5b184c3d647d58e5204ac3b080b48f831c2438187c10a961f523e0c7090e061f0466f48718ef6207a431c5010e971d7443a88228e4f1c9c3a5477b912e1dea429c0b5087203ca416c64b10231ec4407c87d10c5201e94981ec8ff3095c1ee47178e2e001a3f8c7070e06151c33647e38a7618c23eec3210626090a3eac55117991f2629d81528f8315345d547518a360c9c19280868e9f0c94190831b06264c1a396c7090e0e15dc3818d1f149e2f3466f85510042350233ece471ba238ca2eec72d028916c6395874e8af314ec95643d1846a06aa167c7110675097e4168520841f1adc742414b8e0e1c0c676870919d61c14192831b062616b412f82cf029614dc2d385290afa0694985857107a22eb414f854d0bba32aa0a5c25f0e0a1c242d68325063615e40d287030e0e33b43828cef0c22339c12f82cf0e121c142d6814b0b4e083c383870319da33ac0a48bad0a9a146c1938325011235044b5801b011e28b22bcc2cf04be1c1438485ad0e061c1c6768ceb0af205240a58bad0b4e153429485711d01)) (q (ReplayFast.packedGroup 6 0x2da60b28b6897af06cc0c54bd580161c725e7c1ad179b08f40af4bc5847a04725e0c23515b92ece3be8308975f115c1b64bad835a057a5d5d22f03152e8e2b9856f04e62e7e223868e9737004c0058f0a972f08140f64b9382ca4aa25c8c1ad03152e3e1018154971b05840a84b8b8cf2186a4d9c9b30a412e1e05492a50e2d2e16006871c97071c743db81ec85270a4c0ff4b7f852a2dfa5c0c3cf010d2dfe14c832896fb1a942974b7b8f7207b25bcc2ef02452dde10181ee96e73b34006907a96e31b542f04b6b82d62da6005814291171c4c385924124f606340a3827711152d9e1a98336900f201c1ee4b65834e178c2ed4b6380ee00243898739009d2d860f687af028d2d7e136832896bb003c0a14b59850e2cca5a3c679167b20bc4078648935316042a289a8966f0fd41ee4b3383de0634101819102a92c5e13b818e93a306444e5c0f500c1271e304829b03fd26ce40483dc935317ec95b4945843a07fa44bc60903fd222e10181fe911311ac1f0487d8fda0db243dc0f5013121de2f388758c662082046c1290119219e1df89ca90bb0cb44e3485b8b7625123a5c12b0e9521560948888887b1bf421e414b8876052a423c12910ed20ee09492c2907310ec4e848298e0226ca40ec6fd13511eb637f87ac81d71c1c07547e584ca090a3e9c707261d0cee195833a8d071bfc34146818dfe1a02078c12901e103be09480ee81db04a407646dd8df61b7236fc6fb0dbd0ce61958338866f0cac19b46c78dfa1b1a040c12d010101f6096807c8bcb1c042f245eb8e0217aa05ac12b016902c609580b0815f04ac05740b3825602ca364c6fd0d911b3637e86cc8d8b1bf436246cb8dfa1b2a1b4c32d06d10dae196836a86db0cb41b645e78e02179a3bcc7d30ef11f1641487e48efb20a43be40078f8a001a3dcc7c50f711db63e2876c8eaf1f143ab47358f8a1cd23b5c81d0ed51d5640e87548e77207439d4733903a1cca3ffc8550ffd1fde42a87f6902b21d440a47e190ea1f823f9c88b0fe51f0e44587c29037225c40d4835908e21723b4c8470ed11ce64338738905721f441d473190fa1cc2412c87b10b5208e43d88388a4320d4290450190561402410c8250a01207e41185008f9f208428047cd903e1402184c7cf06111c7e3e68308800f1c7c003470f8e1e001a1eec32f07b90f8619783e0822b049c08a4117824e045a03fc12d00fd0466093811893930ef44e449c58e062712316c7050c592c2e3839316810b04d40424987825a261a4cbc4a5132d1ef638087bc81ab09ac06a49cd87962732583c26b2605020e09a8082810f04d4043410182620402091c12f024517de38485f68d271c1c34946f78e061bda348c7070d211a3e383868e8d1b1c1c346411f825e047a090c12f02411bd638186f48de71c0c37946f18e061bc2369c7050da526ee09a89ba859b0b3499a4b0183e21ed40c64af78d821af23e8c3090a022df43e84af18a8a176a575c0f501c12b9e542878c8f8f1f1c1844ae186121f4c3e84add83e2063c3dad2e70f69211608180e28383148491a8844837706ec18781c08e7f00bc39f49e593ca16e43204ac18bfa14ba4f2cac10e0e1c0c4f24adb8dae21fa3a1c7c50e851d0640e8740841f0c94190820f0a8205ea527ca4f1c6925b65a3806512d92b063838703158249440d54ac18c7a190c6424a219ce2288474a4aa1845209dc1004a498cf2192250cc709143229242a8854d19912926384870719ee153c6654881891e0df23d5c7ab17f521a63088c428f571c1c3818c370c7e30ca3cbc84710d11e3e423888087bf0c84189824a841f1eac2a2898114920c4c19281bf0a8e15042948ac1041e1e3c3cb8e83106e0e6c738837d07be2a823cbc5410a8e1eac18983250a8a06fc52489811582083c3cb878f8e0e1c0c7158e33106e2b843c74aa195821eac2a2898106260c940df85470a822b6c3cb8aa11d0520de384870716d230cc2a68c308f2f083c56087ab0a8a2604524840d06260c940df87030c8208a494887970f8a20dc56e8ae111c21482570c7090e0e18f42da8c5295bb1c1c3818c370c7a30ca56dc7070e0638ac7198e350dae1e3e00c8c5b0a9a2dd2107cac10f5615144c08a49081a0c4c19281bf0a8e150429585290e0a1c0c1cc833f148638ac74186410452057c3cb878f0f8a21f4425879d0b824a1c36b8277041d2b063d5854513020c4c19281bf0a8239fc550c347148529261928541064205ec52443df89260f7a524c7ab0a8a26041a78313064a15140df85470a8214ac29487050e060c846248a391c5639fc74186d70c823a145248244951b25240338b0893cb279467a4a438e0e290a50cc7090e0e2862524c6b705360f7a521ca4314922dc42a58b66930306b44c0494f929e019458b4781828e177e29085df0f01275e384870313ad2a2e4338844950b21ec3c0814294e748ac3eb487f8d4648fc43f4a438e121c1c5214a719c5e390c1198dc894a3057c38dc0070e361e52527ce4b04663752525c28b01f128a634c8c9a941b1484003871b106927fe67e8c330b6e33da3d5c5470f552796640863f19e519f65148db70cfa08dc70d47ab8e0614ac294870513fe1ad422b86b704ee0c941908313036e36346d683df0236124c14d8d9f13ca15141228d951b4e08d494a81af0f5618f464b47c18e0e) (q (ReplayFast.packedGroup 6 0xc4c950812325b2035430383270c16091c33e8a3b0356216c1de83e717f60eb41b7834b07d50f9e0d5851706424b64284831302461c240da8c830b6e36dc1a58641191d0ef630583130642091c33e81ab0c0e1c241f283e7077a253c0da85b71b6e1906500809f16350ef60d58705180e300432086971d2903561de80190e121c14293852d0b4e359410787070e06146c28b85110a12102c49080d5131630f461f8c410fb6310c1d6836f068230ec2b78c1d0d2e152c74247c18e121c1c3e085b71a0e2eec2a88cd081ab144428b83bd08160c8496c80190e121c14293852d0b52146c04b80d51a420d844a6898b1485253673a83f51d0124862888517077a102c19092d900321c2438285270a5a16a428d85090626180430482470856025c5838d2113160d843208a431d051f7664485b717f91f6e3848703188630f42da8c2c8bcb1c2438185e5182d1e7e00981428eff009c5b14613987e31043098bf48df33a447358a468cc706cc6d545e58b6a30421dec0190e121c14293852d0b4e359428d85110a120c6c18985fb0bfe17f42fc85e5072e125414f8aeb0efe146c284832106260eb412583bc8bcb149c38287090a5a169c1c885f90bfe17ec2d48d650656064433e831b06260a7c38287dd035617945fb8c070d3227f46bf87211acd17964c08a3a877b28dc51642dd851201ee0158b008033359429387050e1214b42d385a9003239b472e83911ade004403d82dd1c5e390c195819106fe0c8418986631d1609141de8e770c0e3a34144928a877b39743838705077a0fcc1fa8e87082a089410185e4877b0f5c72e833b077a1f6c7468de30bf61e7a331c3270c0217e473b8e8d1d0e0fd41de45e596c2382a1dec33b0fbe1f6c3dc8de303e227ec94c42dd9aca00647368e5d0bfe3a1c29387050e1214b42d383911ade00441bf860b1cee0fd411cc33b09ae08be1958520838f348473f407b9aca149c38287090a5a169c00c8e6d072235bc72e801106560dfc53885ff0c163a1c73b83f5059d00666b28d2b0e0e1c0c37c85110a120d8c196807b1c5e29c430286090bfe3a2c7468e87045e182c24a8e7708d208e416e8019016e314468d81c70d8619e457088590bc90b76117863f05ba1c2438387050df2313468c8d1502ae071c3618ae110b220a42f283bd1b8501ee1b18d650e121c1c288850900f618ec19386010c0a17e473b8e8d092a390c7438469124225346e482e10cc61a643d592951a2a134c1e08d990dc1198e170863b0e121c146498d170cc60f04686882909a6213499486e09b931c1c38180b71a36184c30881ed12e34a4c94c494d9aca01ec1938e770c023a34234851106c6142424a87090e0a149c29685a90b4e1c0c4a692a112e9253629387050e1214b42d385a906c601ec6b283271cee18047468469129a181472185f91d0e144428484950e0e1eac9508970929b144419385090c02125438292a112e5248638387050e0631446268c4f0f571a64947407b8a4e1c14384852d0b4e16a49508d651b4e146c1b18509075a3a2c19083130246092c490807b00ce01943d54921927a253403589209b8720bc41585589b771c6c0ae498b8366262a4f7c7090e0627ba4dbc1af136d367e1bf85ac9b3320a444cc633113136563a48d798e4602d23eac7d506112fae01c836c97d316e438487070e06314c2da8c5a97b3059c71749ef97d227bc5ec4be98b721c243818be90b6e2faa614c57f07220de250cca430b7228624ebc7090e06275c2dc8c230b6a30a26b3c02b03152d760cb89fd0f162d726b2c20f0e121c0c2bd85d89a8315ec2eb4d298afe0de2690c5310f75347e2ea86f69a2309a43484d0b825a208440f87270e4601fc18180b485930404164809699ff12fc161810099fb12cc24d4cfb8c124b8a67bc44b08860d4267acd971b32147a679c60709220fba677c6790aa933b60ff81fd04ee08a49184bc1850e2f02675cdc51b860ca2673c5fb18f533960d78c9699c706bc9544ce1868626f266fc41307b933666f3818c81ef06b407b4cd3846a0572666c23d02b9332e2068caf87e60fb2655c49116bd2e360c88b8c994f08dc0f84ca3858e07541944ca18d82186264fcd671aca0ca264ecdeb1bd20ca264ccde70315325e11a8158992b08d40f646198cf21862149c18b032205440b0815a81ef03dc0b0832d255103de01c832d01ee054210ac609042a0a4a648c20302a52ffe11a815d02c22ffa646c7970f252ffe5ff8152990f08a40ae4c8583220632640c67f0dbd31fe3f4836a98fb09ac0bd4c7b843607f263cc3f308ae4a625edcbdb0fdd31de0068ef698eb3b941438f0898df08a40fe4c6da4d61c5a635c6bd0d6e0bc44e24c69893e0cea633c2690d1d319630383ec8c7318e419b4c6197aa1e2262fc18d049b1ed40f74249849a0c341244c49850e49fa4fbc45713ed311e30383ee988b19e411e864896e3057c32581a716e130c60b4815c985710141f74c258a7a14ba610c6072589120e23b84830a3d307e8c381ad20652d7e30383f0852b03d457580dd012a026414a8299025e2d7a60dc70d066d306601c832d14192ffe10181ec92d325a41b44bf385362baa5f8d2d525312f9e0058f2e81f7037409880fb0a3d2f962fd85330a5d2f763a087a2972f08dc5cb4bdb8e42062a35dc2610fa11ae635d852d0d71) (ReplayFast.packedGroup 6 0x2dc2bf85e51c1e35947438325063630a40d287ab1aed0c861cc866313850c4e1938e79041e1c0c383866b081a1c14192832124fa378c1f084570d6a38c40ba81af0df1071e32385310032359410787070e06184c284851b070e3a2c0e383270cd639dc20683f507ba200493d925506261e7a1c3c3870032142432385310c26146c195860f041e1c1c3818e83064e19ac73a894d081a26ca288c40d166d0e1e30980190c8e14c4284851b00260cac12f927b24aa0c4c3c08b6b0286080c0b081671a92183c28b8511064e102c71483f5070e0ce41a987c08627184c00c80b70c8e14c4284851b00261c24382832506420c6c1898191032e16b41bf8391067635ec1fa8327193d146e72c8e63064e1fc472b8229065e27f46ec928d1c3d14263238531016e15fc00c8d650e0e1c14381851b0a2e144428486111cba396433c8cf5006206cc62d88dd0dae27f473387210cf9184630980b71aca1c24382832b0c22071c4fe878b0f3e06440cb85ad072235ba308c98b0c8e0cac309923d151627f43908531041e006405b857f0bca0c9418d86110ea230a40d28d6b0f57065c4f747518e0a1c0c1cc89c31b463a1438ac0310cfb2c5c35b46118656184c91e8a8b13fa1c8405b87090e0a19e45f48611138619f46d78031031606440cb85ad072235fa33ec7050e0e316430980130656183c05b857f00321c2438185170a221ad4246836f081616b461f81910c2e1e02309c6470a62083c00c80b70afe17946b287050e060c94190831b0626382c701832b0c2638444fe923d0e422a2c704867917d2362401881b3031e270c13b86b72611191e05b857f0032083c2974613841e006405b857f0bca0c8418d83250626380c19587070e060c9c3358e07081a0fd44d945b9836a056a1c3c7070e0a184a0d5c40b0135046e3888338816f00646b2820f0a36145c2888509064a0c841c385b9016e15f408d81731a420d84297853708160eb44c58a190fb6253472c411b8e061c1405b857d00321ad422b83870236387c711832b035648f205bc5b9064a0c8405b853102e61eea05bc5b9016e38641c38019041e1c243838703064a0c847428e3502ea06bc0b38a4316de2f245ba85b5106e0cf43358a390c7a3a522dcc0b7070e14e400c820f0a5e15f4733832b13fa376432385b9248239cc01c8325064238d40d7818b032205ec0a846478f76058471a8641835e056a2dcc0b70032083c29c852f0afa399c195923c835700e4384870524821fa41b692650b7206aa1c3c0b70032359410787050e0639b47468e5d0afa1adc35a827708ae0e1c70585e58a7214ba1c3c039038e0e1c0c8871503190e1e19687090e0a497c2d641c79aca05845ec81c6816f0e1c6b280b71302369a1c3c0b7070d0f462f2818e870f3594736838700720cb438487050a4227f43f6872124ca06ae0d5818a870f00e419689fb248502de34a8d650e121c1428d85110a120c4c05b86d7075a1d44091898b070e16d442d8c551b5a1a5c193849518950e1e34a87050a2214245108c35064e1a5c24a8c2e835706446cf40b7870e359400c80b707a20c9c189851b0a120eb4091864703e606ac3a886411b1a36b411e8d828c8f0c4c190824b03f919063818641151a30da320c7030b7225b21e8c3130032359410787070e06146c28b8509064a0c841e883ad02464b64043824b131619ac61b8b0913d225241a2806713ae007469a43df86861f3a1e8c5090032083c38387030a2e19b421580190e0e083c381866d1aca144434a8509092a1c0c28d83ad131627946288e7108d239ea1c3c0b7003208041ef86950a221424193849513e216e40d78640816f1a5418d8313053e00642888509016e0f4419387f1092a08a41c345e590fa1e8a1c3c3871c76393c144832b24d902de31d83210626091431d86d7016d0f467238e71051238cc0d785e507a10e1e00c87f1041e1c0c383866b081a08a41938d650e121c1401c83871cee38f41448add160207c42dc81910f6e16b43f6837f01a90e1e01c8469070e390c1f088050fd20db42dc924c8c830f44711461197d21c24383870313fd04760d7811c87cf06bc0af43db88d20f821e8c32d0a421fb44fe872100721c24382896906da0dfc4fd8c850b590ef6323879724f9035601c83688033006406a8d6512a102de33e81aa8033035438387030a2e144400c80b718b60ef419385f907a10ef606a8e6300320354383870318b602dc28b8511077a17fc30583d19cc2102c43443bd9c3e0c84189824507a238e200cc0d500321c2438387050a2e14441908313077a17ec30386010c12091470f8e391cc6102c73082350fba30143088c06877b03547338019077a181406a86d71cc50ef619083130486035400c85270e0a1c2429685a70e0e1c0c1de83270bf219bc1f387ab149e0f6c62a8c530c8238e21edca4f081a083c38487070e0a16d41ed8c59186a0cf42b78c270a9638ac6e282331c7d0f6e2da87070a22142434b83db189a30cc1b784948f5739146e682331c610f6e34b86110c8238f4197929b07b5190634b87ab1b8208cc71443e7841e1c243838705180a300c60385b517f60cf42b78bf90a963a1473a8e811c7e1a5c3d543bd8e0a19f460383bd0dae399a1dec67d1d2a391c5148e3281ab006438487050a4e14b42d485a71aca146c28b85090642))))) (q (q (q (ReplayFast.packedGroup 6 0x1a446e48c669c231b245aa4e0f803a02d268fc1310266347a04dc6270c4a026a3eac01b039e1f52705c33d159526ae1008667135520563158ac68833207c40a84189c1304bc09880c901861a6c5374e07826a04bc49181d316512b560978131165602fc5564a29825e04c45144ad3826a04bc49183c1076a2ca42e58b22930b04bc0988133130a02fc4cd4285826a0494098813315522b54569891b131e2b4413e82850dfa09840e983c115c221642f34b5395a602f45a94e03817a12c45aa49a7825e04c409989a7017a263a6fec323062206e26fcc09d04aa2ecc08c4df5825e04c434e869910f937be09781310d2e28a65148b2c9bd718a43494de9835e2f026efc26304950a4614881fe9bab0cbc1958f2a9723065c0a1476780622e42067c767019d37460d985be9b9b12e40804dc98de629c437b4dc584de18ac3494dc3889e102a6e0c02f000d36ee01a8006906f00cc1cd836d1b4e1f9c00b88368e7b0e6c0da873c9b6f06346fa814687c317e41f04daf8c0236b62be86be8e131c240c74dab86f60f0c1be4da98afa17ec36786bc8f0720ac3c143c78b8e0f1c2fb4da7865a0e6c94b4da38f6620140f79299040636861f980989b3f13bc3794d9d9102123c5fac52d07e12d8e172815517ea1f2251dc3c30c0e28ec3038b5f16c60fba6ccc58306f935fe197929c86e335ec09a813106e20dbc6cc424f8dc6093a699c3551a610dc6018837106f20dfc67a8d7f1b420014000825f24aa0cdc1aa8d3286e304d409883711b3301746904d8d8056353a6bfc5411b3214cc5f2852f0bfe144c2858d7f07ae3632690c02b1a4136661bc837f1afe115c67a8bd9006236a267ac5190a161474289803119e936366c4849897b300045ec4d89826204bc18c8311179118460b286109aff00c46bf4d83826a04c402d4d7f9af6367424780351b0935ee01c80311b3535de09a813100b935be9158d6b8466057a6b2c039006a37926b0c0390056358a3b7c0ef022a1dec3b741c78026071a6a4c31f064605d221cc0b10e460ada17cc2f905f610e43ae4d358bfe07f2695cc6d03e134860188d4c9a3f0fcc04d4c9186aa19e419c8c910ab134660d081549a2b08645984d0d9c4208f46df4c258a623092683c26325c917a60e983c10bd11c96130844101661c9403f4ca384ca075c0bd4be989de048a090c60b02424b5c10041218c160bbc5f4812109c60fc2649c46d2531066e0cd819f054d0b2e165862c9923135c41f4c8f8d9e1ada644c22502a53216223868c99070fcc04a4c5981ea036a629c3910342017a626c2f709de0482625c3f3012d310e17886f4988314ec4294bd987ea2f6240dc4e10d5e1bca238c81b08e130fe17886f2987b0e0419b4c3b88d24a6261ac355066d30be03b8022984f309c0114c2d89d61bd2613c7350fbd301e2758d1e98071b5435f4425884a0fc2600c48d16bd2ff61cd836c97f309a468886930ca20f825fac26517bd2fa617784e902451cf61b6873d00e52f7e0ed82c1054d2f76098813325bd2f665ec833a97b700c40034bd99ac24a625e4c29f01b52eee098813301292dfe30583ec898316a42d582cb09821b4a0ecc3c70b9e07642fb4b758a52148c2d785a9079a17da5b7c4e9023d2d8e2218b6189ca0ca259ec5430dc619aa59bc46f06d92c6e196925a962f08cc6dd4b098b0a0dea57dc26918ce1a4c328865b14592bd632e8c66951b111c3484a8788860f8c2154a718b0214f45f247d384e61f4a128c2d304a226f244ac4b106864b04365828d01e114260b485590a1205722b2c565112910e621c80b0949f12341bd4a478c024b3a521c53d0bda176a51dc4b509760fba51cc06100ba077404344058a1a03fc2028a378132025413692d8945b15f498040198032328a14ac019052903ee00c80fa8907006424149b980322dfa28fc01913710ca600c851e854f006419442a5854a0c2c1534a2b835e305a43ec87d16a928a605f8aae9443009c38e4a19971a0622500cc15182e1a5c607485f8c3a4a64404885e93ff1ee40f749fb8026177419c49f18c160fc24f7c2e30dbd260e52e809f1305279655f8b43017a32a24f1c49101b9275e5ef8a87017a2be24c5ca5715f6030c57a432580ce0194192498186ce28324b8c16902b525b6146818e92a308cc0f6494f8e4206324a6cc6116d1252626b833892430cac4fe48998bfe14ba43eccb9017a2b52107c02f041d21a60189242906f354c03847f188de49ca3eec1672551177e2ef81448fb711ac94c47c180260cda38cc0130e3107060e089c28f770fd419c47aba4fa49ac0f647a58072278a3c0c03100e11d9694f92908ea3104c5154715891e0dea384cbdd00e51c1e5928b0f0142266a382c697165d1c0e20383ec8df306cc192467d851249b2331c2371679191e31d86dc8c8b209412f463980260cea309c16702b51846009863887a300e41e8451b92e207ba192c0390649145e91d815a8a13376442043e18a6e14ba1c3c229040607f21b4c16119210c9e2bd852e864b2f6c1b440fd9a321a6465b401981fa0062190c37f066d0c6e44c85e6862719e4322420f820a01ca0e3c765066d02de3d2818e8033083c38287031aca006405b857f0bca191c29881c70a6e3a1c730832b06263a3c91e924115160c6c19086631b561c54748431b838e191c29b820f0032) (ReplayFast.packedGroup 6 0x280459682e100ca045c3be889b0dc218ec34780f08b0f1164097813101be37ec28583190a260c4437a80890da6161c2db8a010d3a18b232dc603084e0fc2316ca010d3631722dbcb571be1161e097813101be37c42c38b5718a1161e097813101be37c42c38b571401161e097813101be37c434c8b57189d07ae2bd8c2481e304bc09880df1be2349c092813319722abc50a8cc1094a19e42208ded08c217b465e408981da04bc09880df1bf604cc30780ef011214ac29685ff0bf237746fb8289164e284c65d80f105c6136c36b8cb51be20f040fd85d9109a069c3bd8117022a00c404e8adc811303bc097813101be37ec04481eb025e04c406f85870a8a37c40d9876f18a1161e097813101be36120f5c1eb011111661918311036d07ae097813101be07ac2a28df083f7074c2f341eb86460c4457440f182622aa40f58be10b36167465c8ca909620af402080f083d704c4554812f01be18b415c803f0b3232e425880f18d9a21cc078408981de14dc076812f0262037c04481eb0a5e16242c5862d17c10226077853701da04bc09880df1bf60c9c097813101be022434c853706460c446f881fb1bb606e40d78c4f0b0e14ba044c5370c1e04bc09880df1a4e2b5c2978089108e3472044c12f0262037c09a858d0b1e33a403180891aa107ee0f586990a5e04bc09880df1be211640fd817f0b6e2fbc2c78d1688b304bc09880df0afe35946f2813524ca0db41bf85b51a2e2b442c780411c5107ee097813101be15fc6b2832306221fbc390818b03720644097813101be04d46278a970b1a00fc71441eb825e04c406f8cbb196a14bc2bf857b1bca37c42db85b507a103be29b80ed025e04c406f8dfb063e0c64191831101de07ac6ee8ddb03f6116434b88770a5e15fc2bd8de51be206e423481af0cb6305243bc12f0262037c6fd85451be21dbe36b85471bed196e7178c9c8b8f3044609844108c111666938519063e04bc092813102662cbc5588a17099e129422c85b30af6309429785430d22330c2208461197e171c2e48cb11c46305a230c1d3078221da22ccddb06460c446f881b9145507ee097813101be376c0f58ddd1bf603b407785371a4e0c7c18c832306220a0c13d869d0d36233464e845908d211846f2857f0a5e15146f881b90ede06bc2a0813313d2146418f8135024a147419185f718ae25e41e086bb18b6189c348865b03f52336097813101be37ec34d869d1bb607ac6ee80ef063e0c6419181ff1c5e086c6eb876f0af630946f6817502ce2f423b7cddb06460c446f881b9035e317235dc4410d750b7636b864a83d704bc09880df1bf603bc18f831906460c4416e89031c620a24015818d0f4249ac9208323062215fc46685e503d6150c6f881b91bb606bc468923c83d737dc65381e7063e04bc09883111bb6091411a8b0f18e607ac54e84cf05c60ad4252876e919b00ec18c8323034a233491e4903825e04c406f8d511206252e2bf893587220dea481c31f06320c8c1888e3085bb04bc09880df1bf60a24076831f06320c8c188862d05ba38cc6a842dd825e04c406f862d007625ec16e8de48c5b064409a813100c63544021803f154903be097813101be0c7c18c8323062214b42ff85f90bfa377464e84691bca03bc1bd82dd83220e446a881970af2375a077c12f0262037c6fb837b0722354416e82371b6103b6097813101be37ec09a83190a2625cc4ad896b0da603b431085ff01de3772076c3190a2604bc09880df1bf604d44b9895b0da625ac07680ef03fe3772077c13512b604bc09880df063e0c64191831102660a244918935120624544ae894b099e16942cd84a505c60ad44a989590ede03bc1dc8993013a1dd464e807b0fee11a41c240ed8632144c097813101be37ec09a897312b61b4c4b58d27024a0c8c099862d12ea37741448923126a240c48a8955099e16942cd84a50876254c4ac83b9044a1f3c0d292c1007603b24bac3190a2604bc09880df1bf604d44b9895b043a1b4a4b9c12f0262037c6fd81350632144c4ab897505121a646ee89730da625162ff894492d70644097813101be37ec18f81350632144c191831112b61b4c4b58dd7032e35440318e33872238c66f2846913263272717c1ff0c5a0fba4b5c3190a2604bc09880df1bf604d44ad86d3032215e24a9c9530d3a25aa4bdc51d0a260d8c1cb495b92b61a6c34b895c92b7256c34e897a9c57379c6b346f987361be25abc1b31b091c16382869b0d322d5a382c705164d38a60318d509c4701a46c24a5b8c3e296a6bccd79103d387e098812f026625f421a844114ce19545364a59837a296270dc015141938663b180b49c2304bc19e83a9163e152c73449ef89b627ba087c10f0782074c3e8830901d21d344bf8987020a02c2087c1d3021d10e60e9844104c20af4708810f821e042421c4e11857a12c41e081d3088209843e881070e95383e0978b2702620b8c16d87710cae31c26e4c97f087e383a633c519025e097412c8aef161a18ac3e947d58a320c7c097889d11261b7431d868f0c1e189470846558a32142c18f83110caa1a446e4868e8db7195c3b846c984ba1f522f4c12f026202f432b8771026a24a41e082af0a320c7c09289b10d22319c7018b550d7215243078e930d92223c4488633104e1b6c2f446578a32142c18f83110cae)) (q (ReplayFast.packedGroup 6 0x26543a787730eee006c3918b9901621f4c08381170dfe0c2217cc13512ae02345f0803f039604cc509812f164e022425885d9022e1104130883b020e0be22ecc60f026a255c0468be10396050465a86fd017604cc50980890a320c7c09286931c1e03ac2b38b99194a09746e48308811b183c05d813512ae04cc509812f164e022428c831f01ce0a0c37e84b1056a0c0c0e781d3173232d4075859d022e32a422083bb00821d74046877302121c8c05842b581ce0a0c258813512ae04bc593850b0a3a050465a859d19520eec02082b50e4e1fdc03e838500ca019c1b18c0f195a173c1d642b5826a255c0738283028232d42ce8ca901761dd4079414189621bf405d813512ae04cc509812f164e022428c831f024a04c421c83c1022e1a4c70785490f7a215c42c86330e9a2b842ec8255173203b43e98657194a1dc421f84db1041039e05d813512ae166c2d28cb51952010425780e70eea1d72073c13512ae0f040e9850b0a3a1c9c3fb8633130e0e142f3839b06c616cc1d68cac817702240978b27017604d44ab813314260c7c18c851306460bfc18082b901ce0ad415e8be118c632e42cd858f196a188400d801d02822e64652860f02922c1c369817d0c121592310c13512ae0f040998a130a32020412d874d0876110442b8cb3022e17ac2a48dc482832f842c78c63026a255c0998a1311ce0c7c191801b003a00545cc8ca50e3a05243c4817d028215943108e0c8e871b341dd83de8dc3074c1e087a88d8704c409a891b155202240e581d31512166c30c469b8a160c4437a86f30bf21552342c5991bdd16de1e088750f7911661dd80410f9e1fcc1c2409b811219fc6d4860f025e04c409984590ee2026c097813114be0b8c2678135122a261428c831f145237bc25186c5110e223c99486330dba1b7c31d85b30d2215243de8aab0ad216dc53a467f9b52183c0448519063e04d409781310266030c064890f12fa11643b8869d099a0b5c3168a6f05621b1c443888f265218cc36e86df0c7616cc34885490f7a29ac2b485b714a918b60998131013508360978131011236a422c877114d20b544d3860f024a09f46fa828b0c4e2a6c12c89bd167e083230cc12f02622b4405e8b508b3f04bc09880890a160c4437987710a320c7c34889a7026a17b42b485670c32167c00d802112c91866097813114fe02f457745c78b0e171a2ecc01b04ba02040738ae08b8f146418f8691026a255c0998a130bda15a45cc85b78036167e6a58d470dae350a2c3c51d064617e434285f70aab15ec96744598a160c4437a86f30ca60b3e2bd83e0822f022408b8cb685070224097813110f909ee16b86dc822f04bc0988b5281db0224097813118e22c3c05f8a9c81bf1464289840b1775022608b80890c0e04bc09880df01da35442be86bd07de0fcc36089351bca0cb46d48df30266024c101825f104a187208bc519026202246d48513026603f6205809481e315f42cf8b7c81db03b4097813101be02246d48df30afa3784195801101e20dec1bf82ce81e30c7c18c832306220fcc1fa8c47193903be298857d01e103b6097813101be379401680ed12d204bc09880df1bca0cb46ed80891b5237cc2be80ef0322065c6eb81171bda20bc93e882b106a09ec6fb8daf0dc603f213dc67904f6178c2aa81691a7109ee29c85a90d822e3c30c41178a720e642be83230622045c0dc85ed0a7a175c2d486a50bc9045e1cc8a4301fb36141cd8df081df04bc09880df065a48e407740ed825e04c406f8de501da376a078c5ed184a03c435285a681db04bc09880df065a27f439080ed032203be3b38d8481db04c419689fd005a04d4076836501de010c4f040ef826a04c449c8041151103b6097813101be36143908743035a01c402187668113142c18885870af603b413d808881db04bc09880df08b203bc2c38dfb0a32142c18f83190a260c443698df301da37dc379868f01e237b433c80fd1a3503c62bd85ed0a7a1762076c5870a8618ec097813101be37cc18c85130da603bc6fd84590af616cc6938519063e0c8c078811701da17640e285ed1bda1a4c141828902fe377430285e50a5e376c0ba8dd70b2e27ca141c12f024a04cc5938a13197232ec65b82e309b61b0c37082610cfd045e097813101be04d41418ddd05122c9c08b89568507150c097813101be37cc2bd8519063e0c642898323062218144d585e5184a376c64e8dd71bda05d40b38de108160fd45dc40f18a8604bc09880df0af60c7c1918c0f0512377430285e5184a376c6eb8ded02ea059c5b640ef8632144c07786d301e103be2c3857b0a160c44077827b8de6150c1f040f1825e04c406f8dfb08b204d4078827b127e1a6c4a340f18b0e1164097813101be37ec285831101e21bcc13d8d851a4e16dc302864d1bba0a2414145b78a8615ec2f28dd7184a37b46f0832b0fba376a141c5b3025e0494098813315fe276454784cf00ce129460585cb0b8d09ee097813101be36140d68dda822f01946c240f18b6603c4097813101be37cc2bd8d270a320c7c31681170d1e1a4c2a185ed0bb1045e0e2812f024a04cc3b7828304f61a6c5298b5b1a46133c03285b7022d1dbe0e2812f024a04cc5978a17198a330c267806505be045c36185b784c22eca078c12f0262037c6f98519063e1b5434e84cd0d2e) (ReplayFast.packedGroup 6 0x234534813512360c8c1888065152e06f40468131025e29a409a891b00ce2b0c0328a97011204643b8814101d22aa42d985cf13de0c6c30c4119826204bc0468a69026a246c1228ac30232019454b825b8baa37f208cc08d026209145618283021e04bc2788aa905621bf40748a6905aa04cc4c78135123604946fc8a9f0cae045c130871f06121c9c3be807f0232007404f8e0b15710916098808d0506043c2548ac7025e022425689e509e22aa415886fd01d229a416a8133131e04d448d812500ce37e454f8657022e098438f87270ffe01fc03e801d00762ae44e68363073d0506098808d15520a34044410f82620234554828305621bf4074812f14d20b54099898f026a246c0448125021e1a643b880bd1586019c26c8df90d762a7c32b8116817b1a542858311025e04c40448283011a2aa434c87710de61bd42a185b30a320c7c05e85d107c20a14349864d1849043e098808d15520ac437e80e9025e29a416a8133131e022428c831f024a1b2c443889111264ca4570825504c2096454f81171536195c3b884db0dba209c31d843b102a1a3a074c131011a2aa40978a6905aa04cc4c781351236022428c8125064613fc27c83bb07820ed44f28619158616742c485990506029c05e86cb11262b8412e825504c229fc54f81170ad20f1c5fc40bd8112142c097813106221a5434c80bb8ee2172c37a408d8112023407480bd050202ea05ec135025e022404680bd125204c438086fd0c322d542cc859b1686018c0208d2481d304d40978089011a02f4494850b02620c440e581c503a6262c58286190b16166c07485cd0dea1bdc079c6010d7903a609a812f0112023405e892903a6186409881cb131616745a1859b1c060a0c1578705103a22443bb80f2817704bc044808d017a0abc4d3812502620c6428980bb09e613dc21a843b088210fc5a68b4b022e2ce432a8c670ee22b843ea86951bea189436940bb825e022404680bd134e04c405d825504c2096458c8117161a195c3b880e70506380c35c8df5103a2244443932901d2134c5a6865d0b3e17a430c40e9826a04bc044808d017a24a4092882707821b7430c863b0b3d039e28c83190a2626c43138daf0da502ee09a812f0112023405e8929055e269c28c81250262147438f8ae1137a0c243fb863311264b046e48b3901761b2407380e90fa2380c25789e50b3218641b085490dc103a6044808d017a04bc5778b39026a24a4157851d064613c407485e70c3215ac2fb810f05061b2c38285cb0b9a277c5a2410f826a04bc044808d017a24a4098859b132a262a074c4f1025e022404680bd026a24a428581310a3a0c442d9839d168a0eb41b1857f067a0cfc5a684d30ee21bd437b86010d7a03c45a180410709039e092808d055e26f405d8ae111261c7c3198727026a04bc04480bd1252142c098831101d201f4278803f0082262c4f285a50b3a0a0c30c86cb03f61a5438285b30de902ee09a812f0112023405e8929055e04c41dd83c113ca18642cc859d0506262c01f8894811b022418f8135025e0494098851d06460c440998b271426255c05d808d0282096c08b86ff0882039c29b8da90d361dc417184db021e32d417c85490bee15ec21c8cad03b20f1c60783e10a5e071403285ff1bf209140764439824a02240978b27026a255c0998a1304b6045c37f8441028202ec09880e70a6e36a434d877105c6043c65a84db011a0ed403380e903962f842cd82830962209c44886cc81d31c7c3e8872701d201f2073c1331426096c08b84410dfe050405d813512ae04bc5938089024a04c418c851301ce32d421c81d30782043c65c82e30216041c16f82db0da61dc43928c0f01da15f4352801b003a2e6465285651945039e0978b270112142c098851d06460c4407382e305be1dc460785cd0bee1bd437b84fd8a7e0ad63008a2c81cf04cc509825b022e110437f8141011a02ec09a8957024a04c428e832305f215242fb80e715c20ad44498be1007e35cc0318599050610f625886cc81cf04cc509825b022e110437f808d017604d44ab812f164e02240928131039607145f08c0f01ce16742e6828319521dc425886cd0776136c1ef42f98dfe10f43418cb910f2166c57081cb17c1096e0a0808d017604d44ab81331426022428c831f024a383c12d8d2d0d2615243708cb501d62e6400d8d4484b702247078141011a02ec09a89570266284c0978b27024a04c429b8da90d361dc437d825b196a074c0878ae109ee10ec4498cb30d9a189465c425b825e04c404485371b521a6c2e387708283023405d813512ae04cc509812f164e02240928131060a0954130825901da045c63186570ee2136c0a086270c560a0c65984b108761b3442a8891007e01044138be113ca0f042ce8cb4828304cc5098261022e0954076825d17320c0c28c831f0632144c0758afb196a1b4c0a08282811b04cc50985190632144c30782f919721b4c046825504c203b457d8116811b04d44ab808d17c2072c05d813314260224092825b09fa13dc2208995022e1ddc707830884b70c64289860f05f232e4369857d026a255c0468be1007e072c0998a130a3214744338ca50bb213e4255825b1966006c5cc83610816181c2b245d9826a255c0998a13011a2f844338ca5007e072c30780bb025e2c9c0448519024a))) (q (q (ReplayFast.packedGroup 6 0x2fc25280c31246266c59580bd018a1f4c34980eb163e15240588b29087e1c043de88571b92209c12a84cd0db603b2062c0bd011a022404d80bf025e030c59584a502621474191860f0a6e36a434d862d0ee228a42668def057a1b344439329018a0bf470386df0ad216cc2fb40c58c1e026c044808d018602fc0978b2b0c5a28a415e84a50d9a223c3198887265204c429b8da90d361dc46f784cd017a04d44918519063e031417d86dd0c761a442a48569016217ac59440c58c1e026c044808d018602fc0978b2b0c5a28a415e84a50d9a224c44881310a6e36a434d8771017a1bec29b812f0266266c09a89230a320c7c0928323062237245708b1f05c215b457f86910bf215540dc40bd811a022404d80bf025e030c5958133133604d4491813115ca006c05e85371b521a6c31687711bde352a05ec089011a026c0618133025e02fc4cd81351246006c0e78b2b0a320c7c098868f0d2614fc05880bd010200fc020898b164216942c8930114521934328864f0c021c143838dd2817b04bc09a8923063e146434980b10a9204cc4cd801b039e09743a4874d0e46215c2f58b290ace032c58f40b187820efc5948567163d026e04680890a320c7c09a8131018a026c34980b1017a261448a810f01d20f041df8aab0ace2a8a074c1350262245453a801b039e03a403f410f826a04c448a8a75003609740978a5f063e14643498549020a0194547810f15561ef442b897f015d043e19183110bda06fa074c1350262245453a801b039e097418f85190d2615243a4874d0e46215c2f58aab0ace2a8c065c43f016902f618f8519011a026c3498549017a18ec0448135025e04c409980c9121e25f40748a5504ba073c00d80cb14d6159c2f68a611a8610fc1df810f0f3205b408b81199b2a01fa08bc12f02620c8c18881b514b1043e0988135025e243c1df813312fa10fc084c7c506b1032e09781330262022404680c912fa04d4487801b0f7a213442b93290196387c3b8869d04f5032e4bf825d016902c6044808d018a0c7c28c809b0d26152405887d3019604d409781250262261448a88b314be2aac55180c7099e1c040e983c10f7a10fc00e88570e9a1f14413808106b6128424f80111065032e18f8519011a026c3498549011204d40978125026204cc06580c9121e22c44be8a6b14c21c040e983c10f7a10fc00e88570c661d343e2808106b6004400387df01d220842508c6881d30234044812f0262133426487710caa299a062c12f02622b540648a6c817b023428c831f01361a3a058c08d0a320c7c09880b1155a026c07540b1811a022428c831f025e04c40648a6d0cfe03aa046c0890a320c7c09a8131011a2aa448d80b10396073c0e98a8914fe18642cb80bd022e03ac2b485870d2102f604680b1011204c455481351236074c30c80c50d860a0c0e58a890b3a2afc25683bb0b2e162c0e78a7f06060c1c0978a690266263c18f81250622110405e80b3013a027c0848a9f1596209c3f2889104961eb454d81f50cd214ba05ec08d01621b0c1418131026a246c0e58a8901122aa40e986190b3a2afc25683bb06020c1c0978a69024a1d6c3918343103e1b2c26c80bd1585039e082810d10c602ca062c131026a246c0e78a7f0266263c18f8323003a2ae42b5817a816304bc098808d14d204cc4c7813512362aa4044810f01d204140328067152e2b0c12d80c505fe0aac54d80e7022e11040588131011a03a40978a69026a246c0328a9700ce2b0c12d8aa901121dc40de810d05aa1d64994820c818b04bc0988089011a043c0748a69026a246c0328a9700ce2b0c12d87710df606f4086810515520b54099898f0a320c7c09280c5048a045c08c87c7056e4ca439186dd016618ec21d868f0c4a2b1a122c44104c21ca2062c131011a04bc53481351236022455480c5026609144c7420d86460c4457486de837b04c409a808d123604bc53480e9011204140878aa9018a0b54099898f116a049418c85130d2a09f436985370d361dc437d820d022e110413082b70e46386c05940e9821e03a4098808d155202240978a69018a0b54099898f026a246c45a81250632144c0de869504fa1b4c29b869b0ee21bec106811704c21c7c3938e1b00fd06f60998131011a263c09a891b037a2aa4044812f14d20314122c8b5002a1c74098808d116a14820dec10f01d204c40468aa9025e29a416a81351236146418f812500fe1d340de8245022e1a3c08c89b11b522a6c69782ab061109160988135011a246c074812f14d204cc4c7831f06221c9404e824b153d06f60988135011a246c074807f0e8a4ca43a68aa9025e29a416a8133131e022431d81bd022e1c9404e809f02122a7c56586dd0cce1dc20dec10f02620234554812f14d20b540928119037a0c2415682ab15122a6c2c785a101ce19340a041bd826202345548089025e1c0437d8d2f0c321dc42be86a50b260506329852e823304cc098808d131e095412c8a9f1536195c073410f81d204c40468aa9011204bc53480c505aa04d448d8283021e13c4256814102321dc435c81bd050a01fc3a282452652191a142c1330262263c09a891b116a007400a8c1b1cc909160a08131011a2aa414182b10dfa04bc53482d50266263c28c831f024a1d1c3a6834306121b1c130860f0d1e045a0dec12f0262) (ReplayFast.packedGroup 6 0xc7c191807f14de00f441086330b3629ac0e985b701961f442a48a550556296a040c2ad03962b8203fc09b0112023400a80c3025e04cc09880c912fa09842208135121e1bfc09282b10d962b8444881d30396209c535898b07761674531401d813602240468015018604bc0998131019225f41308441026a243c37f81250d3a133416b801d14de128c15886cb1122224c4138ae107760f040e58a6314d616744c5401d802a0b5c04684cd0d3a026c04480c3025e04cc09880c912fa098409a890f0dfe049400e84a114c616642d28a6b1316074c15686e115c2152c44e8a610dbe1b742da863d14ca0cf4533401d8112023400a80c3019200f416b84cd0d3a1b5404d812f026604c44be84410dfe0c7c092831906221f3499486dd0c7618fc31e8a5d14ce007428c850b085500f60988135025e243c1dd83c114c61664535401d848e182c6d68e2e802b026c37f808d011204d40978125026226142208261003a14dc6d48015017e1294491869b0ee21334075808d025e04c4044801d0a6e36a400a80bf0d361dc4266813512461294307809b130a110437f8125163e00f41bf83bb00821164413846f08d60d944488d7d1cfa2c8c36280630bfa28a42c7833f0a5d00f60468089002a02fc0978131003a14dc6d4869b0ee2133409a89230182129404d898504c2110437f8b21007a043c09781351246049459483c11af100f609788bb026a386c4914015811a0224097813114be04d448a8985007a005406388b3141900f609781310112007429b8da90d361dc40468a5f099e04d448a860f0136261413084410dfe049401e807f1556020418081cb150616742cd8aa50e8628a2040c131024a261409a8915025e297c267807f15560b8c07783bb01d21a14552407f83a60f04077403d811200746d4808d08be116c4c98e7c803b026c044808d130a098422086ff026a049409880b1099e02fc48a80a71556074c1e0801d150600f407784a3094228a42d28aa4807b04c40468089016202fc09a89151166031c70d8984803b04d4098808d011202c405f8915018e261418c851300fe128c250845b14522a94369858d007a006c00e8a74807b022404680b1017e04c409a8915014e2aac1e081d31166031c04d898504c2110405d810501661d7c3938081007a283200ec131116604d448a801d002a02d45518c1b0aca181c72940bb826a04c448a83c103a6073205ac1350262245428c851d003a0d84551407f826a04c40468089016202fc48a80a715560f040e988b3099e031c04d898504c2110437f81250a0216c470d80e700fd029e09a8131011a022405880bf122a133c04d898504c2110437f850b025e0494188816d017629d405e8501104e16c43b18891016a2a0c0e58107154a16640768a29014e1a5434b87d10ee20b7c37a85cd151d02d60b68135026224544c2826108820c7c191859b14521eb454c8149016a00740be856b1545041e09a8131122a146428e81cb0086020400e8aa30ad60d82076c16d026216742cc80a70d9628a205ec08d011202c405f8131017629d409a89150136261413086ff025e0eec1da83bf154a2a9c551859d0ad62a0c05e81cb0ee20b8c07680e88177022404680bf02da04d40988915099e026c4c2826108821bfc285812f024a0c4408b83bb076a2a9455385991452041c34a86970175041e05f8131026a24540928985099e05b408b83bb154a1664514859d014e006c0e780e90d96041c4468723016505b609884a3094228a42cc8aa4822f006c0e780ef81ce14042d8807e81d304d40988915024a13e41dd8aa50b3a16640538a2915c2224c36540b181360224046898504c2110409a812f0262248c52f84a501622b9400d80e901de0eec1e08b211652043e2ce898b057200fc3a740e9825e02c457281351246026c04680890a160c4407483bb07822b4c5908b290dee1bd42c4859901e503a64c2812f026a248c00d813114be129413084410dfe142c09283190a260c4470c889310b2140423384cb103a2c8c51486d30d4a032c59480bd0b9628b429f86f6819715343de40b1825e04d449180890262147419180b11c0e072c0e2898b15fe167459083bb01de032c2e685f681630234097813114be129409a8923013602244c2826108821bfc09280b10ee213340758b1f01d203b407783bb07820ed45908b29164616742cc81d9131628a457f82b90d960b8467040ef8112023409781310ee203b42668a5f094a026c4c284410dfe1464285831f024a0c6428983110266209c448881d14521b4c2be8daf0d7e1824303874b048e10ac38340ed8632144c34a86d31bdd03a60978135124604942a4856b01d103ae00e83bf1af102c6046812f0262297c25281351246026c044898508821bfc09280b1018a152406580e98b6e2ca2065c50b062217b42ae86f7056a1bd2062c31f064605ea058c12f0112023404d850b0622119426584c916462c9405880bd1652384437b86f50cbe19942be85e51a9102f628e83230b9617da058c12f09922c9427a850b0622152405885eb165217b42ae86f70dea197c51640b18a9204bc2658b2308ce04c452f84a5026a248c4c282610882142c18c85130622215c42788511b920d0c5488b1f103a1a042af8a290c761b4c0788c0701de1bda04dc08d0112146418f8135025e049409881330136)) (q (ReplayFast.packedGroup 6 0x27f417c801307e60cac1fa887b1b763fba18dcd1f07e6149c292900907ea400c657809701320fbc22480ff09020ae6194838b07420de213dc43909e2117c13d843909e20cac29084d70a620d6c00989fd0f1607341bf8ec116d2133418d427b84f60a0c21c833d0a4a0ae40e6837f01de1c54195923d248214c42ae845f099d157622f90588573149c2928da50571133e7f884a3851a48a2232c2e505450cf629385251b160ae60e6837f06f60de423a848107420ca420e84a2856f310c338427b85060cac29384f104f60adc00982b9209a413c4fe878b1bb214c419e904b02ce07f411481af02b10ae615c853108c30cac29084d71fb6026c758435b88c2410215cc32b0a4e119493e89fd208a49ac6ec838520463af40fe8165190d0ade19590072006400493e89fd1bc637647e7835b1ffa08cc1f3427b89e20adc13d904f00260cac93e852113fa20d426b878b1bb20ce415c861b028a1544298904a8573149c102902503fa08a415c444182ca057215bd0030656148426b85251afe115c1bd837f056e0cea1cec4b309760dea141c44105060e74293855d1a3e0fcc2928523099d157e0b384c88abb0fcc009832b09ff13fc822887b09f23fd227fc3f300260cac1fa903f10f63fbc27cc0371419133e1f6809907de108c20e80f501fe0ca424d83a5072617bc2ed85d705ea1a9c04085ac88b70fcc1959061208e40741fa905107da025c04c840d015a03d47f08ff7006e2e1c114823308b5132e11e84f8873b0e742208283099e13c4265832b047a14c427cc9fd1bb2057427ac16502ce3b02278c53108b3405c195852109ae1162267d047203a14c482b816700260cac0e689fd06fe1e2c266814313a23fda266c037000d132e298845f1fb5132611e815d191a2922252c5250a46129225cc205192912961af8561065213842eb44a388020fb2250d22b1999127e24683ee87470e8c233c38b06f1116e0fe902c88830e7429385250a463fec80590091b0e10e41f983f5200632bc206841d0846025c04c83ef1f9e02b425c823d06520e9405492a50eaa1e4c4358b70887314c4802832b087110d624680ef14760df21cec527050614c4220839d08b610d422f83f306ca412a21ac3f30869116e1ce853108b6119c22f80130656412c2138039000e149c29187ef0fbe0ce41a9835107322ebc1f8446786564104388846181363af21cec531073a0fd4233901a873b14c422d8461073a119e22f9054873b117c1ce446580260cac0e689811afd0e76009832b1fb611941ce880b204e4a64234846b20b2271c7f844658072001a230d04108bf059c009832b0fba27f4506878b0302050a22dc0130a620cac809901700721c3422cc09b1d6d1106298832b0a4e402480284412006109c6578438888314c4802832b07ea10e629084d701363ad221ac36520290e76009832b070a1edc26b88090e3a18e41b3c36725310e16102895086cb109c1f6435ba53211a4235900d138e3f921acc1450c2a156219ed04b204a059c10281448613004c184431b93a23fc2184c32b060700e4506430188d235fa17fc035050e31b493a42fd845219dc33842fb87520de217ccdbb10f63fd2170c37f0c710b5e1c7832885ab126400a42cf806a3fba15cc15d02ca3afa15bc00d1d690ac667b840a855f4b6496d828588920d42141c3a9185109ee292827a85030fd4123427d806a283213dcd7f039a098622b837f06f5095e12b929884b706bc6764255806a2d62128c12d08b1093e0068c90848f0cbc4d942458656306a106c12d0dc107ee096846083b300c438441d5806a2f020e9c0351bd1073e6998d68839b004c11c41c58a762d8a0dec2ab04a10076160801c82fb150c1674179801e2e420bbc2651a0d05b62c08a46824b0f040fd411782f20c740bb410f8b02093a083c57b148503ce26e8a8681e300dc59b40ef8b0a293a076c601258d03ae3008b3c81d3182c97140e782664b42065c4b1103901fe29c807e807b0bac01e40c7889a3712061c5391a31030617b8d9e817b0bdc5f440bb888e2bd205ac2eb103502c63058200814f182c0ff409b801a0d5419c408d861e0c7412140898bfe18d2040c1d5036d01fe0d08150807b1abc27086f4803b1acc14f40158a1604bc09883110112023400a80c3019200743b880a7007a13c427a84cb14ca01fc53782b10d96223c31980810dea1bdc2be80f2810304c409a812f121e16cc2e581fb14d501fe0978131011200743b8808d002a032406180a7007a132c53284c914ce02c423284f509e2026c099897d04c204d448786ff024a01fc2be86a501e214bc53185a11316010c1c287fb05020202058c50b0622174c33286f680ff0c64289807e814f0c6428986951c1201fe36985370d3500f60448015050204bc0988089003a1dc404d808d002a030c09980c912fa110409a890f0dfe142c188807f10b2029c4c582ad039600f427c84a3094229bc531859914d6179c2d986f50dee151c078403d912604bc09281310a021b2c01e8a6e814f04c409a812f121e0494053850107760f04531859d14d5029e0978131014d01fe04d8089011a0054061812f026604c4064897d04c204d448786ff024a02044c5807f014f128c2508a6f0b4a298a03fc089026204bc04680150192049404d86ff018604d4487813312fa0984040898b0882) (q (ReplayFast.packedGroup 6 0x17b42b746ad9bb22ffa2ebc37d0d5a175a4acc30f05391d7e2c2875e8cc716143314185846620bc506926d245606140af4367865614841b38a0c902318dc31782030cee07b4408864892af14fc982495592aa080c0f787b10f6648ac9208a1902b525560a9815502c206444e0815a92a7110c338495182c215ca429c54310a51cb601a872c928f15ec2d7493f8d9e169a34fc6d70d3d24d610d815492530f24491c1e1010d246e27386f090d715fc4354915836602da481c52b0d9e36a435b8b7511cf0c3c4e240b78dae02da466c5ed0ae519fe195867e916b06b482648b38406058494148b1806a0a1c3d6489d801a3c122d5c37f032216aa44dc71b2521205636788151b511c36143870c912b1b3c31b4893820a06d457e470d846a1c32354c6a90b5d0c0e195800d0605223624b801490fb00ac7aa4879806e00bc81f487786562e1243ac10501a521ce0d9818e90d70e841d38329071a11f41bd46478406191c31a470784660a2438348678d8216ba431c32b000d09f6195827c8f8b0a2401887c485ab11a45de42a18622144c18c82a105a921660198da690ab11ac8ce4851806a25b2427c28d250d1f7611b87dc909b08cc11b91a4908f00bc08288470e2d1d2601781050e921c5a382c7050cd51576417922b0ab919fe008867e908f4a94055483b8b0a0df2416d2410322189a12ac7a304a9209e2878507079612641bb44cb801a132a395c72b113920862c29304903f089440f85788fcb324c40287e51015207e0a9819102c24aba149c1af0525207630492c484ab1edc12a481b8b0a4b723fdd29f0ff5205635a87ff85d61bda3fdc2330f560da40ae47f784de2a323acc5850eb11fce91e89fd0fcb49043dc82548fbb41cc11990f286430d4c19047d5850e08cc91947d3846629423e3c0351bce48a23b9c1670ee51f166f392868f7b08cc5c147b5881a02aa2dbc5b70ce11eb61198d2a8f530d54122439587260e523ccc5371f851df61f9833a8ef714dc80d47758a6e14c482a47738e3616e2333c493129507c633381f086cf000426b880906ce0cea21cc43906751dc694f8bac8edf0e6c58d475f89260dea257c5950bb5094625782508ebb00a47aa465180621c74328475b80260e2a3acc5cd090e11ec15c4755836632623a7c02f04891d3619588328e970a240f847498ed2034a3a3c287245117361be85cd06f51d160db85da8e870bb40db47298e4a0cea123c413048d1c9613092988e4708cc9484711850e03e2386c1ad19351c26209905c8e0f06bc64d47058ce20bc461646ff8026195619586548deb08dc16e46ef8a6246fa370c2690d251b7e3fb88208db714dc88646cd8fc21fd2365c50502451b2614386270f6a49d2363c5390a6e14c48b546c38512063a313c0350c4d1aee29b853123551ae6298853724211a9e1fa87da8d4b004c0088f808d3b0044122469b8a723dfa34cc00f0d2f00ac0cb92468d0b1b8c35f417982ce05e2341c16715ce184a340c763112519fe014871c8cdb0e1494286208cd34a140f6466781a61dac3db466584662eb207cc1ad01f1198e249837c8cbf059432ec72f0289195e00682448cab00c450646518f461d9a327d2cb00e5191e33b85588c3b115c57b861c8c5b14dc29891f88c57444414391ba8c43059c3104627850e0632312c16119a51886119815c8c3302b405445eb805e28322f3d14302d244c21acc16b06b1176611b882c84af11ac01b82568b9f059c0b58f0e8b3706bc64c405f832201d402f44cb8e1a026a21ccc7f0fb10e561ca8328867b137c67e42f988d62fc4932427b84f6080c19585270a620cf417c83f307da1034213841d0d1a10e400985cf0b36149c1f684270a62415c2658fda8b9f14c480d9017203a19e480b81171d6e0d140b58355174d10e61958ffb201240148058fcf047a2d1a19ec27b0a62080c19582f9067a173c009859b0bcd0be613d8531040610e417c80130a62080c19585d88bd30cac2d245e7a0960fd482a45d984be49ec27a814485f30cac80d82f9202d175607a80948237004c195811a8ba30df41bc84dd096a12622e7d01b07ea40522e6c3a705ad171e02d8b8100c116de13786928b6b26ec02f45b184da112496c45a186aa16822d2c711013516860b589fa8b3f039406842f984be004c17c42838a4e148c141459b82ce177a07fc39501fe01821c5c32b14190b5e1c582d68b2719e4331458d8d560b14369458782d6093a2b4c37d1b562d822b2c5270a4a148c2eb85930d6915863ef833889ff138c08f44f998da07ba278c5310a4e149429185050dde19d45fc866a899f3f4c1438fcc85e70bcc0914467826604c4049445f81b6126a0d1c1a3033a0a9a22dc28724f10be693d9255104a051419c85510c350a0e371866c84f70a0c13d82f908be119c267801307e60cac29384f113fa37641f6842708b621ec04b80ad0ac2149c1f9832b24fa0fb420692a509fe13e22b0cfcd0abb06bc5e644ff865627f400984cc89f33f5c11e80a889e3410c43d84f91fe5133e00983f30656404c43d84f91fcd119e22f832b0a4e3fec8048caf081a49f43cb8531200a109c8058c451f9d117e17c83f306560cf400984fe86b70a1c812433da0120fd480142f99a3e0fcc17c85270a4a0fb404c8423083a03fc1a5846706510c6e0d7861285f30c6c00983f30656) (ReplayFast.packedGroup 6 0x6b40dc46578cae00522e6c5410b9906e603b81971265019609a812f026206e44a1806517a600fc549406580ca01a45a0488d911a4a1a557c01302892ab60d681589557123c2498a9482e7360c0b98d76955301ec6c14aa786320c442468015153a0a72552c07b00c52a8e005816524912a7e22b80dc8d671acc5f24a959b120a8628582a0926f0cac1968e4c922706b495441b9826a04bc0dc89371226012448f806b1265244e09a812f0262244c035890e926f04bc098804300ce010452b41b9923201040dc4919826a04c449b804912312a46300858a9513125406e4a658cf214224eec37f0f4924f63b3888da45a2eb240ec12f0262036a32bc31906222a5a22fc12f026203720dcc12f02622a540328a648103151440e407b8102216c0dc888d0322068422f86570c0e162c2a385451c5a39046b68e891be208d4143807a90b7142c18c851306222772040c88d17ba0202358c57b0bc902060dc850b063e04d4097851d0622216c04086b11c5a39041d681ad0486371c1198bfb127a019c57e46b1953a1ac242dca9d03723694358c5450a1604bc098851301ba1254358885a837306440dc845f1522195c097813101ba0dc454446578a160c6428983110cad2a4622f81b9153a2a42544cd9b1b1636446c0832d035e08cc54487d2953b04bc09883190622278c5e44a919b1636446c287d51b012776151849b0029117e5ee888c837322345ee845f0372151c300885b911a162e2be85e4837314742d9888d064606e42fb85410b16179431f845f0c0e2a3222fc50b025e04c418c851306220a7c22f80148c7f142c09781310632144c188860b0c12125400a80dd054506e6188850b0b661bdc0d9851d075a0c8c0dc888d0a320c7c09781330496216c4ee8b03186e2fec04e8dcf1b6a18fc36b82351866374c6dc8ce70d1d216e18f8311049604d4097839b10b639bc6868c088d0706b4341488d911a0c8c18c8d77034922360a48d3d02923804005814903220dfc726832d0072001c38e87ef0f462a4232bc29d111906ae28c81310a2604cc2ff81f70c1606aa2c8cd5b1a9e354414387488ae30894233414986fe05cc289851d072e0c641918591034a04bc0988311029215c41b7801501ba2a5a2b8c37d06e2195c34e8d30829305cc0a4837f1a42073c00885709537151c95a4571826204cc04a83f30e9905260b98319064616442d1859d153606940a485410a320c7c2f285710d1e180c5464a9b86460c640d28c89029305242334a99835a056a54bcbdd053905ce0d08172951b146409885130266119c04a8225081505ce546837f0722168c2ce8172952349940c68a8f88ae09dc00a46b18a1604bc0988513092e125435880da951b06441bf83631af6279c0c68277002a184622b92728ae749a406a4173832234fc702831f064605cc710861106a60d542b98e68951300045d54a878c0a07f2541c27303b605ea53fc5ff18f529d60a9852703f915ce2a0857294df11341f64089880e0222536c449089e0fb2535c17d0bed12f622184bd065129a629c81509433148c29485a680ab015450c4a678f2201b2530c1f31486024407048298cf20d5428446278c6606bc414424d850e09343134a5f865e1c7252ec57b0be2130252dc6cf0afa36a435b84e10966125a52cc241042607f2388c73309ae0094388833894ab024c04b84bf0201294e2ff81fe94a315042974a4f8966138419445178016059428b814490eb00bc43a4a47948e438c86c846921ad291e976846f08da456a42ac855234e43ac237919290ab2154236846921d1215642a90f49487182c1f74a15873a2852108c211048228a20a7c21b0a76053a4e1c0b11bbe029a3f3c7e71086270a515c0db05de0802514c60b03f928662618100838b17fc10d81fd038a07fa50bc5fb0c6e18bc228826f0d210f2602e83c91471256e298895a942b110c2b44a138966110c26e8328940300b41c0836a93f70a7c17480dc8bbb177419b49f38bc20bb412149e9835a06cc8d049e5804e226a44cc5331131173629a852e8573209c15c8585001a08cc4f242b98b9a0ae4413800d046609f41d4837d08ae27944d48493177a3bca4f2c32b0ee20cac33e8ec88b9b209c00682330656047419587711d850ae6413800d0026004413e89e50a8a0ea474e8ee31a7603d42e682b893cb209c009800d04660cac08e8f0093c30fd44bd49df844a1f224e8c159032205840a749cd81ea171a413c32b03091dbe019876e88b70cb422d43c5878a209a4e2c32d13f9133619684cc85530cbc15441fb8e0207ea106c70104191cf6019873c886b161421a43a38b060e8a2e6ccf7050a0252229c27701c50ae615c84890b990a162298284848b0cac1548245081a0d4c1a849c18e1e26ce9158bac8a3f0d7c28f484584ee21124d8c1ad00621f4a15cc5cd08fa0ae24d5c0f501251c460568c4a84fb0cac13e85390fe509f613e800d00263bdc3888eb4916705544598150934f0b0414e499b8d9e1ad24cacc31131f29cc04d46738a6e19ca4c5c35502d630ba392c32b000e1c924c3c5471041202e1cc83748e4b20cc4058724930b08cc78a4981801a3bf24bdc80b0fbe1ca24bcc24304ca15da4bac0e50406026242fc6b708ae1b0442f4973801a3c1a4b6c02f020a08cc0f8496b8faa407a4b2c6cf2625257611a8bac92b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc0c88043013e142a13cc31106320c7c19182a91939093602285710ebe09346c242518a320c6428981330816087452a424d8ae201142c28379014a00a4025832b04fa0ea46c88da50c12362c0bfc7c7035e1c3c13b8a328297028c0af40a5808a15c46bb8d4d0ebe0cac5848457014a09342c840a58656354401a804b0e1e4c846a9870b24f604146928363063e0c64191831108ae12342b98591018a1d2464f860904ee09e444b8201040608a40a29247108e029412e817f081e10440a5806d04a220ca2b9c32b1aa200d4025870f2642354c385927b020a115c2c887490c1209dc44b8201040608a40a29247014a05fc00d806c8ae30cac09a813100f6018c6b08a0c87c704c40998c83106501061f180408a1704c40998989026a04cc4e7803f120d033608280cd151e031227cc19106e10f8e09a812f02620f8c531803f124d0f8e09a812f02620124021890e86e314dc4b241cf8406491a032c01110c501160328045019f35dc6af404580ca365c0e78937008a01940df80cf06e1010609a812f02622be452b8041123d0dc62b881ad1c39073e03280cf009604bc18c83111b2e073c1978e5308be0a8c6f081051175073e0328045019e365c0df802b1406069c0d984f90752396a0dfc00f037d01960678045039e0194008802b0656142a032c3e300f6073c008802b0656033c1b881a7035a01941cc8e21070215ca2b8c02b14050f8e06781cf06e2069c0e780110656033c02283e309f200ac285c71d0f4606345ee81971b0d13e601584f900c90f8e1d483e289f3064466c43e387c606cc0d78d8a87c736940d68e2c86e300ac008832b1405073e0228371039e05cc6a64371826a04c419fc01300ba09320e7c32b17b6033c09a8131039e0174018832b0e3a1e8c0c781b31ada0bee2c182fa864b06cc50141cf8fbe1fbc0188045026a04c4099807b10b6018c6b182a106da0e6c6b6863f03d6073c6418338854304bc0988a9e849b2f746aa41bf97ba38020a7c57b25a5033e0228277009e029c101812f0262036c6bb8bdd019e03541958013029e1a5c6a8414f851a1a646be40d59bc20a3473240cf9c2a0a346eb40c5820a033c389404f802a142c09781310a26036c24c404586320c4414f812f0262036c062804506320c4414f804f1aee35cc6af8d7d1aa20a2400a80d50f6e49d46aa853904a9013e42d80c50a260c6402286d3009e397c6f0857f029e380429c84670b5e080c0c8824c829f065c364404f86320c4414f80110656012c00a8371009e1eb46ed80d3865619fc29040c586320c4414f801508ae012c71b8e49065620746ee80c5051a00443a48d90808b2a5418c8311053e04bc09880db06320c4414f8045018a013c0698d5102e63782069c1350262034c02e8d5e81a704d409880d300ba35f2069c04b002a04d409880d30322018c06a87b70e9608cc6ab40d586e221dc69840d38656012c00a837108ae04cc3968b010f461dac069809d01461c745058a11066a0f8c50740c59c6e05cc6ad404586320c4414f801506e2011471b8e491bba0cac008871d0f461cb42b881971bfd0116025801506e2013c0228de1065600443d68dda808b013c42d801506e2115c29b80c51cca035402286a10afe219a022c883110a1dac39080d1031a012402288e50e39035601d831906460352062c85b0a6e00ec18c83230afe031406ac57103490316027801508ae04d409885af0d82031406a819713d903562bc8e14818b1a8433f8882809f0a1c1448dfa8097012c6df804f06fe04d40988dbd07022a946a7404b809e0dfc27c8d4f1b7a15fc1bd845701aa0ea40628dc70656012c6e5812f026217fc2fc85fd0bf6373c1508dd301b609dc56d40c58096372c29b852f0a820cfc062404f89f236341928dbf0afe13e46a78d811b7a0cac3bf8dbd065606fc6e38d8109f2353c02787851b661c743ca804b1b9614ec4298dcf032236d40d6895d02b636e40b0814e8f0b13e40cb8d4e8eff1dfc69b41bf9b0206cc27c8d4f0b6636040df87850a8213e46a7804f0096372c6da89e51276226454947858a3214741b080c5818a2ac20dfcd81026a0c8c1888d37037e01dc4514325864a0d8c55443258f0a36041b1807b026a04bc19183111b6a06dc0d68933064a2bca3c2cd4f06c601ec0258dcb032e15e46d946a98a7624d2193c537064d012e0258d4f09f305cc6de404b9b02013c27c804b0732009c6de832b10660dfc06a44f987e62eea06ac3811a5236fa025c04b009f002469b404b80962f746dc84671586009c101813506320c440278db1053a0a1c45384f8809f012c5ee804f017f04bc0988aab01b9013e0258bdd1586009c6df832d24d236fc03d850b0632147418880d506da0dfc48c8457075a005429c857b0a8a0a7c354852e8097009c23382031b662b2c6d9800f0c1e119c18c8bbb1586009c01d82030a3204d40978513064636c455f81470f121e1439d92410096013c6de840b070236fc0d2872d123e374c05f848d12712b2e007812f0262036c13b81971b6d2b1e3f780d4958701dc69b4abf832e36ca22fc48f08bd2ae66f08d970e9236f2558c135063e0c6419183111a6e36d46758d4f1b022ac40b4807712552ac618f831906460c4469b8ceb06aa36f2549cdcf1b6a08d46dc420b841605724a1c40d05511c6e38d815a8373) (ReplayFast.packedGroup 6 0x2e2a419c5830a8a0d442338378903b18042a3852e890713a424143ab87920de2188c3ab0621201e1018d348fcf087469a47c384322e523abc1fd0eae07fa3c7c21d14a607f43abc27704522232055ca49015618663ab886c81271ec404993210c311e1614383d08f070b9417780da8e7b00041448c5e8557041439e424d847a0932147c03317f906f615581e9037a1f0c147477f89be0f0c031476b843229d23acc32f0e1d01ce172815502a60994039472f889a254a395c03110e51c0e30183ef07da11d420f80628d93075c0db830d02f51a660d78d6683e707cc0fa8c6a8d2f08d4618468f82ce08d43978aae8d0b0d542ec465781ba120c070463f81ea2bac24180dc8c2f0f4c1a845e78bde0e942f38af08bf3176c2f3c43d022117761aa816b155e1e0c2ac45d9846a299218bc317063a089a2d8c35502d617722c8c167155d142661885090f2a18544a441498a4e123c0a483f08ae7332c52445718802018a2b4c6450c35158e21390bc8a3f101c67942c98592025228ec5b1012905262938525091e05241f74519889202521e4c0f50791144e4f8814914850eb626f83ac887b0bd4379430785ca01ca182cd0b060a0c1c08c43df8bfa1c0a15ec2bd087904a609484b107be032a285c567161512f63458062876b049c1da806709b221c2252c27508aa4b62241c2e90245119e25d83cb00c5117e22a82750d1d10d621a845f137e028c4da445f813a027c5c4443595da26440508ae2884b180c21244118d26045c0bd81db0af1103e4f4901487c711a493943a3a4d6378c3c781ef2532185c35043958bda35021b5c1450672080c625433f8a4a14a45d1433da45a062a194c00d00223a72191c5d9194d0c7e29e853111990c6611b898484ff179c0b2816b22f9045613f84db050e0a2408a872b0db90c461d2806285af065c0078e2a854f1e8c3b580d0854700345c142a1850e441213cc2791f4e0a1c7bc4279851a0a247b8426989220ffc53089c684ab2f3408292cc84a3138c27489f0849b057c95380aa839f0e6c3f3836c838b18042c08684837f0fb419e83f08357181c51640938126025410183f3100d068e1d1847b00c5066e0b4824e802b00540e24173802a12f20a4c015142904d600a8568826700545274131802a284a097c0150a3d03f600a839481bf005443540d5802a1d62067c0150869033600a82d6817f005425240a5802a068a042c015033501ee00a8a3a80e700545ef4019802a0062038c015090501be00a89b880c700541944057802a0a9a027c033000d012e00a84b30a460ca452784df0cea2f8c1a882690ac637aa021c057010901062138caa807f150c2c192b4802b00fc2a0831f0646151c021804b0a560c4412581fd025e04c41168041002a05242a2851d0a4617dc031821d098100fe289803f025e04c4021804b08be08b402780630a3204cc0d5852f0a6e03f2031c57f007d012e01f80bf0087010c01f8041072200540258011001a34c2025c015065601041bf83e2808700d4021802b1aa1010e0b98014807f010400a85130a3a05cc1cb401580821474289804b19ea00fc0318457002a0c6418880431abe06fc05f829c807f018c22b812f02620374020851d0a2600fc025caa9072d00fe01f839900c6115c00a8319062220ec151403f8082012c09a812f0a3a144c0398d5f072e00fc1978e5308be365c6f08105114201dc69e403f80c6115c0978131007e037403184570cad00fe01f82a100c500fe6cb8e0100e61c4c965870b24f6357c025831902663784038810500de00fc0a3820314a901ce03980431c9901ce020837f158e0cb400340638082018c6af8d83072201ea031c0a500c6394c289851d008200ec1cb845f1bc2012c6cb810500e62ae413b80d5091a0052039c0631ca6117c09783190622230c24680d5054622ea031c063014a018c01d83d7065e01cc6f08ab9050e38dc1288bba80e704bc098807301b5018e0318aa91abd01ce13b83d70a3204c4289813308ce025410183f30816146c10e8e3680c7010c6af404982c201160d6925d0ecd010e1c880418086033c02280490ebe010418c8323062200ec0318457002a2a5c0d240638096010c02280490ebe37846cb8105025e018c19788c3091a394a031c04300c638dc03980a5801234f2039c043008a01243af8de1050e2ae2031c0431b2e0114024875f1bc200bc0208191037e2ae413b8bdd112e073c700404180860114024875f1bc2012c02081051b2d01260218d97008601246f0804b020a01ec020c043026a04c403180411abd01260228049025e04c4116404980f60122038c04b0e2e1da40664049808601cc6af8e371c9a04d4097813106320c4402480711bc20a7414389eb13ad01c60218e4d00e6357c024802d008a01c41b88e5e80e3010c71b8045026204cc049860f0406037c248801504ee317a024c043008a0dc40248a9d01bd01260cb8e010a7200b471b83190622378414e828704aa00543b587ed08ae0dac02480d08087010c008800d00e234c4039c13502622a92038c043002204d4098833f008a2a9c0218011002635dc5468d548087012c18c83230ae2029401d824d0086041402081a5151a01145ee8aa6808701142b880ef008a15c43af824d014a1614195802700961c3c6a9837906f60e6422b8279075237c40d9875500e2)) (q (ReplayFast.packedGroup 6 0x1bf403540b3804209742a789c91dde3c7c796885704fa25fc059401f86860efc00f898d147e290451e8a2f0e0201ae2688128803f0efc096801f149a29140928a34803f007c1df854f1392042442b401b859a006c1a18a1d144e287c5118a1b025a07ea00dc12b059a0af4626801b19a225846678cc719aa307459a8701096201aa00dc4ab0036259c66b8cdd1992308c59d86fd00d70b7c04f83b480371c0400d894112be24941d982df00d6258c09584d1013e21c200dc1d104ba006c23983c102310af648b8abb15662adc55e8ab503f70f04092c4d105d1022e1fe808b12562ea45d08ba5173a12c40fd408b81160e5c1df86fd057a04a44478633024a2f0c2688bb0811724bc496808b12610ff653c8a77122229ec53e8a8109a20ec4096829c872f2efc5e38bb5179612ac0fdc4d103f50d0e485890112122414045890c85a314dc36782e3112a17ec317827504de1a442be85a706861af41b7805980aa0b4402c8094868701bc2fd85370d9e18bc44a826f05c61a4428282eb0dee174c19342bb846e2042037c6cf0afa17ec35b88630a6e18bc44a826f05c61a4428a850d0fee169c02a806f061e067415d8493072d01be367857d0bf61adc43185050a1a225429b862f04de01bc1a1839107da125a1a1c89500aa0b1c02942e9885e0a72171c54701690a7637e84a905390b462868515072d0aee10e89a6853b1f3c1a186c480330bd400c42238afa1b3c2fd81df00de015c35e86b70dd61bb4373847f044614542f98690844712f42fb41e3896a137403141c3843a225202ac57d0a6e1b3c2d485fb0c5e01542ad8a2c80fb3f9c8078fd104fa404202ac895043a0dc403e8863096a01542be85370d9e16a41e680630bf618bc44a826f0d22122c0b686b7057e25620bac32f0ea102860d7824c80ab17ec29b86cf0c5e0dc403e88630afa1adc02a83d70afa16a41e684550a0a12d4050849707220b2205ac57d0ce501f61b8857d0a6e1b3c2d483cd0bf618bc44a826f016a12d403e4141801a16c205ac3710afa14dc36785a9079a09bc2fd8da9057e0bac02b85f50be202d40a0881480ab15f429b85fb00aa14ba05ac50503c5028624580d900c6115404a407d89c2018c345868700fa1bac2f8822300ad01f647385f680ab15f429b86cf0b5217ec317855b00aa1af435b8653016901562fd85370d9e18bc2be85a90ab60dc41e68895057e087402a845504ea194c5358863061e12d4031848b0539015602a840d0bf60fb444a8225043a0afc29b86cf0c5e15f42d4855b06e20f3413782030d2a01f418782eb05320ba453583c710c61a4425a8505092e0e446e682e50142427c83f90c12186423c34790a880fb225410e82bf0bf614dc367862f0afa16a42ad826f00ae17c40ba807d10c505d62e2829c814310b42288175014602844d0899d12fa022c4d64175930605d426a809f120e27d44fc8a050df60ec40944175962a2c4458e808b89a20ec437e812880fb194c3488505102901562be85370d9e16a42fd862f112a09bc1118175085a01544318da905d6015c2fa81410d2101560ba84f709e610b444a822306e215f429b86cf0b520f342fd862f04de183c34a84b500c6138427184dd00aa340c5a48d050d8a14bc443855b26521a4431d82e280ab0f3421684b500c6121c26e84e309161dfc27d84f704de17ec3078695086e10ec0e186c5111e22443938777072e00ec3b082bb011601544e989a51462242c03381cb00f90aee55b852f0a8e142a0e1c26f19b620742854175912a08741118949112a089410e822306e215f429b86cf0b520f342fd862f04de183c34a8953096a018c3458455088e1a1c1f6852f016a1adc2e2849712b20e442d985f10b9237340ba805705a20ba40e182bb095612a456742bb90260ff20e1cc390dd2340c5a48d05176e28f45f681c30576136c12e88cc90272034409932911221b145a789ef1a2525664ac85f68b8b036404a40b58afa14dc36785a9016a17144814953912a088c2be85370d9e16a42fd862f04de218c6d482eb00ae17c40a086f692930dc42be85370d9e16a41e685fb0c5e225413785051292218c37681e30bea015a4a4c50506e215f429b86cf0b520f342fd862f112a09bc24584e10d6e14bc2ad869112b229aa49cc8e51e5a059c785493789be11ec1d080628cdf151c2138350818f28a430589f116fe19bc33a853f018d216623588588a3b14741f64935843a101c04b4255836a0952499c3a70742018c2268702924f00c40d986c2923f003476748078452201a48cc0f500b50dae247871506ee14b41d383a107de0fc432b8443097e018a0d8c00d036249ec92a8025015a0daa3e5c6cf0f9515563018554921f1cdc92a8051067603946d04907940e028c4d746e5894e1b92374c1270256268a372c3b706620e0a0f1c6e50dd21a4418e85f682eb078c0ba48e59df645440b49132919b1bec640427588aa09d434848c39ffe059475d48a7a2a60fd48b646dd894e1b7a171c2e30db900b60169272913316141ba48958bf614dc44a488599f6086403982309107059c32e4873889a031c68881fc90d703ac0be855510b603b2337c0b10ce219bc2a1803c90cf0cbc12f48638bf615f44cd43958a7a0e5231ac2250af2277c541863490b714c429385250a4602ec5378bf890a714d403946458c8a) (ReplayFast.packedGroup 6 0xfd429b841f03b612f47cc41db87ea107c1278e99082616a416c41b18362107c7d587991f8a004c33c8ea706aa05ac2ee855904061c4441f41c3904649ec1aa816b0386093a0d8c41f0ab6107c2d785370a4e06c411481fd0406076c33c83f11f22177474f43f1883e19e4293822903fa080c11e8f650bba3a620edcf69047a3e5a0d8c1b1083e0fc42d7852707de103429b85b10a323da47cb8ccd0f2a1e3426b927b1046142c3e0837f03b5142e28c83550a1516c633c8a4910c221b44118dd90ab205747c883551d3d097633c825d0ab116be7d8801306563e640b3849f1eb916b6195825f13fa49ec6ec8aaf02ba080c1148a2887e30fcc0d8840d0a6e107c1f88167097a16a428c8f691d56263c66645a9883e157c7b2819b1d310fc67cc83f30a6e3e5c20f82d98b523e420d8c537083e2dfc1f982d907e206c47cb8f911f3216a62c38e9e836314dc20f81b1097b3ec47e38ead00260d5425e85a08363107c0b385370b5214647b48eab199a0d540d8878c8b53107c0b3832d0b523d947518f53199a002c2b287948b53059c0cd8e990b1b4a7c66643f19f523ee47528f9303363eea16cc52707e22dfc25985250902163403183a105b116362008b7e8ae7059c489412987ea104c094441f8a62107c2988fac83b7004c29381450f3e155c10181910bc607fc0ed85ac899b12442468f71099a3e7212ec527107e20f426b87970ae6097221dc32b253d0b661c4837880f3059c95480791ea505260a482d90016004c75142d98292148c29385250bca099434d414985b210ec28c853102923e443368f648acb0cb4019871c887710ec29b85651f2e08cc7b445658a62052421d85371f2e0b640b3815d0f1a3aac1aa81b0887714c40a482d90876156e0b3816b1d3d10ee16c832b040a177a16cc5310292148c29385250bca1a6c74e85370a46149c29285e51f123dec1aa81690bb23e2c16c879502ba08cc7b042d986aa149c26b809b0f760fcc1b28f82856709dc0f4843a84b306b44b8402586aa05ac009832b255227f441785210e6a1e2c6ec882b09ae008c0128b691862155c61a81cb07760964159862705b21c7a28ec167047a197228cc5371f5d142e29b8eaa89f74a1c5508bac8523085c14844f7846a0a2444644f3820a09320c1c1b50e461e44107414982923eb419592768293060c7d6832b09ee004c3c4871d0f16139c29282ff00723ddc7db814913c213ca0c1c4e709ee08140f78fad00260cac41881831419107e7ac803107160034754407190d61b8c087841f0aca17bc03844f78a4e149429185310bca3e12279c5311f7d139e27387750d8e18b4009832b0d76059424f44e78a6e14c47a241f3840632840f944db86a215044cc817a89a3099c96c44cb879e020a25ec527040631bc28442e18a6e18dc2d783f305c112de00686548963149c133826d03f912ae29d8ac0893f00c40d6871a80b7016c02e819113b9125e0158a0c87a30e6c0d983d0877b19e41de44879b560dec1c6806288e71854324446782d2190222ac0390062408a027c04f138910ee29385250c3a4a62208c46b0edd0ff60058ed28783318417443bf846a0c12092c23302490ed613b8c02876700e436140cb8766032c80843b3835a06cc8c543978a3a02621acc47500c50d0e10282e8865315142fd8326860f18c431b844d1a210c16005865e8267112c09942f59eae065c80142eb83fe01cc54342238a6a08643e18d15150e088c0aa42e982d6002c0a242d780560b5a025c5270095031601780c485cf296c00c42df80621d52029c7dd00a50b461d4883284ab00bc12a42cd806e1fc2163c2730821073e01981ce834b14ac0d2412d8afa04b215ec32b09950a9e29b885a853b161496941a3890e068a135c2971455007e135801e84eb181c24f426f80622f5a132c01306510976009833884af14f44ad422384ca0c1a0fdc4b50efd077e225846683b712dc2c641d18a76207a0e1c00b06b106f62be8902834b160c2eb412d8bf62052095c32d04ad02fe1ae80be82530cbc3fc4125846e463a08cc035050e0a9c9224109850e280a065c1af206d02ce11a82372125022e221851880df0c5c970406b85a606f2034c013030901668618235213d01560d681b32351014e833823520e5010e01a8021865e297c29040198bf61b3c29b857d0c5e015400c81df004214bc2ad83c68043015400c8537112a0b1c2fd86cf0c5e09bc0ef805700b20bac431857d00a6088c0348021008501a644a8055058e17ec29b86cf0c5e09bc00c81df00ae016417588630ab61aca02cc57d0a6e1b3c2fd86b70dce1bac02c855b0a5d01662fb85150d21014e17a82e70d6d00864cf85430d221fdc28685050041010e02a80190a6e225416385fb0d9e18bc13781df00ae088c2be852f0ab617dc28785070a2a1a44373865910c60086163822507da069461484968037139c3ff40198bf615f429b8a510d9e15f429b85a7112a015416385fb0c5e09bc307869505c61a4413a87f7142e1454282842d00de006416881c300b20e4433182cd0086006c985808b0b661bdc1878052803f076c30f401b859a006c00f812b004202cc0358109019613441d8829d00d225da065cac5019633e2034c12b09a20a7456c8c55095601a41824109959a343c065c8390d02032a035c96f159234246808cf1077e))) (q (q (ReplayFast.packedGroup 6 0xdfc6cc8457007e0cbc2a28265036e00c45ed81a4836f00fc13283a91b32160c1bc832f0a8a06dc0158e971e9e3d340b28181a552097c0c08a84836f0dfc22b8244834b0aa43ef840d16ce0d420bdc3a91b32115c2c18379007e0cbc2a2803117b61f7c190894306a1022e01f83d701aa0ea42a2858306a20f146cc8379096a12640838140809b0864543403f8752366410582c9075215142c1837906fe12d401f8cf70816022c49d853301e60444297835105a2188c1a9856b0912054c1b287190099022e01f8545075233dc2c1837925f20d4426e84cc809b400c3a790d8807f0ea42c1837906fe082c16485451852041c1c48141099a022c210835106a600fc8478fd91dae3d9c860816900ee00346138c34807f15141d4858306f2082c083838902821334045842106a20d4c1428c2906fe0b240bd803f1d7e3a9c013869c807f082c1d4858306f20dfc1648545001a30d43eb922b105600fc026901512e22d94157403f804a3e5401f8c3104663e7a026c00d186a1f6439c802700ee0134072809482f73cfc7df904b001a009c03b83370fb2025439c80e50099050628284dd06c20d42045c3a90b060de4088859d0b2a17c461484cb020e12d41bf820b059203542a28499099a0a14045899f0de60c340bd8151012e099410182a30476050479f919f209606e48b1414182823c3c7a0851d1dfd05061aa8c3502820e743eb9167094244da045c3a90b060de426681110b2a053c2cc859d020e0dfc10582c9034e0694045908f1dae43044b8800d14e630d2045c40d0752160c1bc81110b3a041c614837f04160b24195808b036e3c3c5e28f40836f00341aa8c350fae1cc49158971202a3e548d2898b062644dc2bc91a281173cfc8cf92211f7e412c0068077179a009c04541a585e615141d48285022217c40838c2904160b2406a858306a20d4c22881a5036e1d0c364829703f205441018265054610d41ce8f3f233e05948b1439d866e173c3eb90031dfe44dc915825885473b5c860814120fd0696195860d082a080c0d2908f1fb23b5c7b3909f00b2009c15141a5840615e411d81a522d2450480180f9226d08ee7538fbf02823e0a088c0d5075215142c185db022208ec21e41b78de606dc2f0420b8416142c1ce80d5075215142c185190a0e149433784c306f114961d4858307960de228cc5250aae14641ac835f2155155e1d4858307d60dd42a9c423083a13321acc48106b114961d485450b060d4420e8d9903c60de228cc353090211d43818063216210745bf83ed1da6422c84d85fd0bb242ba285d0a904170ea42a28c29020e0b2417d838920663eac8f6850b06a2461c1a98f2b06c2002403b816908a2082c114823d046647cc95991b28a170bec1d483890a16078c6cc450b85920bec81983a918523eac013810723da0dfc21091f3230e08f47958c31001201dc045c7950e760134072808a899b0e3426642c9873a160c1d48881185215146cc8379090211d41c48063050a0b221cec3a90a8a160c67b8d9906f20e7424084cd8712018a261c3cd0bf112f6315828d051243da07cc28901f111ee11e8bcd191a192a189c80f105619e418985530daa178c088441f80120aa21fcc2a907ef0fdc00780091df50fde7bf800b1d4503561d48c2901a90fc6854903323e6441c8c38c1f09e5071e0e38f08859f00c416743bb806200d47f243658026003477f431582ca239216cd021035a45da157c1690aad0a7675c81ad1e11071e767827d1dc903562a283a901aa097433181c7107611ec164425d84da0aba127c165155d09067c483f51efd03561d4854501aa0c540e382af012d071e2a283a919ee160c0e340d5875215142c180d519ee071e067839d0652102a06ac3a90cc6160c04b8099050a03540808dcd09860dd20d2c197038d041e1d48531020e0e542f6823b048210f40d2829c84830ea41ca823b0a62160c6cc8379029e04bc326825684770ea42708d98841304fc937420782a2054c0c882030e79076e197832d23c1072e8c88469230d06c61ce844b00c505260178f4e80f3059c2d640258a46149c29285e5004605247be8f7b0d360cac41789fd24561c8427d8f4c8047052420f8537004614647d1853703623e5a011c41f0396008c7d5832f00f23e42011c1cb083e152429b8023029200947c885270a46196c2138b7f1d46076c103830483b7149c1018a2903fe090497080d919fd072e20f8023029200940e581db036306c44904207845207f439785b683631e2c6ec81b083b7004c19585271f2a196c2138b7f1d3e3d3c1f9809b0b421f7c1018a591b8207fc97080d91edd072e1fa80130a4a072c94c845703b6081c04d863906fe0dec1b38ea4840f1f5c3ef922b0f1606c20edc3f50656169474f41cb90062004915927b24aa06c404d8e9e8363149c0b3928d070e2aba012cea11f3600942f48f9a804b149c1f983f506ca3e7a011c537083e052429380251aba35647d18f9b1f4a004c33c81b11f3e3d8c750835502d6070c2ee858704ba15644308209040e0fcc1fc83f7047620fc42083ef07da1ccc26b878b099a10340118c3516d63e9c18983bb03961b643e841b19f363e8c1fa85871d41009620f855b0a6e06c47e38eab0a6e3e5c20f8519002635c46ba8f69004a14720d8c1b1083e076c7d88f650826157c7c841db8362) (ReplayFast.packedGroup 6 0xcac197840d01521334214842307e102a604e8089017615fc0bd811f0112027405480bb003e0cac19780ef23de441c81981b3215204140dd88b88153027404480bb0152108c06fc4cd0afe121c0d38378817702ec06f40a986560cbc8fa8089003e47bc0be86d70c76246c05485370afe441c14688e9054a17fc29783490ba105f6197832b0112007c8f7857f013a05f426690a9206606cc06f9107051a04140d581d908ae202a06fc57f01be0de20d5c28d10a24ba443a40a9865e0cac8f891f50112007c8f780a9013a18ec0db40bb8afe0e341c481e3026902a605d80a9011215fc04e8423090d02a604e80890176108c266857f0e2a02a400f832b000a115c1f480ad23ee47f481a9109051a24520d3c3a106b102ee05d80a9811215fc195832f0152151c21391f523da42a48198531256a46cc195832f01f2461a054c0890afe02740be84cd06560cbc8f991fb20761c548588b6f015a443c1f283e9020a02a20bec32b065e10a421191f28177022400f863b123615fc04e832b065e47bc8fa842b0dae0e9c274817b118a30a447a84cb2066019c45540ad8a824c02050c2a511a1022604e832d065610340ed8423084e429c8f48345015a02248f3817d23d6081c031849d0142478c29880bb14a2053c19f91e51236162436b88f111de22bc1db838308be1fd447f87e10cf60d5a050c40d06560cb40ed90a7084e47a405680890142479a0bec32b03b60cb408991e3014319e4050823d2309044e2a081aa81130cac0ed842708460224194801901e604b2044c32b03b614dc056832d084e47a4853840d034e1f9c10e8229014219dc04440ad86560cb40ed842723d2429c20680ad022614dc2fe84030da20aec31b821d2361044e056849d068a0cac19681db084e47a408991e30a6215040d591eb017629440a7833f23ca246c2c486d711e223bc1db843f07061b341ab40bb865a0cac8f591e7068a076c21391e9214e108c30591b1046e07d405d8b9f061a09cc379831f02f907d6195832d03b6429c21391e90c1646c411b83e523d60d14206825723ca246c36b86f511fe23e4436861516f5044e195832d23ce02b424e834503b6109c8f490a7013a0cbc20685490cf21a34476843f048607d4818823b0c160f941f491b111ee23ec11b80ab07f604140898471101908ee195832d0af608ea12ec6df0705090e056832b03b607463038477185502b61a2832b065a076c2138423013a018c05691e703a2478c103857d0c0e08ee8c2832b065a076c21391e9214e10342af914d069e1792103c32d0656076c213834503a2478c21181f50af6179a0fac32d065647ac8f381db084e47a404e91e5036f246c36b81b683a314c42a085f3174506de2a486790d1a23fa056c32b03b6101c19581db015a006449a81a7865a0cac8f590a72362461407c903082fb479436b88e282f71374272837481530cac5218275054a12f445d40a181521864324409d813a0cbc195841d065a478400f91ef215210848f9840d0142461a04ec32f0656107419691e1013a0d2c0bd409d865e0cac20e832d23c2007c8f790a91ca2395421091f308861114216809d06de40cc0828113220e124c8fa891b0dae23c447c88ef076e1b74372409d88ae0cbc195841d065a478400f91ef2152394472a842123e611242218445085a10348c3817d0cc647d448d86d711ea23e447788af08f60ec40da809c82fb0cbc1959107020a40ca04ec32d09b202741cf82dd0ffa21943e692bb09521a7a0bdc57f06f904be19680331381044629581079bb2035e39084fa81ab00440068e98812b004c045c00d1d99009649c88e5062a05ac8c4401f875230a41d48d99003e05ec01f832f01aa0ea42a2858305f60dfc25a802506a2022c1e584890362018c0db812f064e14dc0be84510bfe044412485f10b3a166420a8c7d012a039406b825d086a081c1514025807e05ec22b83a905f610340128583096a13740db801f0062103422b83890262025c11283f8804b3d4c015823a803f00fc1eb80d50752160c00f85d10115007e22b803f07ae0ea42a28583091211f41bc81b70562025406c80d7020e15141d4803f07ae0ac42c181b7012a039404b817b01aa07441a280250a5e069c142801f14ba31f20d3c263048607d44f9402586fe165401281a70bb50a16197825d06fe10d415181a7095e0a12151cf911d4605a47d64285865e09741bf81a7040e16742ed425d9faa422c0d6825c840f0cbc10384348487198461f42078056058410381510e16239439b819700a1069e015832f034e1b24103825d0eb21c2c915873700a206440cb824314d22392121c1a7086a08a413182ed02b2092c12187c32265097684582452551081e1fb8009043214e479a82071e3109168458ed302d242aa11dc41f1d7507462a283a9007e0f5c1588583036e025c1a884cd081a05ec01f83d701aa15142c1842102221654297860d04320fdc0e88031055107467ea9039202240d481d855f1ffd06de2a2828525b2018c186831d079a1d120d2c09904ba02520bdc3a90b060de41bf8d9908ae00fc0d2817b036e2f640158f4f1e923d6c15c80151ea106de0bd81b7037300440068e9682f706941d48d9908ae00fc018817b0022003474f81ad177a074475541b7807e0ea42c1837906fe366422b8545048906961d4858306f2)) (q (ReplayFast.packedGroup 6 0x43e41ef911920da08cc775800d06aa30c428486688437000c33e41fb96fe0fcc7758fed03b706b410741cb800643a4889842720da446c11e81cb0a8a047488b41cba22643a40ed81df039643e4889906d084e446c20681df222a076c0fd9119099205a477541fb800614ec3fd41cb884e446c0fd81cb223107ee305853b0956086c53f86a90b1e0c1a0edc1fb21f2076c86b420f813629cc4b841fba1ae444c0ef911500f243a20efd10521d2077c87c81fb21ae088c00181fb21ae077c87c906d223627f46ec8ccd0417058468a41fba226077c87c8eeb02ca16b20efc1df21d107d600187fa83bf000c0ef90d720da14d43fd41dfa20a076e87480030026075e0c2906c80e728a403980a6839743a431d821901d228a4172824b10a6099c88a809707e6066c77541b1800626da0d3d2411bb213ea0c5c003084e196c77190d11fca062c0b483df034e435c00f90dd036a4aa20d3c54908ae149c1f683630ede43740bd84f119f9062e29890da82fb000c93e417b8a861b8c075844d01dd056e0d9800310d1053e0cb800f0d05050611a8233217904b68e280f92439049e15f829e8243000c954409f83964612048c4f7217d0226001832480ef218c275812c80cf000c3b840618072063a002c00307ea15a2001c089013e0cac1968003000a46c43058b7f230a40c43ab832b00060cb4093819100ce0864048914d00c2065c7d440058656000c196918500ee00141958003065a05040908adc82830cac001832d013e0a1c144910523d602246554127800a01dc0c5879b24f60cb41958003024e4534196832b000646145b48f28824f001403b818b0f3a48ac196832b000646140ad815f02c208a485382330ed646c2090c233214d03be33586e10ce902862a386030cd604cc3a9409f80060cac0ed400381420cac197809f23ea40cc10591ef00ee019c8549187037603e48d9800323e603bc36b83a711c213841bb400386560cbc00186050eae080c09086410f1a49ec0a28219229d04866ea832b065e05a40b291ed0446453a077c32b065e47d48f7807723e61bc4139409f80ce16141bc809f00ce1d7c044832f0656082c0508399074e47bc195832f220e40cc72a8e5100ee019c196811f2152041410788bd118222fc3a084a7085e21242df85c10772134c12e409f865e0cac10581bb0b0a019c1bd8379126e113c03b88ad011223641d3875f01420cac197811f1172027c85440a180ce03bc197832b041604840dd814f0596019c1b580a1014e28a416284648243019c1b58257014201dc12b832f0656082c033836b029e237c0bd83a1074e0d2c46c88d5095a1bf44f8812108ea0dcc1ac88b9040e06c4216844d089e049c26a86f111a62374456814111c1028603b832b097a02820bdc0671a51053e2bf806706f2019c0a7836b01de0cac1d08359083a2dfc25e806701de053c197832b04160e841ac836b083a2dfc03b82a5037623420a7c067034e0dea0a0c63d013e0edc20c40bd836606bc80940a38b6605f203bc32d065601dc81881ad2309020e283814080ef01dc19580ca80ef0cbc195820a80cf019c196832b214e0cac196806700ee46c40449031230a08cc195832d065e478407c91eb111a32ac150407780ee0f0c044806706560cb419791e10c1627c45bf84df03f60eb40ef844d0a8a053c0f586b10b2a05ec8f1407781120cac033832d20620cbc8f0918500ee429c04180a3195647ac07c91b113e22dfc2428570814701dc033832b065a0cbc8f08089214e028c8c29031220a041405e835103ae044c8f581f501f246c20fac32b00ce0cb403b832f23c2022481880a3214e441408280bd06a2075c08991eb0a62182c4f8814f08ae032c0d541d781060d8497c850510dd02f6195832d1e5246142a28541068e47948f181b502d222e40eb88b68147019c195832d214e01dc044806706560cb419791e1017a07d405191e50a8a0d441ca899f06c2141417941f58a8e180c33a8b7909c61092051c32b00ce0cb48189185036a16cc19791e123d208f40518251049206ec4674077865a0cac0338089230a40c419791e10a0e0f2c337835123d21514853823d23ca06d403b80a396f20bcc46740778656019c196808907960d44853832f23c214ac1f68f29079e40c412183931f5201dc05188a083c70f0c25d8570810712d40fa406786560cbc11d82630112078c0418d9d024227c42408b7f03be182c12b8c0106560cbc46b88d91172234c26a843107620a1403388a3079e0d64536844d115a237404f8417102e10cc1ab854b1376236a142c32b065e40f4105866f206e1bc481d82738dae2382131c25703c602240418c011b3a0cac25e82a506560cbc11d88d084af0cbc195820b0375020e1c481e31852020a0ebc1d709b5020e195832f1f56461c10591ef010640ca051c09f0146227c452844f09a1090e45488f300ce23020bdc11702f5081e2a3860312661c120f1c1e3074e0dbc1e18089040e0dbc0f1808908020faa11dc20b0195081e03181f589760faa0f1c32f0656082c1e1839106560cbc7d5903323de461c041c1b51baa020c03b81bb114507669158bcc836f0d2c1be41a78a5a0fba0bec1af081d05ee0bd88fd11da153c465417b82f6231c2a588c882f715442a688ea8133167c04c40a9835e11ea04ec54117c9022604e80890176) (q (ReplayFast.packedGroup 6 0x29e26e803d0546376439090ed0a560c940de4079809a029c03c84dd061244248738383245611dc2508fe885e7046c87842d18072004c0b384771fd20ee47e641bda1fa151c89390ed046a019c7f84079807a14ac294804d0a8a01e4877838924821fa45458fe7073606cc147872b0b82115c1da4079807a029c26e82d10a560e241c19241245601e419240b184be49ec367801907e621cc0e6863106fe080c1898370814f00f405390d30a8e151487090d105e64372053d0d1009a137401e90db0a8e43842a290dd035e00e4294843f04be06c413b8825032202c405381bd03e707cc86f44dd8a8200f226dc3750f45136611a806689ab00e4269c1af0855134617990d2873f065c1cf4499802612620e0c39b0381133611b836e899708dc10d43db88260f6a016c381005913263048a2c84130a8c1a4872104120632261c3750f6d12e60d9843e895f0edc15144ad851210fa255c237086500f6026803d21a200e41c383a91dc912a623490ef0ede3f9a075c3ed0c5203aa253c00b0691128623b86211f99127e3c582a285db253c151403d809a00f417643478e420a8a176d0d500720e1c1d48ee8830308cc139403d807a06041768346858b00e41628c3a893b09dc92b4347809a438c19ac03907c60d2419a8300858b378c1c6403d807a0b140c083470106441a1a3d107068e43521b0c4bd087d0d1e30181eb221606bc2288ee8854f495412f4083884e180c32d81bf01060fb20c5c3750f29020e0418cfc807b0b140c082ed21b200f430190e3084e062c832855521ba1c1c86989f116fe06fc67e866f19ee141c1b0403d8c0607ac86e90e3084e419438390d3007a08a421a8fe483030b141538181068d12660058ee8868f0d1c27e82d185a24422056c6010159125e00c83f307120734920837f09f20632244c1af0861060615382ed068d000e0018180890f000c322447d80062d7223dc003092d11de001857288e7000c4a6420980060822238c003093d117e0019248877b000c1de445180062e4a224c003253d0f0600183c0809f000c02744458006164a221c003168d04260018108887f000c921443d800621fa21ac0030ec90b5e00182d68867000c5c144318006280a062c003018905fe001817e885f000c510442d80061d22215c0030fa510a600187bc884b000c50444218006279220fc0031361106600187ac882f000c458441580061fca207c0030f8d100e001855c87f7000c32843f980061dca1f8c0030f890fa6001884687cb000c2f542df80060b7a1e6c003248d0bfe00182fe8797000c2cd43c5800636ea1e1c0031b810ee60018b16876f000c5ed41c1800607021d6c00315b50ea60018bd4873f000c445439d80061c3a1cac0030e150e4e0018712871b000c38b425f8006097a1c4c00324790e1e00185208707000c417437580061c72003c003000d0dce001873e86df000c936436780064a2a1a3d0d5009a0d1c1b383f307ea006486f436987ea1d32153c04d054e441c18490d88693000c506433f8006059c67140718c0201c2153c04d058a0cfc1a4842706d2196c17686db221241ac774866d001643dc300803d04520a9c33586af172a080c18288831ddd0da630092f686af0c6c91692a28693435486d8601084e0fb41f98039057a3b8a1a3c00d1dc50cfe15a82c4866f0c9c77642dd800649dc16e432fa4d605f2196c00315450c9e00189fd0f1605940058273070e0512162c2c5221e439c19390d4865714cc2ba4327a0d608f41398ee8864b13ec7f843218bfe0c9a18ac00313fa1c846ec83151de23b9c0d783b2862b000c0b28cd3255206bc87f42fb862a434a162c04d058a0bea18fc003105e48ac3109072858b013416290d1000627f40098bdb1fcd0ba6009835505d205ac1018710858b0c24162431589ee3f92189c19110610c1e001927885f70c2487042f3846a0472176c30900990b7687e84b922490b4600185731fd50b2e11a816703ad0b168328003047a0b12164c60909f50b163b88fe48577325409c8c96855f0fcc00c411b800627f412f811b0f16208c1f98647155d061600181848547000c4fe42a1847a075a142c16903ad090e209823d199a19743ca879310121e5c2398cde83f708a40eb41df82c2075a0e5c003046a2e0c38e82030f2a18943e4404da20a43a40e58eeb009a07ec0ef911907ea0a1488a824313290a16121853504c5077e0fd804d03be43a2105c53b0415077e29d81de84c7000c0eb83690f5507ee86b90e91dd60594026824303af000c512404d83ae441477590e9039643e40fd911907ea098c86b804d045226541119114809b3bac131804d21ad098e131822904e7000c0b28a2484c7072c1fa8605150e080c12787890f0e202441a85470c3619dc288867083f743e4882801521f243a4775826321ad075e8828eeb21d2446c0fd90f9000600340eb420b87e618d20fdd105050a000c0fd911903960fd40cd911504e6435c417922b04160572142c23d20d907ee0fd8273800605942c6906c84c7000c0b2882f04be48ac93d815d100e093a12ec5351239031e29a8072807b27c45bf80b1018e138401e86e319f901a6001806884af000c3d54243846641b208ec003023907ee00a90d68397072c88241df83ea41b20e5c1df222643a40e581fa80e70864039423b8006226a0fdd11503f6) (ReplayFast.packedGroup 6 0x4f40eb40778b0a01dc5f240ad8b0a02b42c2910f055e44b2071c4930cc6161407141798056065c21781ad0f2a1e8c0af818703d20f32011c02302f2007c06583f705ae3d4c7ea802b08550b5e018841f06ea3d9485687a3062505e60118013104e007c2578f4905ae3f72081c0270691008e2c281790cc6124c01180e320423e6c018801f001e065c1e591b68047004c00f85850cc6124c071839902063d8c7a880231f4200c44c3823b047a3e92081c02b032e040c1e5902881c7182414d80e309d61afa081c02b085e06b414187a30206114c0c340e387fe0a6c5bc80e282f3022c0bc8feb1ee6007c007910b0593065c16f41798116004c00f81791ee23d2c01882c882f3004c015819702f20f2c7f94179802605e2141c031035a193c1c941a3806207ea09ac54109910226018808881170f5c04540ed8b0a05b40768283088e068c1bd838f0269022e002804301160cfc83d408b800a010c13e808b008600141a182fd005e297c3d1828724950d0e0028035050e122219fc01f0faa454a18fc01f21010bf600f900684b700241a4413b8f2a06bc24e8430800b001402185850276007c803825b05fa401212dcffd0c1202747ff827b14a104ee021802f034e450412d913d003e451477c800d04fe04ea12dc585013a44f48a383f51df2003439240d3835a034c03341a78c12035e1c182a32456035a088c0350c12096a002c043000a453c19f804302223ff47be81a700123be2088c01f006a010c0889005200e0bf60d782a31bb225c475a41118c12010c00f825b022200247c28f8702d20c52088c01f00863c040d686090221096e52f831e834f11c413f8ef882230474069caa1087d001602180052282400c3048389034e2482002c33f003e010c00280d31ef9001601a8609069200447c28f4d1f0e096c3c7820325720904140848712420474002840d1f16044417e433f80860d0c2a0833e868700d41328348867f132489e4201840202d204cc3f307b2026219bc1ad087d0abe157897a85af06bc16b432586ea0c7e3ca87a309f50b9e17a84731d7d0b261ba87a30f2a0b22058c0b11eb107ce10182e6827700bc0f940438086002c009801f1e5e3aec18a8055827602da021c04300a90c6e0d6861309cd0bce0b3801305e50c560d781208627065c34c42fb835a0b5a179ca5f08be1e54101815d05cf08a411842dd835e10fa0a7c0350691015602a80cf029d05e60cb83fa829f05e42a2852b05f60b9c0a78035035e0d5c0cb8ea705ba145a0bfc03502fd0b9e2a385410a8a3efc90f9221032e1a640d7879d24562f3486041798a8215142a382fb05ce05e20a7cfc1029e4132173c00f00163a9a0bcc31305e60b9c7e0922302f21ebc62442e785ce074c8284313a392472c7cf8029032e0d5a17dc58507220d341bc42f3a43e074c91042e7805e0fe216ec20304b50b460d78450849b059c23842018d9e0dc450c819d078d07562a98c0080ef16141be853f0a7a01da09fc48d0b0a144a02ac055019e04fc40d882103aa074c3ea90c283ab473c201909e827f14c402a80cf027e208440d8035035e075421f847706b5075691081d5239107ee005816503e7062c2dc413f835e04fc0ecc4511d7d04fe0d780350a4e0764101875703e60d5c09f83f883e700d48e48f3f001604220ecc1af0a2e3cfc309878d24f61644795405f82ce0ee202ac055019e007c82685311042206c911870d2395015602a801f019e41340b381ad029e184c7e087950f1a1d0493d839118520e648f7878100be1e7a0a3c23d07d102de1a3876680ab007c90f9053091a431c60081050cb610349128055049900f601e80b709ba0b740e1854503b102de02681f3016e16cc05384a921e902de0f9804d014e137401e80b70a8e051c89784690ede3fda0a3c14702ce0e0c91585b90b663fe423483ad04ee0c540b3852b03f60802165c1b5039d051e8948469225206bc0e78ff0816f013403c80a709ba00f42958a47028e438c36b90db007206bc17d80b704ee08044a28229077a437a0f9c07921b2137488e803d21d6059c2a382a31bb214ac19b81f2828f151c87040a7807a051c053854521dd029e0a3803d014e0b9c01e814705a20b742a28547059644aa173c54521fd0b762a290dc85a3137401e81c38a8a448a0a3c147007a0134053807909ba14ac0e190e521da00e44e2878b0f720b4413b82e721e20d0c77242d1a4ea43c424b90e68387051c01e8547067e070a0f9d12119ca43ea0e1c04d014e01e426e803d0a5643f48938039035e08d416e8add04ee0b9a0a3c03d0a8e434487080a709a102c60078197031a051c13b8203112d029e053803d0a8e013426e90d1138a1e2c03c90eb0a5614a429181c321da0e0c41590f3016243c467785e321ce1e7c1fa85ab039902c605890e68387137405390ed21a205ac77240a7814e070c01e8545070648ac18d81d988ee3fca0e1c4dd007a14ac05383271ddd06f60ec8382814f013401e854521ba151c87084dd21b601e4295852904be0e244129241035e018413b9311112e0b9c0f94079807a151c03c81bd014e00f487990e704be14ac2918ee506aa05ac0e182f280f301e405381bd0626013418f82d106490c7e18f9100864b43dc25e83668627029c0de803d02ce14ac19385ad1dd106f601e854521ba4344870840320c9))))) (q (q (q (ReplayFast.packedGroup 6 0x278c2418aea80d721ec63c8aea804300c40104043827207a40ac4037806e044401b8005004a029c02183ff053601ac005800f1d2d01ae5f98c5909162de201bc037000a00940538129010202c48138143204a33cc1f98cab081a124401c806b065240ac03d8427205901ee2af8fd280d740a41ab8193084e40a42068d931b1e1a54816807b2056110c243806b05b9050e1eb902702ce11f41c3825f1ea2135c93d81450286080c0c8816301fe05e643d8dc31355058e2be85fb0d9e0b8481041358afa0dc43e5837f0bc62172097cda913ee0dc2058c081006e09340d684511e3d020601b8129000a009405383ff0452271c1018883025e04d401c8081065240d4151827b0f161c840584135800a009405389c707fe08a4101813502ce127c0a24135823a414a097c005004a029c1ff8229025d04a601b80050252408c12691be8253001401280a704d20ffc11489c7040604a4441904082530ffc11489c704060a6c304857d1106481c09a80810d72478c1fa812924261b8c42f81c482530ffc11489c70406220c0188129216d04d6018823b241d032611e806680f736a400d886280c3178c6e84037983200da021c025000a010c0534037822600da02fc44902bd00de0028037026a408a01bc037000a009405380430a921bba021c3ff0452019a01fc4511e3500de0028037026a46f201bc005006e04d48e0816d14e247148e1909d0486059478d4037800a009405380370b6600c4021403787fe08a4018823a804b0094002807b007e00dc0058061006a017a01fc113007d00de01b84a680f700940768025007e001475e8037022613d47608eb100f60ee475c405f9fae410402f9022817f062c66640a3846a022e143836e80c3028c820402580c200fc0898013004a0652038c0bf0cdd0186045802f073a48ac01f811300c207ec038816304b2181c0bc842710d501c601781f280c3001401f811303b200bc1ce922b019208040308f1f053a184a030c02f00f6020476c802f073a48ac0308bcf073201c47a341f382ca0e74915832d040607ca100cf2100f63d0a0ecc02f073a07649158165153107ce11882291559076679c807b1e35010e0218f1a83070e6c0c141c388ae196a045c02f0115068e85c8621241d06560d6812082f342845e791d682c706b430991d281930e6c030c02f0726490400387ef035a2fac14180c900c102b61cd8254807f02b401f8119801603b60098eba81a7322c66640ad815a00fc0098c1f00ab015409040b5835a1e12056c0d3016a00fc00580ad08d603b423b8f1e815b02b405a803f0a7a0ad4005801302221c3479941118016004c78c40ed835a0a1c08c928701ca49046d140d3807e002c00980051e5102b601f800b000a02b427e80d301d902b605a80ad007d034e20880d2815b002c0098f330e1a02b2076c00b00263ce40b3831523c9038e00580131e5102d605a803e81a711dc7a140b58c12000406940a3806a01ea01fc3e5007e001481f80a3204a0a1c22d8367209e0b8c82840a3807e00141f280a3209621e403dc37500f5028e81f8541026a02d4812845b209d01ee3ca807a807f3064002803f01c6028c002803520620bcc82040e381c600e401040e3826a028e81184171fad022e14381ad086100fe002803f0116028c088846b005e001c3f7838d1bc6297c3ca81ad24ca04241fd861306fe06448da83710d4e475203dc16700f5028e0178a5f0f461e5408881ad0c2646fc3a382ff241e0ca4908408b8afa14c44ab809d026a022c235802f000e1fbc93283fb06fe06442da930c811700bc52f87b70116312417f9218811746c48e191c50252427203dc15d03e6117a01fc005007e0d22021c1fb238100fe01b802f0eb9008e11983e8800b033c021803f0046001433390d8800b00fc01180432006001401881ad050e326c386822922ce03b425c9164808700fc01190031f06001401f8023035a00ac77f8009085641fa002c03f0046450400280e321b100fe0678023008600fc82680a303b1010e011804300f6199c018803f02c6447a03dc0230116198c3af849300f605e47ab802b05cd05e601181950116124c331875f00f63eac0118195011605e424986630ebe01ec07191b282f3003c0bc41958046022c009875f0926198c03d819505ea3d5c01f802b079641320cac66309260e64009803104ad058e0fd8eec8117010c01180cf1fde0bec7ba40238046199c04540ada0423c640d191b68117022c0568fe521aa3b8c00690650572434c30483bb064902b604584990116008c0ca816305be070c2c28031035a0edc1ce897b13c248ac1f9895d0c2600640569124832b058c16b82df032a070e00f8ff2832b18242c28031035a0edc1ce89e12456184c18d852f0a82070a0b1c94b08ae30a41cc83910b0a058c7f58bbd1fea02741004163835e00c41fd8283076e11c41ce83f90476065416d884b02c6354c6e8820d0f010b7e00f910a85af007c87f42af8056075e008834880ef08cc49e40238046075c07180771efa3dfc15c8f6080ef008c0eb875f06fe00ac03b82af05ae3ffc80287a91d690b5e157802b0cc60e64249825680ef008c0eb866309261d7c1bf802b073201dc15782571ffe0da480442af8012004477d4257835a10c4422828283af008c04590d51eda0eec0088020830f0cbc0f7413d84ae) (ReplayFast.packedGroup 6 0x2b403c826901ea09ac4e1827701e627c422b81190026003415d8f0505963c1a08cc0ed06d20f445f3811881e70d3c07940ad867e0b8c009800b00aa04a479980ad1e5d0b8e5b982bb015a09320c1c28d066d028617582e2802f060c05080170082306432d807105ca0d0422b81ad064a0c6c0068837236d0c6e79082ab1dcd060e05080170a8e010460c800100e2060c17d831b001a0cb4758431ba0d6032c18d432d9d963b6c0da831b850e10fa0c1ca9103050c6687382f3801a3b920c1c36301da029c19f805503060aea038c547011a01c215dd153001a3c0214dcec31d6e1f54759423b96260ccc58841f19fa640b48148403201d06fe8dc90f7236e45dc11e8892824b04940828afc837b2dbc27f8b5e81473ff40099020811744cc0078f90802f028460c801706820cb460c832f00f6022c81d80a31fd5022e0068ec71d623acc11b808a802f306411d81bd037e426c17890f7020a3c6400b82e505b200045338bcc837f06f411d80a1183206fc17d906b0e1a0c4a0dfc12500ce049400090e7231e041414381f0837b08ec0508c19001a06fc76882e505e2003414e81bc837f0a6c18d800d037d0a6e00680011e2a3b9448f8237020a31d40f8cca703e21ec422b93210f6a2d7a11dc0a1183201ec17982b704760b8c11b806704e508ee006829b05d606fe18c806682670ff45b940a186c604cc2a38603084e30641a6823b065e0fb420283570cb6020c0df849b0cde141c050856d00fd08ee1a683630266151c301842707da196c1bc8083037e33f43378507014215b403f8133084e180c2a3865b07da0d8c1bc8cfd09c219d41148c1900020bcc16d835b05c608ec15d4379826630641ab82f305b609cc1ad80f905c50d6e13982f301f20baa1a6cc1901da30641a683690686064c09985470c06109c0008363080a196c19f835700f2020c24d808d09c219d4114835a86d345641afc00b1e690d6e11d843521590d5e301842707da100432d80f5090a04441ab83c900ba0f4c33743578c06109c1f6840101f90d3660c83430026003404a8ef701f23c1a15dc2bb00123dca1a3c23504c509ce14d82731e150d0e1a18013001a3be21a1d13d00163c6219fcb9b049504ce099833f18323ac40068fd4867f04cc60c832d068208cc19f821b20790d06810800d1d710cfe119800d04363b22197c1b91ea6002475d432d9d6e00348084309983203b618480ed1d690c26005800d1ffd04ce60c813306120c96768800d21350c260998c1906120c6e26c8313a162003476f430982660bfe60c82fb923e422a17ac23511650bce06a8f6500123b4a173c1ad035504ce173813318320324178d1b9001a3c92175c00d00223a82173c13318320b96784800d22ed0b8e78c80091f3504ce09982e18466019a16dc2db1e6a004475742db801200347d942bb9dd2004474d42b7856e3ccc0088eac856f00240068fb0826704cc60c9191001a3c5a14dc00d056d04ce099829b1e2a3064006918e85373064000823704760a6c15d8ee5056b068415a42bb98323c2c15bc0111d3d0a6e60c800d0536306400082891602064487382b5939624641e7892300fd0a6e60c800d04e700247c84133983204cc139907900163b42139c2730536421c27b90848537002c76f813d846a04f2139d07700163b3a132c4490e45095e07c825592e64562126c89d22ad092e63b9132848711bc0d541339832090c099824b008644f2125c0f909b24812099c2431832004c0068ef900261364099423b820a0a2c11d4243848630645cd9132848730640098c76847711bc0f841cb83963f82118c7950f460a4a10fc5471521081e303858104ba01c2074c0c7040d0366041821901d20364970420d8c16086407481fd02d70b940b541cf843e2cc2075c1ad13a20fea038c5451842181c21380eb039d012e2a28c21084e196c0388b7f074a10040254207884e196c2a38083090a03ba100c60b01ad04a609481b5215903ce211863f01ea0d2c07981a483e708f41398eb882c708f411d4133a10a03e48ba408d8c06058c29784270cb60fb4259808d06820c442e186890add023632d8603084e0fb4337835d0266028433a8567011a1d0c2634163884e180c32d83ed096601c41a083110d121cbc5f182f10b9625e2038c65b0c06109c1f684b300e103be5bf860b02c60f7c2008693056e03ba0b5c1770495046e0b58355023507a643b838683b308dc1f441cf8c0605ec1f641c58112424a0b7c16f1399070600f8206832b17fc3c7417b8c0205ea098c60505d5012e098804a832709941fb418b8afa1f2a0b3c00d1869058e3028a5880ab04dc02a41598022243a0a2c00d0e21042601a810882870e1c1d48f1682770d741af8110825342c485681c1216504667ff915322ae06cc0e7411180c611e41f584bf0cad02c61ba813a80371ad400d86bc810300d416e4055804a04640128043835a015201bc18b12b900960028037004a306481880691fad009601b8005004a029c0408309022206b401884770aca0fec2188795008602c47964111800a0094053803701020c240d680310aca0fec21887950f6e0aec02180b10a820ad479940b180620cb2040c081004206b401883750f2a257430992130082481a040c02100620dd43ca895d010101ee07a807a810315f4298811312ae482a03dc4911956)) (q (ReplayFast.packedGroup 6 0x1e624080ee80e312bc0218b9a80db016c09f800a80b7002c305801700b6400406b913480b7005c00580e30c1612bc80983271d79003e01881628017005c005801f001e408c8bc91b10a8a016c8e284270c060fb404683f31e36076c8df405b801e002c00f8017213a45e40649022801f002c00f8017001e01d4824801f002e404c00f80171fae08cc10d403f84364122007c00b003e005c007907d002e002c007805b007e007c0718017003e0fc4846405b803e01b201fc01f217d009600f8ed48047007c853400f8046002c00f8017004a003c8b080f92269003e00b801f0082457c018800f06ea1e544ae9134801f01ec00740258016009400b803f083d0096011800b003e151400b802500b601c4213860307da461404683f31e1a465407985a080e3005c00f80d92335016e00f8094804b007c00b802500e24672012c03f003e467400f919b003e00c425582050a3e4662011c00b003e005c0119135004a03e48b04025802e002c00f802300f244d4038870d22bd008e005801f00f2009407c8055005e007c00b803f06ea008c3db840d070a0f7c90d40258016007c03c80250d2a005c2a28b9b012e466c0468082804b00bc005801f002e00fc8ce8071004a466c20681d8807f007c071401b8436417a005c01b007e002c02d91b7228a45fc851801323b640a4051813d05ad028e05191d90cb6115c17340a3805e0dd43ca8ccd02ca3c8202dc00b007e006c02d902f1ffa028c8078fd303e640b432d848f1fd201a6146840e80b7002c01f801b00b6452c898907900d2434c247865b018901a60da8069018b04048a440698cb6115c0d5405b801600fc00d805b00d2031484d8013036a0f940908165027a3b9a062c101018a004c08081b5025204f48808547084e180c32d83ed08ea0fcc77381c1041e19bc67b90fd02670d741ac4129836a00bc08b40c5a372031432d848f21ed031601781fb1e3101a68bb801307ca04f4872405ba30646ec85281b500b6440c1b5837f091e196c8ef8bcd0f2a135c31c83f307de0fac29681b680b700bc0fd8f26801700fc00d800b00b645bc89c831f01f20bf202dc05b1ff640343838fce80b701a402d82650189039e11a8434818b2dcc1f8405b8496016a04bc02f05160312034d1592276421c39182330f2649ac3ea90e3091e196c8ba8f07194e003413b842101c203d47c6400b807e006c0058097206e3f740349018812f025c073801307e2004c09490ef091e196c8d680d9212504a61459093005e031421681c32359039e85680f92315025e8d792010026107c865400b807e006c005809701da04a40738383245604cc09ec48f06d60dfc0e683f307de0fac296834b110104ce09981af02123f32099c29b04661102073cfd101ce151c21386030cb60fb423a848f07e607047f38351078a0d4c2b04129a0223f540c08eba82333f9c7a7819705461c8439640e78996407204bd03d203e3f8c764823302ca0c140ae8203040a1e543c6906324f60ba40a283df080e025c82c8353083a0d3c07384a50655002e08c800b0026016a005c119007e04a4247865b00b6002c5cd813d1e6504a608c805b02662e6c24c81b51495046601f801b0232004c0948143091e196c86790991dc20efc10289932199050e1f290748253004c01884d3028504668c890b30e461e4c935838524061f54888848f1325045e146843082230a8c390892681b30a2401880c4807f005c01f915d227e400489a826520f900fe00b80d922f2470481181b5002e00fc8bc4101847a10d206cc01701b204042578fd68203004c85340d98036005c06c901320921c1c82140d9802e006c06c84ae81e708141ef919881b3025400991e50e0e47aa062c4c3194d016e14480888037016c303848d0b0a09d4600865b0846006c0b983a103aa226202dc01700b6003c062402586ea1edc012919b22f20f7c5cb9198818b005c08080c522ba44fc7c091350056134a062c075004a465c1648f92801f1a947d4800f229901d68098055200101b683e80552119016e06c805b019e010403c80170202044432d8457018a0394303842707da044c017839325960dd43ca8105002e03cc05e837300da0e6403a866f25f2017202dc017019e0364088807b00b5044680980252001016e06c80cf00f2005c080805b081a2d7c22b842d005e0dd43ca8105037a044c0dd811701e602f456f828704fe3c6a080d07d004a4232079d1972382068c8ae405b87d2016c8cd823722f103660678017012a0154056c9812299025689a80132309016e02a915d22be41f40da84f280970dfc3084017802e0d8c02d80950a8a012c039820d0a6a084406c865a812b005c02d8363009603a4106404b802e09a402d801700960854305821903a207f4080817725c1016e02581931831012e00b804b041a016a025c017015a15143058363084e0d5c1ef804b03d6020a025c42716fe012c0bd405b98320cfc076805b0026046404a405b9832005c05680ed06c61514094833f080a182c0998369035a090c03c80f501e609ac1cb89f11386100422b848504ee0c44088861700b504a619f805516e6046608c800d01923c1208cc0c922ad02b605680170a7201ca056cc1906c603b419f80ad0cb60d5c22b80790232004c005813305563cba08ccb7305560aea056cc19002e03b419f860b06c6) (ReplayFast.packedGroup 6 0xbe36b8322801f005c00f803f001e01cc00b801f0376003c01f83d701720a9403c802f0c76151c21386030046016c84490a3214a06b4251828d181a2bfc446879d021a042c915841b0b72206412987bf047d016e2a386030172109c011863b002e007c0dd83d7050e016c0d68c9b0212303457f8229045600340868671083620643b180af094a276202dd0992126279c02d402f807e00bc00b801f001e01ec8448183214901ee017828700f6425c16e90c880f70a1c38682fb038901e601780b9007e005c00f80cb06c101ce020907520d20444837400f801e01b62a384270c06005c01f865b07da11d424081c119ee037a011cc4d25f60bbc33a400f808200fc00b801f001e008c879912b225e1c1c8804023807e003c0118017003e01b48ec918123be0a34178840e80db0f94082824900820a940068f15046601cc1438b6f161d008e8c791b901f24812007c017003e00fc020802300da01e403d90e5001e0b5a03dc41f01b243d203cc00d06323bd407c8ee680db0f94082806d002e007c01f8041004609240dd82a5001a01e479382e5053a08f41468bf680f3092402082a5046e01ce00b8287161e047c27f83a717ea0df2036c017003e00fc0208023049206ec206841d08462dbc48d8345069601b40398237095e019c18c406d820a01b4066837708ae01e40ec8147085a0a348c14079847608f411b82e480e7440c87282d7047a06b436b8c0880db041403680110cfe07640a387a322fe016c8c1406d854a09e44ea8b0e8083005c247836b008236741f583a703c5010604a80168047032c12481bb054a008c25e80c116de305c5fb8643181900fe0678016804b109c60040238376032c31d81bf024a439c07382de802f005c0119031007e0094005820d004a182c00585470d6203a201fc01700460094005803f018e410201fc00b043e005c01190131fae411c01f8403208500fe00b80230016087c8238fd7202608f44d4904510523af2012c0170046408c01290490512008c00b90231fae109480940258046005c01290471fae408c00582070082410c02687d52025009601180171fae008c00b9023046e00fc00b8023204608dc00580250a8a26a461090450a6a4104221836f081a0a1c03d4025802e008c82184032025008e036820100e600940118079002e023485e407980e601b400b807909ee427203cc07300f2020a039c00b004614d4039802500da01e40118017011a0324096408d8a820232012c06d0402009400b909d002e01e40128083022242e2041c017217d009600580230a6a01cc00b800b004614d403c806d004a150401881ad0106003404891c72382045c0268101238a109c301865b07da11e424284010276018c18a85f312a1024601880f909a6485a041cf3d01f23c6a012c073004901e600580230a6a150400b8607184201b403c90b91daa429c0da800d0062020c058909c81071364084856300f732ac02640798016087c00580230a6a01cc00b806d00f247a479d8083238901e6064806d802e3c3425b91848047008c00b807b0ac601b403c8603214e42dc0d683ed07e6083c76a407980f2008c036800b002e487401881ad095a08348e2407b80da080400b807900da008c012812d05c246fc0d68603084e0fb41f9820f1e3501e6036800b00f2181c10c875680f3008c036800b002e01e410391c5035a050402f4079804601b400b80790a8e471490a8141023901e6303858b0015008e03c85450016008c30586b08047005c03d909d002e01b4011807b012100968d880f923d5008e03c806d0016005c4d4807b0046427485d90b70d0a009204bc00d00223a92041c00d030901e631d800b041a005c03d909d00f201b411a843b175901ee064806c80f301b400b91b101ce4792036c01700da46148ca919b084e180c1f683f31e1a026c3ef8017230a3c3400683b680db002c31d820d002e01b48bc919d002e132c846406d80da002c00b89a9230a46548bc9199211a08dc03c8cab081a1112036c63b001608340368017232e45e4088919c80db005c005806d232e02f4018843f04ee33ea036c017211a01b431d8017230a465c8ca824922f2466411b867900f232ac0dd80bd190a301203cc017232a4664026802f020a02ac2068f0d057a0fcc632407180620dd2036c51f002e0134017918503d23c3202dc28d0e55002e005805b012e020c02d801f001601c4036807b01da01e400f860b20ba05fc7fb408380f601c402d8083091e196c80e408380e2016c00580a3084e020c5bf90111fce405c1f98035057a3ada051c071203a01ee005805b00e203b405182fd0176031402d807101463ffc00580ed00f5031630583bb016102ee0388ffb0147016c03880ed01760314051801f01c6053c7f940e38712490420184a31f99031605d806d0016016c03880ed003e417c81e80c51ff2123c1b58a4306fe0fcc0d78fe3067629cc5e640c580e201b402d80bb001603b400f905f0c1605fa05dc05b00e201b4051901f003e406405d83ad08ae252c08c40bb851a3f9a03cc547084e196c041807880e3002c100800b00b601c4899824b070e135c05d90d1091e0dac521837f0ef902ee03882a304960f0a051c00b00b6025e24789f1012b107405d408382261504213865b16fe11d40e0866f19ee04ca03dc48f06d6290c1bf83f30471))) (q (q (ReplayFast.packedGroup 6 0x48ac3908de3106a024a053c031019d024e7588edd175a4a1c1fa82b280d70ae4074806781aa0d2200bc001002e016600f80cb006f0e0c090922b1ad60912000c01700b2005c01b8067000206140188fd680cf024c119827d009a019c006838d083201ac214406780ce3af2049c1e91da901660688037a14e478c0558f28802f14d400b8585003e261c04e80370572017c00080311fbe3f8402c89e080bf037c00683131db6039c75840378196017c85690b101ce3f5200bc0a70a82005c05a8037028202bc0008035009a03d49708203044a07b43db80e307ea42ec0499218815f050400b80af001a0dd4219879504062cc4970816101ea334c026827d217902be79d84d91d7900de2a080170c02036401a804d01ea02bc14c80e101b64b84373847f09162de41128675069600dc0d240d98a6a07a406c40eb840603aa06cc1f51da902d629a80b4814f14d40538987003e14d406c82b901aa037c074c03100563d2206fc3750f2a08c4864895d1fb9036629a80d9006200ac7a940d98196036411a88b302be064419e40d9a1620adc26991fe814f029c068c09700420d22053d0a71f52029c79440c9802205641ca40078012001a00cc5fb13be089436780190fc6102416340c7a3f6257481a40c58a6a03da058c04f016102d60fa90a681630d1c81d40af802e14d40428048815b06bc45a40a98e4237640158292814f00240c24091807e098a045c38907064904915829280ef00c4021834880eb013c811406f88d24992030c28908d20e8c3d080d88037006c0c640539ef2096c77a404f835a02dc5c68120809305bc0a840418322012201fc1e700a500de00582b08067010404540218062031a00bc171039d000e0008002800b005c002800b2005001600b8ffb0042001418480748043005c7ff8ffb004200cc80080371ffa0ae47e74037802e3fec17e81af015e1f9a019c0171ffe0cd48064021802e3ffc8068ffb20120fd4010900105fa03b40d78389070e49042518fe51d6a083c80285410692038c0544021802e403423480171ffe2ef480440178016005c8a7803106ca0d2200bc017049612ba00bc033007e005c0028037004201840564037800a00c48ae82bb035a0e4c21883fb0fd209dc0c8812e8067005c0198195006e12bc1a180f916e500de8b0915922960ae48434033807e005c0ca803306860954144804e806700cc00387ef006e11a414783f1228900de8b780372295013e12a8091057500fe00b8329002e12bc01f8b7304ae0d0a01fc545064100f607a89ab04ce4b8201bc39b035a00cc04484d50aca00dc1418849022a170200bc017000a00fc0278017000a02c401e807700de029a03bc46b018a0d0c15d839b016901be07a806f0b8e06441fd834300ee2dca062c859114e04aa058c0b1009f064c02740b1802e001401e803301620324053846b01a20aa40629083082645c2068c3430e1a0932064c0f500de171c0c883fb0686093411a893c8163005c002803d0162029c23583e506862dcc143896c818b11ac0198565071a04ac3db876907e60fd4064913c816305b407a806f0b8e165c2d180c4807b069c00bc017016200cc1f1803d016e0c041a48047048100f6151872100660f8c1bf8363016e213c0c889cb007902c68ac8e131c2e00cc0eb82a3035a02dc21f8dd902420ab45d681c905a6094c4de87a70331005e0688017007f00c40568348802f007c00b916d22e645548a380311e06420c0068025016218148b840178546037c00f80171296115c5de80310706210c2bf913d22a6032c0d8815b086a035c0c882770452149c30281f922ae130436b803e802f00c400b40e389ae202419d833907ba0dfc1a9840d07920d4206fc255076d0346068807b22de099484340d1803e034206cc1ad076503468b0807b806201ea02fc23300bd033e01a8fcc819b138c09140c9850e03444ba81ee812708dc209809303d901be18e806e818f00e443e40c58792043a030c5370afa0e6c0d98031026a064413786f90f3a0dfc4218061127d030643d844f135502f6249866301ba13b432b40bb854e059a05cc46b00320fcc17c929906fe2014416837080d7378c13b820300d500be209802e80e700ac03940b380560e7a057c22900bd00962098024815708cc14240a9806200ac7a640a38afe0f8204ac53f0afe14c495a402f851200ba048c46907a1023626d818c81070a8c14489fe81030fd41c08011047101ee0d684ac80f3004460c4073832e0632036c28905d9016e0088c3c80b31ee43564053909a01648474041802600447bd403f8bc616f2012c6d70151008e0b48120803700e401a804c802f064c1a4400f88de10f2005c06d001e0834005400f801e005c00f801b004a01040118ff91fce3fa47e687071fe5008e00b800f003e008c81b90191fba40a420b800d1d85008e00d86030a8e109c00b804100460094152801f0376003c01f900f1fa640bc251828d035e1e7457f8c0d2456052a01fc00f0036010401f8fd1099e020201fc017004a25ac3839011006a08bc43b8eb68037006c0078017003e01047f9801b001e01047f4801b001e01047f380530239006e0078017003e07c40078017003e016c82e80b3007e006a02dc00f00b60a2c0398fe106ce3f42039c28b099a1c1c80e405b801e016c7f081d31fa1016e007803f12d5) (ReplayFast.packedGroup 6 0x24003801b044a14ec0168041204100b6112853b0002010429d903d0512255400f80ca8037001c004801b044a030c4ef816105d600642388fd31ea240b401580be80370024003822501860ae44ef816101aa11c400c80e9039500662a380a2800f00b4048802d000205f4151926b1bb2001c00c90b31e6a08cc0fa8c310a6a47f200cd26b00020a2410d81ef0466080c857801908da006c8354007800e08cc0c2874b05b5001e7b28ed30056001a016c009005a0a8c6ec8035008e0fd40228539009d011e023902a806b0e1c1518535009e00d481583f50682150407183c51fd1011e791825923a900d629c8034808b409c2f48eb8806b0a8c0278f510152007c814402d801201ac29c803500120ae4000817d009e1054935802d177a115c01d8fcc805b4334838828916ee006a00bcf5b1d8a00ac0f44009802e005400b857903420022010c0f525c10026016801713be05842bc8191008a409400b85790322002401c806d004100b6004801713be05842bc8191008a00840238049005a3d42024c0170af206440048021008e277c0b080452041011e01c806c8043002401c800100423e9c0eb91ba8043000400b82db13be058400485790322011429d8021082a011c7648f5f070215e40c88039000e02341ca87ef04ee1cdc500805108ae039407040478072014a010c0012079002600b89df02c215e40c880010012011c0229023012e064414480210119011e00085790322002404b847b1f7900267d491b123d63ca401582890012023201bc21901ea26ac25892e0802f14e400b401b90f626ac227840b096612ec01d819f1395005e00b801b0432030a00dc04d006e00e400d8049002e00d400081a101fe1b4c02c804721f501661518721059a128c1bf89472395013601b8049009700e4144817d054649ac3908b32808f00ec02589ca806f00dc00dc01b00920cd400d8049002e030c101804723860a240f787b324824a1c82240478186080c00083f500ea00d414487e5008e146a024c0010092474400081f52189012600b801b0092000402680f720c5013601c800101ee0e2415192410f7201340c6819102aa080c0f7902e809b09dc1c388090d4e03dc1fa80011afe115c5758ff8809300040279048808f013422b803b81ea27ec57540358442067c0aa401b803600e400b80350186080c10c803b2366307c256403b807604dc02c846900720a240f78c5f0f6e1ecc3f69241257601bc5f583b30d420ebc0d484c4806b0004027903c8037013c81840178a72005a00cc2890745005e00b8219007e054c0b080190036011c0248fc5054637646668f668037006400b821902a6058401f8001008e00d402f82d51f8e006c7b4405f9ed60a847e54049843205540c88381007208640644047802e086401a80411ea900d615780188037034c1ed4019802e00fc10c815302c2010481d82a11fa9005e0008019002e006c8ee91cd23863e8c016c4690059006e00b801900363e7c03c91bc803700041fa807501023e9c05082c4802f006400b801b241201e47e1401b800200d400d800100220e0401c804720c64334217823308521e54075404780720fc403787ef000e3b1201ac00124363ee400883f12089005e00c8035002e00049068fb5051200840088419216900d600083f5006a00e4040830103d23aba01ac001055e3ef404b83f11ea9006e19a8fc88033006401080348033000400c92031f5e40e41f880091e610066010800100323ea47d58fb300c23d4a00cc001003247d481980f92151006600c8289003611a41d187eb0f4201bc0c680470719006e81883f100123ca200cc00105b60d22000c00b0036000410c8cfb04ee271c00c801f0091006e00086090432271c67d827703fa0a8c39082290035012605682cf087d000629c80190002012400f91cb011600c48124049803200048de91b3007207a478e403581420d2200cc0190c12086467d89c704ee07f406b80348037029c00d403585461c841c1922b045201240a6819107ce006c0c6801f006a3fca024c22903bd006602f80010a72026429c821f003202740068387009e135c7f4902b205a0fd40cd833b204e0dfc024875f0702408a04ec03503d202660278eb8809314e47f48f510342012202fc09d00be182410c8cfb138e09dc151817d0eda378c3ab80391fd61f6c04c888880bf000404e9021018a017a053c19103be053204ec0010122182410c809383fa08a41518dd90126007c065815e8127041c8184091a042013c29a805e8083054c020815480bf0b6478c8023236901660279020807f08640984001807e000410f8059007207a47a084d91d7d016610f800123e61364819401786c6008400b8348807f000402c80910a6a0a8c6ec8093003e00fc056815e80b3000402c82a31bb2017c29a8093003e02748258ebf08ce413204ec2a31bb200c40f486651dad024e81f8f3704b2481a02cc601000247842c2825d00b1019e2c2809c80bf261c01bc04f207d005e008800d1d4d00060008017006e087c60c800d0a72068417a80f71d8d00662be809d003100de0008363002e00840338349070608cc4d981b8802f087c00b82a3006e37640d680c71d761a5c81d40178a6a02c2000c001003e005c15c806b0cce029c055805f0a76024a055c2b90b0a151c4c38c4101270e0c151817d03d2)) (q (ReplayFast.packedGroup 6 0x265c8bd924f00a1010600580010a7200e4176819102aa0864025917a801f002c1c492bb0fd2490419a83630d2a00048758855059a0a3400788510e5a03c41bf86a10b76064429c86c1128e4682017cb9b005d009e0008027003100360068041038d01260388006808f055c0c44045802e45fa021c01722ed01060098e9e807f004c7ca4019a322006478b403b800200d2019c02121cd00b68bb8023226645dc14380b9060e00f2011c5390829006e010801b0066004429c8f6f110a10547c7401b8716006c010c0290026001c018801d84e60d22009c023003a00b4009803f139624640108041096a018c2718c590086049a00ec013056a0084060801d0baa102401d401d808a3164009801d01810116016801301820084093830f139901060168021008100ee18b89cc805b004c01f8919056a008401180871376062c18b4023802600fc48c89ab0182021c18e92d8803b09b401140138042004c185801d15d60a6401d401d805a064422b801d09c6316413b804506fe0124023801d0026141418692d9135501263d28034808b00742838048803b007428684b30089011e00b8203030d007601680130616011c14c857d18b20bdc00e85fb191d0076186830b056a002c010822702f1004e01080f500260b0414f80bd01ea00840058191002609dc160829f005200741bf80350f4a115c32b85050a060374277819d10c6102c14a401d803a012607a8a38803b002c01080f500260b0414f802904ee064428785070a2a195c22b801d0d56124c01a87a506fe01741ea85a7146e14dc20540478016008424a803a80870c3c043404195d60afc01d403f92320f3c4e54021804200b62bf83910755008e07a85c725b20c3c3654021804200b401a402186c6010c0208021004626ac07a829104d600fc0fe40438042008c4d580f50c1628a4148826b007f099c02b402180460c74010402386c603d41098217008600fc135802300ad00fe30481f7007d008e187804306c603d4011850502461414286822d1511008e011808f008b03d451b40438046023c07a860b072d008e10b821301ea1754011860b080209ac02b804301fa094424280dc804717541b18023042603d425d8041139609ac05240238baa0874205802d0046001400383630062175410b8213040603d428a844d089628e4020833f06fe09ac0528057123207840f28577008a3c2c1e09188808b1754282802d000e00c41f980f50872115c32b404381ea01740ee89ca808318242ff803f03ee0a5c43d89ab089e102c281850f0966048c07d403f81ea2bac62c84e3092a14342598a36807b001c8c684b71e2500de0088103000d00d68c280191e1900be2578006804703d410c803702a626ac0aa8271010a0a5c3c181f8803312dc003401381c2033406d4007a022001c01e9012800f40440038013000a14e42bf800b202a05f46f1886724aa2a6c80e8eb70032405c2e685ff006a0fd466f8fd08033002c80a809b07ea005401a40138016405443392552022004c0038023203a006404a8035202e1eec1aa8eb68047008c80f802f2021008e34a90110032008a01ec3031d6d006600385ff007a00143078019203a3adc017901f00ce405c3bd811a807b00540034023a03e16140059015006a0fd401f901d0c02008c002825d08b1008e80f8035007e40742a388210c0204dc00980231e9e02cc003402f800e002c80a802f08da3f9c1c49241007e00d410e8a530fce09dc01e80731e9d00fe005901507ea091c7e8402f801640540ba8fd0800f0e1c00385470afe00bc0059015007e028c01a403f9012135c1fa8728805f003475b4007a03a002c80a900f1d6e007c003901900fa104c1408035007e405c05d802f06fe1d7c80f403f8016405400f8067203200bc80f4035a072406c0008005002600d400f8c19208900d680d800120b600141688ec48053000402a8004804f14e4442402580aa004c1af40078052422c17f908d000e42547678025213217ec0339091041617a2012c01f004e424a003d08d21160bec003801f004a424a003d08d213216140058007211d00a6845802920ed0096144802480531bfc7e8402785120bec012c0891fa1008e13d9010800f0fd4003401b80363f9c0138f6e803700a40a440178046009401682a30f16006c00f803505a2093c00b9028806b008c012802d002612bc75c401b8046009400d802d8046009400984af006a00b400f8ec3062a13d404a8ec708063ac201ac013095e004c1a480391d7a00b60b2800303d100960118001004a00c44618002804b0d24000804301d9008e0008004803711543ad4017835a02dc09c81208013314c03f89291851001e11c82611afd00060058017000e0864000801b20650006003800906c6005c000801f004600fc10c801b207a3f5481d8025206d008e10c85270125005e0048007003e005c10c8023005a05843b581530a4e05ac0ff402d815a048200bc009000e086400d8017070e20241fa801f005a118466f80231d8e17a482b40238432008a016c219003634541118161062a0a043848fdc804714e40984017803e005410c80010036418c7ef905b1d8a0094006906100d204c47fa8037002d006e3ab85270081001e0038023204a006c78e40238012001c000801f015a0e0c6b78fd900f6431200dc1ad009e008c29a91c8800f) (q (ReplayFast.packedGroup 4 0x86c3908139008d002e0038001000a08241a48289004900260148004800f005c002c02f00030014003800d0186000410c80428003002c000800d001200d406182030a72461c0f3801103de1ecc0078021005a439a007c00b006a00e48c8809f001d0046144828700664642007c00b230e49043f492bb031a063c037836d0d461a840c8837f0b761b044a3918a801b00047c8802b0039001e0028007001a000400c803b0012006a006c0050002001c0138c1900220032003c005000e002c00082a3001e004c005800122f6008c875400f8016003c1f9838924821a54000821913b60054875872d0322055429381ff03fa0b0c23240158016086412f8387000200fc29c800b005600040aa8153032205840ac8f0f06620512007c00b00020a8c0078013807e00ac032400f80160e24920800121d61cb40c8801322f6086400781548027002c0008415001f14d48cf85e91e1d001e002800f0076000400f80070062004c08881e91e21004e0008007003e0e1c40483892482005401e83f5192600dc020801305e60122020c001000e00c40f48040806f000401b40158af200540c8826f008901060008e9e801f002c00083351c4e389401c8389070e1ce43f484d7001e00fc00883811402016c11c896908ba118c21b83b10a7214043bc80410512) (ReplayFast.packedGroup 1 0x50002002403b800b000e000c0b28ec8800f001c000800500160a2415180030106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33618 : (runProg 6 (evenMask 217) (s33618,get4 s33618 0) p33618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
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
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h67 h74 h85 h98 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s33618 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R Z7087 u71 71),(R u1 Z4 1)⟩,⟨(R (R Z1306 u73 73) u81 81),Z4998,(R Z7765 u98 98),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u74 Z2166 74),Z5527,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 Z2930 113),(R Z6362 u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z379,Z3870,(R Z7316 u75 75),Z379⟩,⟨(R u21 Z1480 21),Z5086,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2332,Z5681,Z2332,Z2332⟩,⟨Z3077,Z6664,Z3077,Z3077⟩⟩,⟨⟨Z721,Z4733,Z7442,Z721⟩,⟨(R u32 Z1633 32),Z5225,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2471 48),Z5839,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6802 u68 68),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u21 Z1045 21),Z4907,(R Z7586 u83 83),(R u21 Z1045 21)⟩,⟨Z1931,Z5347,Z1931,Z1931⟩,⟨(R u113 Z2718 113),(R (R Z6106 u71 71) u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3488,Z6951,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,Z3759,(R (R Z7118 u71 71) u98 98),Z161⟩,⟨(R u74 Z1350 74),Z5016,Z7821,(R u74 Z1350 74)⟩,⟨(R u99 Z2223 99),Z5546,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2979,(R Z6418 u83 83),Z2979,Z2979⟩⟩,⟨⟨Z522,Z3983,(R Z7347 u75 75),Z522⟩,⟨Z1515,Z5137,Z1515,Z1515⟩,⟨(R u48 Z2350 48),Z5710,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6720 u68 68),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z774 u71 71),Z4772,Z7472,(R Z774 u71 71)⟩,⟨(R u96 Z1654 96),Z5259,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z5871,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3328,(R Z6835 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u118 Z1140 118),Z4929,(R Z7614 u83 83),(R u118 Z1140 118)⟩,⟨(R u99 Z2004 99),Z5376,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u118 Z2778 118),(R Z6146 u71 71),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3522,Z6988,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z262,Z3800,(R Z7146 u71 71),Z262⟩,⟨Z1390,Z5040,Z1390,Z1390⟩,⟨(R u48 Z2261 48),Z5570,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3009,Z6518,Z3009,Z3009⟩⟩,⟨⟨Z627,Z4231,(R Z7377 u75 75),Z627⟩,⟨(R u96 Z1547 96),Z5164,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),Z5750,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3158,(R (R Z6742 u68 68) u71 71),Z3158,Z3158⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4816,Z7515,(R (R Z905 u17 17) u50 50)⟩,⟨(R u99 (R u67 Z1798 67) 99),Z5277,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6008 u68 68),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3388,(R Z6867 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z4947,Z7708,(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R u48 Z2050 48),Z5403,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6268 u75 75),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3589,Z7018,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3850,(R Z7170 u71 71),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1432 32),Z5063,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2307,Z5597,Z2307,Z2307⟩,⟨Z3038,(R Z6560 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4419,Z7409,(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z5195,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),Z5787,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3236,(R (R Z6778 u68 68) u75 75),Z3236,Z3236⟩⟩,⟨⟨Z989,Z4861,Z7545,Z989⟩,⟨(R (R Z1870 u68 68) u98 98),Z5322,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2666,(R Z6064 u98 98),Z2666,Z2666⟩,⟨Z3437,(R Z6918 u75 75),Z3437,Z3437⟩⟩,⟨⟨(R u96 Z1244 96),Z4973,(R Z7741 u98 98),(R u96 Z1244 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5459,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2839,(R Z6310 u98 98),Z2839,Z2839⟩,⟨Z3654,(R (R Z7066 u71 71) u75 75),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3704,(R Z7092 u71 71),(R u1 Z36 1)⟩,⟨Z1325,Z5002,Z7800,Z1325⟩,⟨(R u74 Z2178 74),Z5531,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u113 Z2937 113),Z6380,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z405 u68 68),Z3874,(R (R Z7321 u75 75) u83 83),(R Z405 u68 68)⟩,⟨(R u21 Z1484 21),Z5097,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2336,Z5689,Z2336,Z2336⟩,⟨Z3086,Z6694,Z3086,Z3086⟩⟩,⟨⟨Z737,Z4743,(R Z7447 u98 98),Z737⟩,⟨(R u32 Z1642 32),Z5234,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),Z5848,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6807 u68 68) u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4912,(R (R Z7591 u83 83) u98 98),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u118 Z1953 118),Z5357,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2763 118),(R Z6116 u71 71),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3495,Z6956,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3763,(R Z7124 u71 71),(R u1 Z199 1)⟩,⟨Z1360,Z5020,Z1360,Z1360⟩,⟨(R u99 Z2232 99),Z5550,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2986,(R Z6424 u83 83),Z2986,Z2986⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4027,(R (R Z7355 u75 75) u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨Z1519,Z5143,Z1519,Z1519⟩,⟨(R u48 Z2360 48),Z5720,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3138,(R Z6725 u68 68),Z3138,Z3138⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4779,Z7478,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5264,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2511 113),Z5930,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,(R (R Z6840 u68 68) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u21 Z1149 21),Z4933,(R Z7619 u83 83),(R u21 Z1149 21)⟩,⟨(R u99 Z2015 99),Z5380,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u118 Z2782 118),(R Z6158 u71 71),(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3530,(R Z6993 u98 98),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z267,Z3824,(R Z7151 u71 71),Z267⟩,⟨(R (R Z1410 u75 75) u83 83),Z5046,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨(R u112 Z2275 112),Z5576,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6530,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z634,Z4299,(R Z7393 u75 75),Z634⟩,⟨(R u96 Z1557 96),Z5174,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),Z5764,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3181,(R (R Z6747 u68 68) u71 71),Z3181,Z3181⟩⟩,⟨⟨Z920,Z4825,Z7520,Z920⟩,⟨(R u99 Z1808 99),Z5292,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2628,(R Z6024 u68 68),Z2628,Z2628⟩,⟨Z3394,(R (R Z6885 u71 71) u75 75),Z3394,Z3394⟩⟩,⟨⟨(R u32 Z1212 32),Z4951,Z7712,(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),Z5412,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2820,(R Z6280 u75 75),Z2820,Z2820⟩,⟨Z3615,Z7035,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z310,Z3855,(R Z7296 u75 75),Z310⟩,⟨(R u96 Z1446 96),Z5068,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,Z5612,Z2312,Z2312⟩,⟨Z3045,Z6606,Z3045,Z3045⟩⟩,⟨⟨Z680,Z4551,(R Z7415 u83 83),Z680⟩,⟨(R u96 Z1601 96),Z5199,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),Z5810,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3251,(R (R Z6783 u68 68) u98 98),Z3251,Z3251⟩⟩,⟨⟨Z999,Z4868,Z7551,Z999⟩,⟨(R Z1894 u53 53),Z5332,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2672,Z6078,Z2672,Z2672⟩,⟨Z3446,(R Z6929 u75 75),Z3446,Z3446⟩⟩,⟨⟨Z1255,Z4978,(R Z7746 u98 98),Z1255⟩,⟨Z2121,Z5484,Z2121,Z2121⟩,⟨Z2865,Z6322,Z2865,Z2865⟩,⟨Z3665,(R Z7071 u71 71),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3710,(R (R (R Z7097 u71 71) u83 83) u98 98),(R u1 Z42 1)⟩,⟨Z1335,Z5006,Z7805,Z1335⟩,⟨Z2202,Z5538,Z2202,Z2202⟩,⟨Z2958,Z6396,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z504 74),Z3878,(R (R Z7326 u75 75) u83 83),(R u74 Z504 74)⟩,⟨Z1498,Z5105,Z1498,Z1498⟩,⟨Z2340,Z5697,Z2340,Z2340⟩,⟨Z3103,Z6708,Z3103,Z3103⟩⟩,⟨⟨Z741,Z4752,(R Z7452 u98 98),Z741⟩,⟨(R u96 Z1646 96),Z5248,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2479 112),Z5859,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3320,(R (R Z6814 u68 68) u83 83),Z3320,Z3320⟩⟩,⟨⟨Z1095,Z4921,(R (R Z7596 u83 83) u98 98),Z1095⟩,⟨(R u118 Z1960 118),Z5363,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2770 118),(R Z6126 u71 71),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3501,(R (R Z6961 u83 83) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3769,(R (R Z7129 u71 71) u98 98),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1372,Z5030,Z1372,Z1372⟩,⟨(R u48 Z2247 48),Z5562,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2994,(R Z6440 u83 83),Z2994,Z2994⟩⟩,⟨⟨(R Z588 u10 10),Z4123,(R (R Z7360 u75 75) u98 98),(R Z588 u10 10)⟩,⟨(R u32 Z1523 32),Z5147,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),Z5731,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3150,(R (R (R Z6732 u68 68) u71 71) u75 75),Z3150,Z3150⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4797,(R Z7490 u83 83),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z5268,Z1723,Z1723⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z5954 u68 68),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3352,(R (R Z6845 u68 68) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1162 21),Z4938,(R Z7689 u98 98),(R u21 Z1162 21)⟩,⟨(R u48 Z2035 48),Z5393,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2786 118),(R Z6234 u75 75),(R u118 Z2786 118),(R u118 Z2786 118)⟩,⟨Z3555,(R Z6999 u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z272,Z3828,(R Z7156 u71 71),Z272⟩,⟨(R u32 Z1414 32),Z5055,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2285 112),Z5580,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3029,(R Z6541 u98 98),Z3029,Z3029⟩⟩,⟨⟨(R Z643 u9 9),Z4379,(R Z7398 u83 83),(R Z643 u9 9)⟩,⟨Z1572,Z5183,Z1572,Z1572⟩,⟨(R u48 Z2406 48),Z5770,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u118 Z3201 118),(R (R Z6768 u68 68) u75 75),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4848,(R Z7525 u98 98),(R (R Z932 u66 66) u81 81)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5303,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2648,Z6042,Z2648,Z2648⟩,⟨Z3424,(R Z6890 u71 71),Z3424,Z3424⟩⟩,⟨⟨(R u32 Z1219 32),Z4958,Z7717,(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z5417,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2827,(R Z6288 u75 75),Z2827,Z2827⟩,⟨Z3619,(R (R (R Z7055 u71 71) u75 75) u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3859,(R Z7304 u75 75),(R Z323 u3 3)⟩,⟨(R u96 Z1456 96),Z5072,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2317,Z5658,Z2317,Z2317⟩,⟨Z3049,Z6624,Z3049,Z3049⟩⟩,⟨⟨Z695,Z4619,(R Z7420 u83 83),Z695⟩,⟨(R u96 Z1605 96),Z5205,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),Z5819,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3258,(R Z6789 u68 68),Z3258,Z3258⟩⟩,⟨⟨Z1030,Z4895,Z7564,Z1030⟩,⟨Z1905,Z5337,Z1905,Z1905⟩,⟨Z2676,Z6089,Z2676,Z2676⟩,⟨Z3452,Z6935,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4985,(R Z7751 u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5505,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u118 Z2870 118),Z6334,(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3671,(R Z7076 u71 71),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3724,(R (R Z7103 u71 71) u83 83),Z154⟩,⟨(R u74 Z1341 74),Z5012,Z7815,(R u74 Z1341 74)⟩,⟨Z2212,Z5542,Z2212,Z2212⟩,⟨(R (R Z2968 u50 50) u57 57),Z6400,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3884,(R (R Z7331 u75 75) u83 83),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1508,Z5116,Z1508,Z1508⟩,⟨Z2344,Z5704,Z2344,Z2344⟩,⟨Z3109,(R (R Z6715 u68 68) u75 75),Z3109,Z3109⟩⟩,⟨⟨Z749,Z4760,Z7465,Z749⟩,⟨(R u96 Z1650 96),Z5253,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),Z5866,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3324,(R (R Z6829 u68 68) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R Z1121 u54 54),Z4925,(R Z7609 u83 83),(R Z1121 u54 54)⟩,⟨Z1977,Z5368,Z1977,Z1977⟩,⟨(R u118 Z2774 118),(R (R Z6132 u71 71) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3514,(R Z6969 u83 83),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3793,(R (R Z7134 u71 71) u98 98),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1378,Z5034,Z1378,Z1378⟩,⟨(R u48 Z2254 48),Z5566,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z2998,(R Z6496 u98 98),Z2998,Z2998⟩⟩,⟨⟨Z618,Z4199,(R Z7373 u75 75),Z618⟩,⟨(R u32 Z1533 32),Z5152,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),Z5745,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3154,(R (R Z6737 u68 68) u71 71),Z3154,Z3154⟩⟩,⟨⟨Z894,Z4808,(R Z7497 u83 83),Z894⟩,⟨(R Z1736 u50 50),Z5272,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z5970 u68 68),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3375,(R Z6857 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4942,(R Z7695 u98 98),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2044 48),Z5398,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2797,(R Z6250 u75 75),Z2797,Z2797⟩,⟨Z3561,Z7013,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z293,Z3832,(R Z7162 u71 71),Z293⟩,⟨(R u32 Z1425 32),Z5059,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2301,Z5584,Z2301,Z2301⟩,⟨Z3033,(R Z6548 u98 98),Z3033,Z3033⟩⟩,⟨⟨Z654,Z4399,Z7404,Z654⟩,⟨(R u32 Z1577 32),Z5188,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),Z5776,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3223,(R (R Z6773 u68 68) u75 75),Z3223,Z3223⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4855,(R Z7530 u98 98),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1843 u35 35),Z5309,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6057,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3432,(R Z6895 u71 71),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z1236 96),Z4968,Z7728,(R u96 Z1236 96)⟩,⟨Z2084,Z5430,Z2084,Z2084⟩,⟨Z2835,Z6296,Z2835,Z2835⟩,⟨Z3635,(R (R Z7061 u71 71) u75 75),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z359,Z3864,(R Z7309 u75 75),Z359⟩,⟨(R u21 Z1474 21),Z5080,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2328,Z5667,Z2328,Z2328⟩,⟨Z3054,Z6644,Z3054,Z3054⟩⟩,⟨⟨(R u74 Z704 74),Z4671,Z7436,(R u74 Z704 74)⟩,⟨(R u32 Z1627 32),Z5213,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),Z5833,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3264,(R Z6795 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z4900,(R Z7580 u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5342,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2680,Z6094,Z2680,Z2680⟩,⟨Z3458,Z6945,Z3458,Z3458⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z4994,(R Z7756 u98 98),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2153,Z5522,Z2153,Z2153⟩,⟨(R u113 Z2921 113),Z6344,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3677,(R Z7081 u71 71),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3699,(R Z7088 u71 71),(R u1 Z7 1)⟩,⟨Z1307,Z4999,(R Z7767 u98 98),Z1307⟩,⟨Z2168,Z5528,Z2168,Z2168⟩,⟨(R u113 Z2933 113),(R Z6364 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u71 71),Z3871,(R Z7317 u75 75),(R (R Z401 u68 68) u71 71)⟩,⟨(R u21 Z1481 21),Z5091,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2333,Z5683,Z2333,Z2333⟩,⟨Z3078,Z6668,Z3078,Z3078⟩⟩,⟨⟨Z724,Z4740,Z7443,Z724⟩,⟨(R u32 Z1636 32),Z5227,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2472 112),Z5841,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6803 u68 68),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u21 Z1050 21),Z4909,(R Z7587 u83 83),(R u21 Z1050 21)⟩,⟨(R Z1945 u54 54),Z5353,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2719 113),(R (R Z6108 u71 71) u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3489,Z6952,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3760,(R Z7120 u71 71),(R Z164 u3 3)⟩,⟨(R u74 Z1352 74),Z5017,Z7828,(R u74 Z1352 74)⟩,⟨(R u99 Z2226 99),Z5547,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z2982,(R Z6420 u83 83),Z2982,Z2982⟩⟩,⟨⟨Z531,Z3995,(R Z7349 u75 75),Z531⟩,⟨(R Z1516 u85 85),Z5138,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2351 48),Z5711,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6721 u68 68) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4773,Z7475,(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1655 96),Z5260,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2506 113),Z5872,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3331,(R Z6836 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u118 Z1141 118),Z4930,(R Z7615 u83 83),(R u118 Z1141 118)⟩,⟨Z2006,Z5377,Z2006,Z2006⟩,⟨(R u118 Z2779 118),(R Z6148 u71 71),(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3524,Z6989,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z263,Z3820,(R Z7148 u71 71),Z263⟩,⟨(R (R Z1407 u75 75) u83 83),Z5042,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u112 Z2269 112),Z5571,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3018,Z6520,Z3018,Z3018⟩⟩,⟨⟨Z628,Z4235,(R Z7381 u75 75),Z628⟩,⟨(R u96 Z1548 96),Z5167,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),Z5751,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3165,(R (R Z6744 u68 68) u71 71),Z3165,Z3165⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4817,Z7516,(R (R Z906 u17 17) u50 50)⟩,⟨(R u99 Z1799 99),Z5280,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2612 113),(R Z6014 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3390,(R Z6870 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u32 Z1206 32),Z4948,Z7709,(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),Z5404,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2816,(R Z6270 u75 75),Z2816,Z2816⟩,⟨Z3591,Z7019,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3852,(R Z7171 u71 71),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),Z5064,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2309,Z5603,Z2309,Z2309⟩,⟨Z3041,(R Z6564 u98 98),Z3041,Z3041⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4511,Z7410,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z5196,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),Z5788,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3248,(R Z6779 u68 68),Z3248,Z3248⟩⟩,⟨⟨Z991,Z4862,Z7546,Z991⟩,⟨Z1871,Z5327,Z1871,Z1871⟩,⟨Z2668,Z6070,Z2668,Z2668⟩,⟨Z3439,(R Z6921 u75 75),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1245 96),Z4974,(R Z7742 u98 98),(R u96 Z1245 96)⟩,⟨Z2110,Z5466,Z2110,Z2110⟩,⟨Z2840,(R Z6312 u98 98),Z2840,Z2840⟩,⟨Z3656,(R (R Z7067 u71 71) u75 75),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3706,(R Z7093 u71 71),(R u1 Z38 1)⟩,⟨(R Z1328 u10 10),Z5003,Z7801,(R Z1328 u10 10)⟩,⟨(R Z2183 u98 98),Z5534,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2939 113),Z6388,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3875,(R (R (R Z7322 u75 75) u83 83) u98 98),(R u74 Z497 74)⟩,⟨Z1485,Z5100,Z1485,Z1485⟩,⟨Z2337,Z5690,Z2337,Z2337⟩,⟨Z3092,Z6696,Z3092,Z3092⟩⟩,⟨⟨Z738,Z4745,(R Z7449 u98 98),Z738⟩,⟨(R u96 Z1643 96),Z5237,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),Z5849,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3317,(R (R (R Z6808 u68 68) u83 83) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4913,(R (R Z7593 u83 83) u98 98),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1954,Z5358,Z1954,Z1954⟩,⟨(R u118 Z2764 118),(R (R Z6118 u71 71) u83 83),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3496,Z6957,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3764,(R Z7125 u71 71),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1362,Z5021,Z1362,Z1362⟩,⟨(R Z2238 u75 75),Z5558,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z2988,(R Z6428 u83 83),Z2988,Z2988⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4047,(R (R Z7356 u75 75) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5144,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),Z5724,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3141,(R Z6728 u68 68),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4789,Z7484,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5265,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z5938,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,(R (R Z6841 u68 68) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z1155,Z4934,(R Z7620 u83 83),Z1155⟩,⟨(R u99 Z2020 99),Z5381,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R u118 Z2783 118),(R Z6160 u71 71),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3531,(R Z6994 u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z268,Z3825,(R Z7152 u71 71),Z268⟩,⟨(R (R Z1411 u75 75) u83 83),Z5049,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u112 Z2279 112),Z5577,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6532,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z638,Z4303,(R Z7394 u75 75),Z638⟩,⟨(R u96 Z1558 96),Z5178,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),Z5765,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3182 u54 54),(R (R Z6764 u68 68) u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z927,Z4827,Z7521,Z927⟩,⟨(R u99 (R u67 Z1809 67) 99),Z5293,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨Z2645,(R Z6026 u68 68),Z2645,Z2645⟩,⟨Z3395,(R Z6886 u71 71),Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1215 32),Z4952,Z7714,(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z5413,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2821,(R Z6282 u75 75),Z2821,Z2821⟩,⟨Z3616,Z7036,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z320,Z3856,(R (R Z7297 u75 75) u98 98),Z320⟩,⟨(R u96 Z1450 96),Z5069,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,Z5624,Z2313,Z2313⟩,⟨Z3046,Z6608,Z3046,Z3046⟩⟩,⟨⟨(R Z692 u10 10),Z4575,(R Z7416 u83 83),(R Z692 u10 10)⟩,⟨(R u96 Z1602 96),Z5201,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),Z5813,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3252,(R Z6785 u68 68),Z3252,Z3252⟩⟩,⟨⟨Z1005,Z4875,Z7554,Z1005⟩,⟨(R Z1896 u53 53),Z5334,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2673,Z6080,Z2673,Z2673⟩,⟨Z3447,(R Z6931 u75 75),Z3447,Z3447⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z4979,(R Z7747 u98 98),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5487,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2866 u54 54),Z6324,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3666,(R (R Z7072 u71 71) u98 98),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3713,(R (R Z7099 u71 71) u83 83),(R u1 Z45 1)⟩,⟨(R u74 Z1336 74),Z5007,Z7806,(R u74 Z1336 74)⟩,⟨Z2205,Z5539,Z2205,Z2205⟩,⟨Z2959,Z6397,Z2959,Z2959⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3879,(R (R Z7328 u75 75) u83 83),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1499,Z5106,Z1499,Z1499⟩,⟨Z2341,Z5700,Z2341,Z2341⟩,⟨Z3104,Z6710,Z3104,Z3104⟩⟩,⟨⟨Z742,Z4754,Z7461,Z742⟩,⟨(R u96 Z1647 96),Z5249,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2480 112),Z5862,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3321,(R (R Z6815 u68 68) u83 83),Z3321,Z3321⟩⟩,⟨⟨(R u21 Z1096 21),Z4922,(R Z7605 u83 83),(R u21 Z1096 21)⟩,⟨(R u118 Z1966 118),Z5365,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2771 118),(R Z6127 u71 71),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3503,(R Z6963 u83 83),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3771,(R (R Z7130 u71 71) u98 98),(R u1 Z207 1)⟩,⟨Z1374,Z5031,Z1374,Z1374⟩,⟨(R u48 Z2248 48),Z5563,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2995,(R Z6444 u83 83),Z2995,Z2995⟩⟩,⟨⟨Z590,Z4147,(R (R Z7361 u75 75) u98 98),Z590⟩,⟨(R u32 Z1530 32),Z5149,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),Z5733,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3151,(R (R Z6733 u68 68) u71 71),Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4799,(R (R Z7491 u83 83) u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1725,Z5269,Z1725,Z1725⟩,⟨(R u113 Z2550 113),(R (R Z5958 u68 68) u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,(R (R Z6846 u68 68) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u21 Z1164 21),Z4939,(R Z7690 u98 98),(R u21 Z1164 21)⟩,⟨(R u48 Z2038 48),Z5394,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2787,(R Z6238 u75 75),Z2787,Z2787⟩,⟨Z3557,(R Z7000 u98 98),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z287,Z3829,(R Z7159 u71 71),Z287⟩,⟨(R u32 Z1418 32),Z5056,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2286 112),Z5581,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3030,(R Z6542 u98 98),Z3030,Z3030⟩⟩,⟨⟨(R Z644 u9 9),Z4383,Z7400,(R Z644 u9 9)⟩,⟨(R u32 Z1573 32),Z5184,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),Z5771,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3207,(R (R (R Z6769 u68 68) u75 75) u98 98),Z3207,Z3207⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4850,(R Z7527 u98 98),(R (R Z933 u66 66) u81 81)⟩,⟨Z1818,Z5304,Z1818,Z1818⟩,⟨(R (R Z2649 u50 50) u51 51),Z6044,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3427,(R (R Z6891 u71 71) u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u32 Z1221 32),Z4960,Z7719,(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z5422,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2830,(R Z6290 u75 75),Z2830,Z2830⟩,⟨Z3620,(R (R Z7057 u71 71) u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3860,(R Z7305 u75 75),(R Z326 u3 3)⟩,⟨(R u96 Z1457 96),Z5074,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2318,Z5662,Z2318,Z2318⟩,⟨Z3050,Z6628,Z3050,Z3050⟩⟩,⟨⟨(R Z697 u10 10),Z4627,(R Z7421 u83 83),(R Z697 u10 10)⟩,⟨(R u96 Z1606 96),Z5208,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),Z5825,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3260,(R Z6790 u68 68),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z4896,Z7565,(R (R Z1036 u68 68) u83 83)⟩,⟨Z1911,Z5338,Z1911,Z1911⟩,⟨Z2677,Z6090,Z2677,Z2677⟩,⟨Z3454,(R Z6936 u98 98),Z3454,Z3454⟩⟩,⟨⟨Z1281,Z4991,(R Z7752 u98 98),Z1281⟩,⟨Z2136,Z5511,Z2136,Z2136⟩,⟨(R u118 Z2878 118),Z6338,(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z3672,(R Z7078 u71 71),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3733,(R (R Z7104 u71 71) u83 83),Z158⟩,⟨Z1342,Z5013,Z7816,Z1342⟩,⟨(R Z2215 u35 35),Z5543,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6408 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3885,(R (R Z7343 u75 75) u98 98),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1511,Z5122,Z1511,Z1511⟩,⟨Z2345,Z5705,Z2345,Z2345⟩,⟨Z3115,(R Z6716 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z766,Z4763,Z7466,Z766⟩,⟨(R u96 Z1651 96),Z5254,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2484 112),Z5867,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3325,(R Z6831 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z1133,Z4926,(R Z7610 u83 83),Z1133⟩,⟨Z1993,Z5373,Z1993,Z1993⟩,⟨(R u118 Z2775 118),(R Z6138 u71 71),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3517,(R Z6982 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z247,Z3794,(R (R Z7135 u71 71) u98 98),Z247⟩,⟨Z1379,Z5035,Z1379,Z1379⟩,⟨(R u48 Z2255 48),Z5567,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z2999,Z6504,Z2999,Z2999⟩⟩,⟨⟨Z620,Z4211,(R Z7374 u75 75),Z620⟩,⟨(R u32 Z1534 32),Z5153,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),Z5746,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3155,(R (R (R Z6738 u68 68) u71 71) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z895,Z4812,(R Z7500 u83 83),Z895⟩,⟨(R Z1737 u50 50),Z5273,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u113 Z2557 113),(R Z5974 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3378,(R Z6861 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z4944,(R Z7696 u98 98),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u48 Z2045 48),Z5399,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2807,(R Z6252 u75 75),Z2807,Z2807⟩,⟨Z3564,Z7014,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3842,(R Z7167 u71 71),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),Z5060,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2302,Z5585,Z2302,Z2302⟩,⟨Z3034,(R Z6554 u98 98),Z3034,Z3034⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4407,Z7405,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z5189,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),Z5777,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3228,(R (R Z6775 u68 68) u75 75),Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4857,Z7539,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1844,Z5312,Z1844,Z1844⟩,⟨Z2659,Z6058,Z2659,Z2659⟩,⟨Z3433,(R Z6898 u71 71),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1238 96),Z4969,Z7729,(R u96 Z1238 96)⟩,⟨(R Z2105 u9 9),Z5453,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2836,(R Z6298 u83 83),Z2836,Z2836⟩,⟨Z3637,(R (R Z7062 u71 71) u75 75),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z360,Z3866,(R (R Z7310 u75 75) u98 98),Z360⟩,⟨(R u21 Z1475 21),Z5081,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2329,Z5669,Z2329,Z2329⟩,⟨Z3055,Z6648,Z3055,Z3055⟩⟩,⟨⟨Z706,Z4699,Z7437,Z706⟩,⟨(R u32 Z1628 32),Z5217,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),Z5834,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6796 u68 68) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4903,(R Z7581 u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5344,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6096,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3460,(R Z6946 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R Z1302 u81 81),Z4995,(R Z7757 u98 98),(R Z1302 u81 81)⟩,⟨(R Z2158 u10 10),Z5524,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2924 113),Z6346,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3679,(R (R Z7082 u71 71) u83 83),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3701,(R Z7089 u71 71),(R u1 Z14 1)⟩,⟨Z1316,Z5000,(R Z7768 u98 98),Z1316⟩,⟨(R u74 Z2169 74),Z5529,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2934 113),Z6370,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z403 u71 71),Z3872,(R Z7318 u75 75),(R Z403 u71 71)⟩,⟨Z1482,Z5092,Z1482,Z1482⟩,⟨Z2334,Z5684,Z2334,Z2334⟩,⟨Z3080,Z6672,Z3080,Z3080⟩⟩,⟨⟨Z735,Z4741,(R Z7445 u98 98),Z735⟩,⟨(R u32 Z1638 32),Z5230,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2473 112),Z5842,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6804 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u21 Z1056 21),Z4910,(R (R Z7589 u83 83) u98 98),(R u21 Z1056 21)⟩,⟨(R Z1948 u54 54),Z5355,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2724 113),(R Z6110 u71 71),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3491,Z6953,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3761,(R Z7121 u71 71),(R Z165 u3 3)⟩,⟨(R u74 Z1353 74),Z5018,Z7838,(R u74 Z1353 74)⟩,⟨Z2227,Z5548,Z2227,Z2227⟩,⟨Z2984,(R Z6421 u83 83),Z2984,Z2984⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4003,(R Z7352 u75 75),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1517 u85 85),Z5139,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2352 48),Z5712,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3132,(R Z6723 u68 68),Z3132,Z3132⟩⟩,⟨⟨Z777,Z4774,Z7476,Z777⟩,⟨(R u96 Z1656 96),Z5262,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2507 113),Z5879,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,(R Z6837 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R Z1142 u85 85),Z4931,(R Z7616 u83 83),(R Z1142 u85 85)⟩,⟨(R u99 Z2009 99),Z5378,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u118 Z2780 118),(R Z6154 u71 71),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3525,Z6990,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z264,Z3821,(R Z7149 u71 71),Z264⟩,⟨(R Z1408 u83 83),Z5043,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u112 Z2273 112),Z5573,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6524,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z632,Z4251,(R Z7382 u75 75),Z632⟩,⟨(R u96 Z1549 96),Z5168,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),Z5752,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3179 u54 54),(R (R Z6745 u68 68) u71 71),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4822,Z7518,(R (R Z907 u17 17) u50 50)⟩,⟨(R u99 (R u67 Z1800 67) 99),Z5287,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6018 u68 68),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3392,(R Z6871 u68 68),Z3392,Z3392⟩⟩,⟨⟨(R u32 Z1209 32),Z4949,Z7710,(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),Z5405,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2818,(R Z6272 u75 75),Z2818,Z2818⟩,⟨Z3613,Z7020,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z308,Z3853,(R Z7293 u75 75),Z308⟩,⟨(R u96 Z1444 96),Z5065,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2310,Z5610,Z2310,Z2310⟩,⟨Z3042,(R Z6566 u98 98),Z3042,Z3042⟩⟩,⟨⟨Z671,Z4519,(R Z7412 u83 83),Z671⟩,⟨(R u96 Z1599 96),Z5197,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),Z5795,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3249,(R (R Z6780 u68 68) u83 83),Z3249,Z3249⟩⟩,⟨⟨Z992,Z4863,Z7548,Z992⟩,⟨Z1873,Z5328,Z1873,Z1873⟩,⟨Z2670,Z6074,Z2670,Z2670⟩,⟨Z3443,(R (R Z6922 u75 75) u98 98),Z3443,Z3443⟩⟩,⟨⟨(R u96 Z1247 96),Z4976,(R Z7744 u98 98),(R u96 Z1247 96)⟩,⟨Z2112,Z5467,Z2112,Z2112⟩,⟨(R Z2862 u54 54),Z6318,(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3658,(R Z7068 u71 71),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R Z7094 u71 71),(R u1 Z39 1)⟩,⟨(R Z1330 u10 10),Z5004,Z7802,(R Z1330 u10 10)⟩,⟨Z2189,Z5536,Z2189,Z2189⟩,⟨Z2942,Z6390,Z2942,Z2942⟩⟩,⟨⟨(R u74 Z498 74),Z3876,(R (R Z7324 u75 75) u83 83),(R u74 Z498 74)⟩,⟨(R u21 Z1486 21),Z5101,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2338,Z5692,Z2338,Z2338⟩,⟨Z3099,Z6700,Z3099,Z3099⟩⟩,⟨⟨Z739,Z4749,(R Z7450 u98 98),Z739⟩,⟨(R u96 Z1644 96),Z5242,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),Z5855,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3318,(R (R Z6810 u68 68) u83 83),Z3318,Z3318⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4914,(R (R Z7594 u83 83) u98 98),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u118 Z1958 118),Z5360,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2768 118),(R (R Z6120 u71 71) u83 83),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3498,Z6958,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3765,(R Z7126 u71 71),(R u1 Z201 1)⟩,⟨Z1363,Z5028,Z1363,Z1363⟩,⟨Z2242,Z5559,Z2242,Z2242⟩,⟨Z2991,(R Z6434 u83 83),Z2991,Z2991⟩⟩,⟨⟨Z565,Z4067,(R (R Z7358 u75 75) u98 98),Z565⟩,⟨(R u32 Z1521 32),Z5145,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),Z5727,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3143,(R Z6729 u68 68),Z3143,Z3143⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4791,Z7486,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5266,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z5943,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3341,(R (R Z6842 u68 68) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1160 21),Z4935,(R Z7628 u83 83),(R u21 Z1160 21)⟩,⟨(R Z2027 u71 71),Z5389,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u118 Z2784 118),(R Z6164 u71 71),(R u118 Z2784 118),(R u118 Z2784 118)⟩,⟨Z3533,(R Z6995 u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z269,Z3826,(R Z7154 u71 71),Z269⟩,⟨(R (R Z1412 u75 75) u83 83),Z5052,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R u112 Z2280 112),Z5578,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3026,(R Z6538 u98 98),Z3026,Z3026⟩⟩,⟨⟨(R Z639 u9 9),Z4327,(R Z7396 u75 75),(R Z639 u9 9)⟩,⟨(R u96 Z1559 96),Z5179,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),Z5767,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3184 u54 54),(R (R Z6765 u68 68) u75 75),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4841,(R Z7523 u98 98),(R (R Z930 u66 66) u81 81)⟩,⟨(R u99 (R u67 Z1810 67) 99),Z5298,(R u99 (R u67 Z1810 67) 99),(R u99 (R u67 Z1810 67) 99)⟩,⟨Z2646,(R Z6030 u71 71),Z2646,Z2646⟩,⟨Z3397,(R Z6887 u71 71),Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1216 32),Z4956,Z7715,(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),Z5414,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2822,(R Z6284 u75 75),Z2822,Z2822⟩,⟨Z3617,(R (R Z7053 u71 71) u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3857,(R Z7299 u75 75),(R Z321 u3 3)⟩,⟨(R u96 Z1451 96),Z5070,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,Z5649,Z2314,Z2314⟩,⟨Z3047,Z6616,Z3047,Z3047⟩⟩,⟨⟨(R Z693 u10 10),Z4579,(R Z7417 u83 83),(R Z693 u10 10)⟩,⟨(R u96 Z1603 96),Z5202,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),Z5815,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3253,(R Z6786 u68 68),Z3253,Z3253⟩⟩,⟨⟨Z1014,Z4882,Z7561,Z1014⟩,⟨(R Z1897 u53 53),Z5335,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2674,Z6086,Z2674,Z2674⟩,⟨Z3449,Z6932,Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4981,(R Z7748 u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5488,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u118 Z2867 118),Z6326,(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3668,(R Z7074 u71 71),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3719,(R (R Z7100 u71 71) u83 83),Z152⟩,⟨Z1338,Z5010,Z7813,Z1338⟩,⟨Z2208,Z5540,Z2208,Z2208⟩,⟨Z2962,Z6398,Z2962,Z2962⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3880,(R (R Z7329 u75 75) u83 83),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1502,Z5107,Z1502,Z1502⟩,⟨Z2342,Z5701,Z2342,Z2342⟩,⟨Z3105,Z6712,Z3105,Z3105⟩⟩,⟨⟨Z747,Z4757,Z7462,Z747⟩,⟨(R u96 Z1648 96),Z5250,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),Z5863,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3322,(R (R Z6816 u68 68) u83 83),Z3322,Z3322⟩⟩,⟨⟨(R u21 Z1100 21),Z4923,(R Z7606 u83 83),(R u21 Z1100 21)⟩,⟨(R u118 Z1970 118),Z5366,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2772 118),(R Z6128 u71 71),(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3505,(R Z6964 u83 83),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3773,(R (R Z7131 u71 71) u98 98),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1375,Z5032,Z1375,Z1375⟩,⟨(R u48 Z2249 48),Z5564,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z2996,(R Z6448 u83 83),Z2996,Z2996⟩⟩,⟨⟨(R Z591 u10 10),Z4171,(R Z7370 u75 75),(R Z591 u10 10)⟩,⟨(R u32 Z1531 32),Z5150,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),Z5743,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3152,(R (R Z6734 u68 68) u71 71),Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4802,(R Z7493 u83 83),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1730,Z5270,Z1730,Z1730⟩,⟨(R u113 Z2552 113),(R (R Z5960 u68 68) u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,(R (R Z6847 u68 68) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z1167,Z4940,(R Z7691 u98 98),Z1167⟩,⟨(R u48 Z2039 48),Z5395,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2795,(R (R Z6242 u75 75) u83 83),Z2795,Z2795⟩,⟨Z3559,Z7009,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z288,Z3830,(R Z7160 u71 71),Z288⟩,⟨(R u32 Z1419 32),Z5057,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),Z5582,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3031,(R Z6543 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z647,Z4387,(R Z7401 u98 98),Z647⟩,⟨(R u32 Z1575 32),Z5185,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),Z5772,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3211,(R (R Z6771 u68 68) u75 75),Z3211,Z3211⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4852,(R Z7528 u98 98),(R (R Z934 u66 66) u81 81)⟩,⟨Z1834,Z5305,Z1834,Z1834⟩,⟨(R (R Z2650 u50 50) u51 51),Z6046,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3428,(R Z6893 u71 71),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z1229 96),Z4966,Z7720,(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),Z5423,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2833,(R Z6292 u75 75),Z2833,Z2833⟩,⟨Z3632,(R (R (R Z7058 u71 71) u75 75) u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z353,Z3861,(R Z7306 u75 75),Z353⟩,⟨(R u96 Z1458 96),Z5077,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2326,Z5665,Z2326,Z2326⟩,⟨Z3051,Z6632,Z3051,Z3051⟩⟩,⟨⟨(R u74 Z702 74),Z4647,(R Z7422 u83 83),(R u74 Z702 74)⟩,⟨(R u96 Z1607 96),Z5211,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),Z5827,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3261,(R Z6792 u68 68),Z3261,Z3261⟩⟩,⟨⟨(R Z1037 u83 83),Z4897,Z7566,(R Z1037 u83 83)⟩,⟨(R Z1918 u97 97),Z5339,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2678,Z6091,Z2678,Z2678⟩,⟨Z3455,Z6939,Z3455,Z3455⟩⟩,⟨⟨Z1284,Z4992,(R Z7753 u98 98),Z1284⟩,⟨Z2144,Z5514,Z2144,Z2144⟩,⟨(R u118 Z2879 118),Z6340,(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3674,(R Z7079 u71 71),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3756,(R (R Z7105 u71 71) u83 83),Z159⟩,⟨(R u74 Z1343 74),Z5014,Z7817,(R u74 Z1343 74)⟩,⟨(R u99 Z2217 99),Z5544,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6410 u83 83) u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z3886,(R Z7345 u75 75),Z518⟩,⟨(R Z1513 u85 85),Z5127,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2348,Z5706,Z2348,Z2348⟩,⟨Z3121,(R Z6717 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z4767,Z7468,(R (R Z771 u71 71) u75 75)⟩,⟨(R u96 Z1652 96),Z5256,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),Z5868,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3326,(R Z6832 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u118 Z1137 118),Z4927,(R Z7611 u83 83),(R u118 Z1137 118)⟩,⟨Z1997,Z5374,Z1997,Z1997⟩,⟨(R u118 Z2776 118),(R Z6142 u71 71),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3519,Z6984,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z259,Z3797,(R (R Z7136 u71 71) u98 98),Z259⟩,⟨Z1380,Z5036,Z1380,Z1380⟩,⟨(R u48 Z2259 48),Z5568,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3005,Z6508,Z3005,Z3005⟩⟩,⟨⟨Z621,Z4219,(R Z7375 u75 75),Z621⟩,⟨(R u32 Z1535 32),Z5155,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),Z5748,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3156,(R (R Z6740 u68 68) u71 71),Z3156,Z3156⟩⟩,⟨⟨Z897,Z4814,(R Z7512 u98 98),Z897⟩,⟨(R u99 Z1796 99),Z5274,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2602 113),(R (R Z5990 u68 68) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3384,(R Z6862 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4945,Z7705,(R (R Z1198 u71 71) u85 85)⟩,⟨(R u48 Z2047 48),Z5400,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6254 u75 75) u98 98),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3566,Z7015,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3847,(R Z7168 u71 71),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1430 32),Z5061,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2303,Z5586,Z2303,Z2303⟩,⟨Z3035,(R Z6556 u98 98),Z3035,Z3035⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4411,Z7407,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z5193,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),Z5784,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3234,(R (R Z6776 u68 68) u75 75),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4858,Z7542,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z1850 99),Z5317,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2661,Z6059,Z2661,Z2661⟩,⟨Z3434,(R Z6899 u71 71),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1241 96),Z4971,Z7731,(R u96 Z1241 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5454,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2837,Z6306,Z2837,Z2837⟩,⟨Z3639,(R (R Z7064 u71 71) u75 75),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z377,Z3868,(R Z7312 u75 75),Z377⟩,⟨Z1476,Z5082,Z1476,Z1476⟩,⟨Z2330,Z5671,Z2330,Z2330⟩,⟨Z3056,Z6650,Z3056,Z3056⟩⟩,⟨⟨(R u74 Z714 74),Z4711,Z7438,(R u74 Z714 74)⟩,⟨(R u32 Z1629 32),Z5223,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),Z5836,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6798 u68 68),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1041 u68 68),Z4904,(R Z7582 u83 83),(R Z1041 u68 68)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5345,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6098,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3465,Z6948,Z3465,Z3465⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z4996,(R Z7758 u98 98),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2159 u10 10),Z5525,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2927 113),Z6348,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3680,(R Z7084 u71 71),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3703,(R Z7091 u71 71),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1322,Z5001,Z7797,Z1322⟩,⟨(R u74 Z2172 74),Z5530,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2936 113),Z6376,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z3873,(R Z7319 u75 75),(R (R Z404 u68 68) u71 71)⟩,⟨(R u21 Z1483 21),Z5093,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2335,Z5686,Z2335,Z2335⟩,⟨Z3081,Z6692,Z3081,Z3081⟩⟩,⟨⟨Z736,Z4742,(R Z7446 u98 98),Z736⟩,⟨(R u32 Z1640 32),Z5231,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2474 112),Z5847,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6805 u68 68),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4911,(R (R Z7590 u83 83) u98 98),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1950 u54 54),Z5356,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2762 118),(R Z6114 u71 71),(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3493,Z6955,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3762,(R Z7122 u71 71),(R u1 Z195 1)⟩,⟨Z1355,Z5019,Z1355,Z1355⟩,⟨(R u99 Z2229 99),Z5549,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2985,(R Z6423 u83 83),Z2985,Z2985⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4007,(R (R Z7354 u75 75) u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1518 u85 85),Z5140,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2359 48),Z5714,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3134,(R Z6724 u68 68),Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4775,Z7477,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z5263,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2508 113),Z5895,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,(R Z6838 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z1148,Z4932,(R Z7617 u83 83),Z1148⟩,⟨(R u99 Z2014 99),Z5379,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u118 Z2781 118),(R Z6156 u71 71),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3528,Z6991,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z266,Z3823,(R Z7150 u71 71),Z266⟩,⟨(R Z1409 u75 75),Z5044,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2274 112),Z5574,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6528,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z633,Z4275,(R Z7384 u75 75),Z633⟩,⟨(R u96 Z1556 96),Z5173,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,Z5761,Z2401,Z2401⟩,⟨(R Z3180 u54 54),(R (R Z6746 u68 68) u71 71),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4824,Z7519,(R (R Z908 u17 17) u50 50)⟩,⟨(R u99 (R u67 Z1801 67) 99),Z5291,(R u99 (R u67 Z1801 67) 99),(R u99 (R u67 Z1801 67) 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6022 u68 68),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3393,(R Z6872 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R u32 Z1210 32),Z4950,Z7711,(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),Z5406,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2819,(R Z6278 u75 75),Z2819,Z2819⟩,⟨Z3614,Z7034,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z309,Z3854,(R (R Z7294 u75 75) u83 83),Z309⟩,⟨(R u96 Z1445 96),Z5067,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2311,Z5611,Z2311,Z2311⟩,⟨Z3044,(R Z6568 u98 98),Z3044,Z3044⟩⟩,⟨⟨Z679,Z4535,(R (R Z7413 u83 83) u98 98),Z679⟩,⟨(R u96 Z1600 96),Z5198,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),Z5801,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3250,(R Z6782 u68 68),Z3250,Z3250⟩⟩,⟨⟨Z993,Z4864,Z7550,Z993⟩,⟨Z1880,Z5330,Z1880,Z1880⟩,⟨Z2671,Z6076,Z2671,Z2671⟩,⟨Z3445,(R Z6925 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z1254,Z4977,(R Z7745 u98 98),Z1254⟩,⟨Z2115,Z5470,Z2115,Z2115⟩,⟨(R Z2864 u54 54),Z6320,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3663,(R (R Z7069 u71 71) u83 83),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3708,(R (R Z7096 u71 71) u83 83),(R u1 Z41 1)⟩,⟨(R Z1333 u10 10),Z5005,Z7804,(R Z1333 u10 10)⟩,⟨Z2193,Z5537,Z2193,Z2193⟩,⟨Z2946,Z6392,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z501 74),Z3877,(R (R Z7325 u75 75) u83 83),(R u74 Z501 74)⟩,⟨Z1489,Z5104,Z1489,Z1489⟩,⟨Z2339,Z5694,Z2339,Z2339⟩,⟨Z3101,Z6704,Z3101,Z3101⟩⟩,⟨⟨Z740,Z4751,(R Z7451 u98 98),Z740⟩,⟨(R u96 Z1645 96),Z5247,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),Z5858,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3319,(R (R Z6811 u68 68) u83 83),Z3319,Z3319⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4916,(R (R Z7595 u83 83) u98 98),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1959,Z5362,Z1959,Z1959⟩,⟨(R u118 Z2769 118),(R Z6125 u71 71),(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3500,(R Z6960 u83 83),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3767,(R Z7127 u71 71),(R u1 Z205 1)⟩,⟨Z1369,Z5029,Z1369,Z1369⟩,⟨(R u48 Z2243 48),Z5561,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2993,(R Z6436 u83 83),Z2993,Z2993⟩⟩,⟨⟨(R Z586 u10 10),Z4119,(R (R Z7359 u75 75) u98 98),(R Z586 u10 10)⟩,⟨(R u32 Z1522 32),Z5146,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),Z5728,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3147,(R Z6730 u68 68),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4793,Z7488,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5267,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5951,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3351,(R (R Z6844 u68 68) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u21 Z1161 21),Z4936,(R Z7629 u83 83),(R u21 Z1161 21)⟩,⟨(R u48 Z2032 48),Z5390,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2785 118),(R Z6168 u71 71),(R u118 Z2785 118),(R u118 Z2785 118)⟩,⟨Z3553,(R Z6998 u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z270,Z3827,(R Z7155 u71 71),Z270⟩,⟨Z1413,Z5053,Z1413,Z1413⟩,⟨(R u112 Z2281 112),Z5579,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3028,(R Z6540 u98 98),Z3028,Z3028⟩⟩,⟨⟨(R Z640 u9 9),Z4375,(R Z7397 u75 75),(R Z640 u9 9)⟩,⟨(R u96 Z1561 96),Z5181,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),Z5768,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u118 Z3189 118),(R (R (R Z6766 u68 68) u75 75) u83 83),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z931 u81 81),Z4843,(R Z7524 u98 98),(R Z931 u81 81)⟩,⟨(R u99 (R u67 Z1811 67) 99),Z5301,(R u99 (R u67 Z1811 67) 99),(R u99 (R u67 Z1811 67) 99)⟩,⟨Z2647,(R Z6038 u75 75),Z2647,Z2647⟩,⟨Z3399,(R (R Z6888 u71 71) u83 83),Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1218 32),Z4957,Z7716,(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z5416,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2823,(R Z6286 u75 75),Z2823,Z2823⟩,⟨Z3618,(R (R Z7054 u71 71) u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3858,(R Z7303 u75 75),(R Z322 u3 3)⟩,⟨(R u96 Z1452 96),Z5071,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,Z5653,Z2315,Z2315⟩,⟨Z3048,Z6622,Z3048,Z3048⟩⟩,⟨⟨(R Z694 u10 10),Z4587,(R Z7419 u83 83),(R Z694 u10 10)⟩,⟨(R u96 Z1604 96),Z5203,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),Z5816,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3254,(R Z6787 u68 68),Z3254,Z3254⟩⟩,⟨⟨Z1028,Z4885,Z7563,Z1028⟩,⟨Z1899,Z5336,Z1899,Z1899⟩,⟨Z2675,Z6088,Z2675,Z2675⟩,⟨Z3451,(R Z6933 u83 83),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4983,(R Z7750 u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5499,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u118 Z2869 118),Z6328,(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3670,(R Z7075 u71 71),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3721,(R (R Z7101 u71 71) u83 83),Z153⟩,⟨(R u74 Z1339 74),Z5011,Z7814,(R u74 Z1339 74)⟩,⟨(R Z2211 u35 35),Z5541,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2965,Z6399,Z2965,Z2965⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3881,(R (R Z7330 u75 75) u83 83),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1504,Z5110,Z1504,Z1504⟩,⟨Z2343,Z5702,Z2343,Z2343⟩,⟨Z3108,(R (R Z6713 u68 68) u71 71),Z3108,Z3108⟩⟩,⟨⟨Z748,Z4758,Z7464,Z748⟩,⟨(R u96 Z1649 96),Z5252,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2482 112),Z5864,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3323,(R (R Z6817 u68 68) u83 83),Z3323,Z3323⟩⟩,⟨⟨(R u21 Z1101 21),Z4924,(R Z7608 u83 83),(R u21 Z1101 21)⟩,⟨(R Z1972 u98 98),Z5367,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 Z2773 118),(R (R Z6130 u71 71) u98 98),(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3506,(R Z6968 u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3774,(R (R Z7133 u71 71) u98 98),(R u1 Z212 1)⟩,⟨Z1376,Z5033,Z1376,Z1376⟩,⟨(R u48 Z2253 48),Z5565,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z2997,(R Z6494 u98 98),Z2997,Z2997⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4191,(R Z7371 u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1532 32),Z5151,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),Z5744,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3153,(R (R (R Z6735 u68 68) u71 71) u83 83),Z3153,Z3153⟩⟩,⟨⟨Z883,Z4805,(R Z7494 u83 83),Z883⟩,⟨(R Z1735 u50 50),Z5271,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z5966 u68 68) u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3372,(R Z6856 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z4941,(R Z7693 u98 98),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u48 Z2041 48),Z5397,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2796,(R (R Z6244 u75 75) u83 83),Z2796,Z2796⟩,⟨Z3560,Z7010,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z289,Z3831,(R Z7161 u71 71),Z289⟩,⟨(R u32 Z1420 32),Z5058,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,Z5583,Z2295,Z2295⟩,⟨Z3032,(R Z6544 u98 98),Z3032,Z3032⟩⟩,⟨⟨Z648,Z4391,Z7403,Z648⟩,⟨(R u32 Z1576 32),Z5186,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),Z5775,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3222,(R (R Z6772 u68 68) u75 75),Z3222,Z3222⟩⟩,⟨⟨Z941,Z4854,(R Z7529 u98 98),Z941⟩,⟨(R Z1839 u35 35),Z5306,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6050 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3430,(R Z6894 u71 71),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z1232 96),Z4967,Z7721,(R u96 Z1232 96)⟩,⟨Z2083,Z5427,Z2083,Z2083⟩,⟨Z2834,Z6294,Z2834,Z2834⟩,⟨Z3633,(R (R Z7060 u71 71) u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z354,Z3863,(R (R Z7307 u75 75) u83 83),Z354⟩,⟨Z1466,Z5078,Z1466,Z1466⟩,⟨Z2327,Z5666,Z2327,Z2327⟩,⟨Z3052,Z6640,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z703 74),Z4663,(R Z7434 u98 98),(R u74 Z703 74)⟩,⟨(R u96 Z1608 96),Z5212,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),Z5832,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3262,(R (R Z6793 u68 68) u83 83),Z3262,Z3262⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z4899,(R (R Z7578 u83 83) u98 98),(R (R Z1038 u68 68) u83 83)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5340,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2679,Z6092,Z2679,Z2679⟩,⟨Z3456,Z6940,Z3456,Z3456⟩⟩,⟨⟨Z1287,Z4993,(R Z7755 u98 98),Z1287⟩,⟨Z2150,Z5521,Z2150,Z2150⟩,⟨Z2891,Z6342,Z2891,Z2891⟩,⟨Z3675,(R Z7080 u71 71),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3758,(R (R Z7106 u71 71) u83 83),Z160⟩,⟨(R u74 Z1347 74),Z5015,Z7819,(R u74 Z1347 74)⟩,⟨Z2218,Z5545,Z2218,Z2218⟩,⟨Z2976,(R (R Z6412 u83 83) u98 98),Z2976,Z2976⟩⟩,⟨⟨Z519,Z3975,(R Z7346 u75 75),Z519⟩,⟨(R Z1514 u85 85),Z5133,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2349 48),Z5707,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6718 u68 68) u83 83),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4769,Z7470,(R (R Z772 u71 71) u75 75)⟩,⟨(R u96 Z1653 96),Z5258,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),Z5870,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3327,(R Z6833 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z1138,Z4928,(R Z7612 u83 83),Z1138⟩,⟨(R Z1999 u35 35),Z5375,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u118 Z2777 118),(R Z6144 u71 71),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3521,Z6985,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z261,Z3799,(R Z7145 u71 71),Z261⟩,⟨Z1383,Z5038,Z1383,Z1383⟩,⟨(R u48 Z2260 48),Z5569,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3006,Z6512,Z3006,Z3006⟩⟩,⟨⟨Z622,Z4227,(R Z7376 u75 75),Z622⟩,⟨(R u96 Z1546 96),Z5160,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),Z5749,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3157,(R (R Z6741 u68 68) u71 71),Z3157,Z3157⟩⟩,⟨⟨Z900,Z4815,Z7514,Z900⟩,⟨(R u99 Z1797 99),Z5275,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u113 Z2603 113),(R Z5998 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3385,(R Z6863 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z4946,Z7706,(R (R Z1199 u71 71) u83 83)⟩,⟨(R u48 Z2048 48),Z5401,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6262 u75 75),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3579,Z7016,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3848,(R Z7169 u71 71),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z5062,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2305,Z5588,Z2305,Z2305⟩,⟨Z3037,(R Z6558 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R Z668 u69 69),Z4415,Z7408,(R Z668 u69 69)⟩,⟨(R u32 Z1580 32),Z5194,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),Z5785,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3235,(R (R Z6777 u68 68) u75 75),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4860,Z7544,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z1852 99),Z5319,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2664,(R Z6062 u98 98),Z2664,Z2664⟩,⟨Z3436,(R Z6900 u71 71),Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1242 96),Z4972,Z7732,(R u96 Z1242 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5455,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2838,Z6308,Z2838,Z2838⟩,⟨Z3641,(R (R Z7065 u71 71) u75 75),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z378,Z3869,(R Z7313 u75 75),Z378⟩,⟨(R u21 Z1477 21),Z5083,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2331,Z5679,Z2331,Z2331⟩,⟨Z3075,Z6660,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z715 74),Z4727,Z7440,(R u74 Z715 74)⟩,⟨(R u32 Z1632 32),Z5224,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2468 48),Z5837,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6799 u68 68),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1044 21),Z4905,(R Z7584 u83 83),(R u21 Z1044 21)⟩,⟨Z1924,Z5346,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6100,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3467,(R Z6949 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z4997,(R Z7764 u98 98),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z2162 u10 10),Z5526,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2928 113),Z6358,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3684,(R (R Z7085 u71 71) u98 98),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33618 ok33618)
