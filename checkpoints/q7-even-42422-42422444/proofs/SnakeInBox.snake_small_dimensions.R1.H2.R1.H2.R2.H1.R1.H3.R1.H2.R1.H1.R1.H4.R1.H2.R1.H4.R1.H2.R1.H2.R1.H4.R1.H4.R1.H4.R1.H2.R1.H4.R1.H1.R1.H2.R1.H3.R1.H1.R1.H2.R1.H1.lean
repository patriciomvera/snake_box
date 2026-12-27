import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s43018 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3506545) (lf 8781532975879558823974) (lf 1204357)) (node (lf 12684992653) (lf 8043618164838932889616) (lf 12684992653) (lf 12684992653)) (node (lf 14027432077) (lf 134151224066084) (lf 14027432077) (lf 14027432077)) (node (lf 16846332147) (lf 1107963581577904142) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154370575) (lf 954852741401444376) (lf 9076689904751377694788) (lf 3154370575)) (node (lf 16376070325) (lf 6862945485923151052828) (lf 16376070325) (lf 16376070325)) (node (lf 1089990970954113170) (lf 74770146295816) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1702429936701104186) (lf 115454224187412) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 963870386419851410) (lf 981879287706239020) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 137451705696443) (lf 9371783745845017919518) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 639588115316588556) (lf 14564368585) (lf 14564368585)) (node (lf 3244303) (lf 1098960780235522070) (lf 3244303) (lf 3244303))) (node (node (lf 87421577519247) (lf 954876381639639118) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515697) (lf 882782497342234636) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 7305793435686459179020) (lf 729121) (lf 729121)) (node (lf 3350935) (lf 9224317877447106904090) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083657228297) (lf 3244411) (lf 9224480013630762303526) (lf 9740205152083657228297)) (node (lf 131403384938639) (lf 7600761203478323494936) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 115459526115370) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 9076689875064563744782) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907356971112272592904) (lf 927831143905607708) (lf 9224480031222948347974) (lf 82209907356971112272592904)) (node (lf 135802102669463) (lf 9371783744745506291740) (lf 135802102669463) (lf 135802102669463)) (node (lf 134154714497220) (lf 693629112224530440) (lf 134154714497220) (lf 134154714497220)) (node (lf 14020102025499227422780) (lf 945864778902454292) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 2080612379) (lf 1135002774548742190) (lf 2080612379) (lf 2080612379)) (node (lf 12685107357) (lf 8043618180232095678508) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 945832893064839180) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326231) (lf 9003083047152732979222) (lf 3326231) (lf 3326231))) (node (node (lf 270365) (lf 1144031964036055126) (lf 270365) (lf 270365)) (node (lf 116561655931012) (lf 882794047180668942) (lf 116561655931012) (lf 116561655931012)) (node (lf 16712081577) (lf 78068681179150) (lf 16712081577) (lf 16712081577)) (node (lf 3375433) (lf 115454224187428) (lf 3375433) (lf 3375433)))) (node (node (node (lf 221197) (lf 3506559) (lf 1107994367903711274) (lf 221197)) (node (lf 3288670225) (lf 8043492068447412797464) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 1071965570347876385) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672243) (lf 1107967979624251412) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7674638256168252833928) (lf 927831144039825438) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 7822176178857304195102) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 7748380183268449107976) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578889951) (lf 9224065673668950442006) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 120409073901723) (lf 918834390481076278) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 9150566947541339553850) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 747674506507878412) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 747682203894595610) (lf 3490079) (lf 3490079))) (node (node (lf 161631833489447) (lf 6641512492847125954576) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135164195684672269221896) (lf 134151224066068) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1957999) (lf 693632410356760590) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 1107993268392067108) (lf 3277139) (lf 3277139)))) (node (node (node (lf 95118293082253) (lf 981874338628845584) (lf 945864778902454322) (lf 95118293082253)) (node (lf 168229171789875) (lf 9372062965723380514840) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027399313) (lf 9002641686692668473352) (lf 14027399313) (lf 14027399313)) (node (lf 13872528070710259286072) (lf 115454224138260) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 47832447049751) (lf 954855490918711336) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 7822203200455068467230) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 7305793433487435923464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056881) (lf 8781397859094644441110) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736230924) (lf 1116994973108994106) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516145) (lf 1107974028146950152) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 9076545758776975998988) (lf 14967070935) (lf 14967070935)) (node (lf 3326251) (lf 891797393312727066) (lf 3326251) (lf 3326251))) (node (node (lf 11342766217) (lf 6862900443329807499280) (lf 11342766217) (lf 11342766217)) (node (lf 13490495625) (lf 891797393312587802) (lf 13490495625) (lf 13490495625)) (node (lf 139654017433774) (lf 1098956382188896270) (lf 139654017433774) (lf 139654017433774)) (node (lf 3408225) (lf 1126035154961088548) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 9463472261) (lf 3277175) (lf 7748524314949199642662) (lf 9463472261)) (node (lf 26941189349391) (lf 8043681215233716191248) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432133) (lf 91270269976614) (lf 14027432133) (lf 14027432133)) (node (lf 16846315731) (lf 945833992576712718) (lf 16846315731) (lf 16846315731))) (node (node (lf 9961593105864873607183) (lf 1116982327987077144) (lf 9076743947946906239044) (lf 9961593105864873607183)) (node (lf 31339772698647) (lf 8043555121041219354652) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 1107960283042840584) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204713140411) (lf 107756703334420) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84628054144109948558278664) (lf 1144008874291871788) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4094124085) (lf 8855419026968287068190) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 7305550241306580729868) (lf 14564270233) (lf 14564270233)) (node (lf 3457297) (lf 8781532967083465801750) (lf 3457297) (lf 3457297))) (node (node (lf 122606218076303) (lf 1135020366734786638) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445588753034933305504) (lf 945844441829752844) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 9224254819355742208012) (lf 1827025) (lf 1827025)) (node (lf 3473729) (lf 91262283989028) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92919001325701) (lf 3375485) (lf 130849266090026) (lf 92919001325701)) (node (lf 1071953480082833550) (lf 9150287705672744402968) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13893165199) (lf 107762944606258) (lf 13893165199) (lf 13893165199)) (node (lf 1117027414004367540) (lf 9003083042754686468110) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 79724190736521) (lf 1080953531236483100) (lf 9224480056511715786868) (lf 79724190736521)) (node (lf 855785096552431766) (lf 9298077833243826683932) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 52232641470535) (lf 747672307484622856) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980598973) (lf 1098993765584617492) (lf 16980598973) (lf 16980598973))) (node (node (lf 3959676955) (lf 900818892459933748) (lf 3959676955) (lf 3959676955)) (node (lf 16980091061) (lf 7896026217641687826484) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356763) (lf 7231799293808627335180) (lf 138003676356763) (lf 138003676356763)) (node (lf 3473689) (lf 9224470997635414523926) (lf 3473689) (lf 3473689))) (node (node (lf 1319069) (lf 1144034163059310682) (lf 1319069) (lf 1319069)) (node (lf 179225630408775) (lf 1071934784021995534) (lf 179225630408775) (lf 179225630408775)) (node (lf 16644964520) (lf 1098956382188765198) (lf 16644964520) (lf 16644964520)) (node (lf 3539273) (lf 137447141097508) (lf 3539273) (lf 3539273)))) (node (node (node (lf 352283) (lf 734173610343907344) (lf 1108000964973576234) (lf 352283)) (node (lf 11879702697) (lf 7379454317788934766616) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 1126015363751493665) (lf 5436448785) (lf 5436448785)) (node (lf 140204310421719) (lf 84665750994964) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 115459056910483) (lf 1080953531370700830) (lf 115459056910483) (lf 115459056910483)) (node (lf 8120639513) (lf 6420241643651337650206) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 74770146476040) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578693311) (lf 882787994900398102) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 981886983818403986) (lf 981884785264377910) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325111) (lf 725156514947497992) (lf 12819325111) (lf 12819325111)) (node (lf 105181121517887267174711324) (lf 891789696731217932) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3162407) (lf 9002758790178584969242) (lf 3162407) (lf 3162407))) (node (node (lf 100066833784994) (lf 9297843639466133225488) (lf 100066833784994) (lf 100066833784994)) (node (lf 114912455614661) (lf 88520752709654) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438094895) (lf 7231817309306648477710) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424597) (lf 1098987168514752548) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112711552966797) (lf 1144003925214478352) (lf 1126008766681628722) (lf 112711552966797)) (node (lf 31339638579221) (lf 6641539521041959993372) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033618231379) (lf 639585916293333000) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130777) (lf 137447141048340) (lf 16712130777) (lf 16712130777))) (node (node (lf 1252047979033116695) (lf 1116985077504344104) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 34638576115755) (lf 7600869293167915466782) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901719) (lf 9076680864566774104072) (lf 8120901719) (lf 8120901719)) (node (lf 2105585) (lf 82466727870486) (lf 2105585) (lf 2105585))) (node (node (lf 846764701413228684) (lf 954873083104755784) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 466977) (lf 88520081440780) (lf 466977) (lf 466977)) (node (lf 14967038159) (lf 891789696731267084) (lf 14967038159) (lf 14967038159)) (node (lf 3195187) (lf 1107970178647736346) (lf 3195187) (lf 3195187))) (node (node (lf 32438747504683) (lf 7895918111459421437968) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698537165) (lf 8657387556) (lf 14698537165) (lf 14698537165)) (node (lf 13577380161132323012656) (lf 7231871352502177021966) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3514795) (lf 945847186716180518) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1122313) (lf 3424633) (lf 8781596026274342125606) (lf 1122313)) (node (lf 25841409253391) (lf 8043744265628499492880) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 1071947978161569825) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 7748515294555805351950) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198828687) (lf 756694358065217564) (lf 9076897070334237114436) (lf 113811198828687)) (node (lf 65424633258023) (lf 8043591149838238384156) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400518164) (lf 675614714251886600) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144052860663513306) (lf 134148203626516) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 119307280507017) (lf 900815593925050414) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 7822203205952626606120) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978131) (lf 9076437672385918910476) (lf 67626206978131) (lf 67626206978131)) (node (lf 3277077) (lf 7748524306153106620438) (lf 3277077) (lf 3277077))) (node (node (lf 122608365592719) (lf 1080980469741125716) (lf 122608365592719) (lf 122608365592719)) (node (lf 5704851525) (lf 725164211931660302) (lf 5704851525) (lf 5704851525)) (node (lf 1712289) (lf 9002956940865608237068) (lf 1712289) (lf 1712289)) (node (lf 3293509) (lf 945847186716147748) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261177481) (lf 3473789) (lf 891820483057057834) (lf 110512261177481)) (node (lf 1450033) (lf 6346391613663047041048) (lf 1450033) (lf 1450033)) (node (lf 131406606491847) (lf 891820489163980868) (lf 131406606491847) (lf 131406606491847)) (node (lf 69827109511255) (lf 747680004065902612) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697059465) (lf 756694358199435294) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 8855419025868775440412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907527) (lf 945830694041714696) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243729007) (lf 1126034055449444372) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 87421711769747) (lf 963869287243235380) (lf 87421711769747) (lf 87421711769747)) (node (lf 9298010295745849426076) (lf 8043618185729653817398) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16846119067) (lf 693631310845132812) (lf 16846119067) (lf 16846119067)) (node (lf 3391773) (lf 84665751076890) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 1135043456478969976) (lf 29140078370853) (lf 29140078370853)) (node (lf 13826064583) (lf 2818842644) (lf 13826064583) (lf 13826064583)) (node (lf 16980517037) (lf 6124994650483552600078) (lf 16980517037) (lf 16980517037)) (node (lf 3490125) (lf 130849266090020) (lf 3490125) (lf 3490125)))) (node (node (node (lf 5167620109) (lf 810737552788455440) (lf 1108019656671526954) (lf 5167620109)) (node (lf 11879686289) (lf 7379508360984463310872) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 5682227753418909384712) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371822262) (lf 1071941381091704852) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 46732801187861) (lf 774711505823563816) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 7822194193255813709854) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 1107960283043020808) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106334) (lf 1098960780235407382) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237069845) (lf 1144014371850010678) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292335) (lf 725164211529007112) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 1107962482066227212) (lf 8523604059) (lf 8523604059)) (node (lf 3326247) (lf 882790193923702810) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 6862891436130552741904) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 1107974029086474262) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735759) (lf 9224065669270903930894) (lf 140203907735759) (lf 140203907735759)) (node (lf 3473751) (lf 1098993765584617508) (lf 3473751) (lf 3473751)))) (node (node (node (lf 918828892453732493) (lf 774708756306296856) (lf 1099009158747635762) (lf 918828892453732493)) (node (lf 29140480991253) (lf 7600770212876601507868) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505596499) (lf 7231763262812585050120) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641107641) (lf 945847186716147732) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118209782161559) (lf 810742501865848876) (lf 118209782161559) (lf 118209782161559)) (node (lf 67623924949019) (lf 7379517371482252951582) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 9003083039456151584776) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 1071939182068580374) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915351) (lf 1135017068199903304) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564861) (lf 725164211797442572) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 1125976880844193804) (lf 14966972575) (lf 14966972575)) (node (lf 3326259) (lf 9002893898167406329882) (lf 3326259) (lf 3326259))) (node (node (lf 1342104577880981547) (lf 6420223621556246741008) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1786062) (lf 141300398063652) (lf 1786062) (lf 1786062)) (node (lf 16175194289) (lf 9002758783581515202574) (lf 16175194289) (lf 16175194289)) (node (lf 3260783) (lf 882796790993535014) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 40134926082057) (lf 3539321) (lf 9003083055948826001446) (lf 40134926082057)) (node (lf 97318524477583) (lf 6420169582758764707864) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448519) (lf 107762944606250) (lf 14027448519) (lf 14027448519)) (node (lf 7852433461) (lf 9224254820455253835790) (lf 7852433461) (lf 7852433461))) (node (node (lf 113261375897743) (lf 819744752848519196) (lf 9003083073541012045894) (lf 113261375897743)) (node (lf 65424633159703) (lf 8043618171436002656284) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 9002686722688942260232) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 1071964470836232212) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454294) (lf 963865988708352046) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107757) (lf 9372062974519473537064) (lf 8389107757) (lf 8389107757)) (node (lf 12765570287955625000986) (lf 747674506507747340) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211543) (lf 9224263832052555104278) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104910) (lf 981902377450422358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 747686058359308302) (lf 117111747289221) (lf 117111747289221)) (node (lf 958533) (lf 9224479999337111142412) (lf 958533) (lf 958533)) (node (lf 3227975) (lf 1125991174495322148) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900812294115631236) (lf 3383707) (lf 1107993268392067114) (lf 900812294115631236)) (node (lf 7583703087) (lf 7379409281792660979736) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 1098986069003108385) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1684415537923154006) (lf 891795194289242132) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 114910844559497) (lf 819744752982736926) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825655849) (lf 6420223629252828135454) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215052822) (lf 1125974681820889096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138711704186634616894) (lf 693636809342795798) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120407060603027) (lf 1135006073083625524) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341791) (lf 9371846811632964010042) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 7305604284502109274124) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 1071941381091786778) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 5829855753602429288464) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 108862456250388) (lf 48933166964805) (lf 48933166964805)) (node (lf 16913399980) (lf 7305586271203111387150) (lf 16913399980) (lf 16913399980)) (node (lf 3457359) (lf 891820483057057828) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42334217805837) (lf 918823943845543952) (lf 1071964470836232242) (lf 42334217805837)) (node (lf 16174686353) (lf 7822320290746845429784) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 7231754255613330292744) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 2818867220) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 837761900606865448) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 6641611579735509680158) (lf 12416524441) (lf 12416524441)) (node (lf 8191327264458147414166) (lf 1071931485487251464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881518900173848766) (lf 747680004871340054) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 85835946946058649289785356) (lf 954865386523361338) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325167) (lf 882794046778015752) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 7231871351402665394188) (lf 6376054815) (lf 6376054815)) (node (lf 3457321) (lf 1098962979258712090) (lf 3457321) (lf 3457321))) (node (node (lf 97318121824393) (lf 6198817656675055681552) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399365) (lf 84665214181402) (lf 14027399365) (lf 14027399365)) (node (lf 139654084813006) (lf 882783596853886990) (lf 139654084813006) (lf 139654084813006)) (node (lf 3490139) (lf 1108016358136594468) (lf 3490139) (lf 3490139)))) (node (node (node (lf 3154255887) (lf 837759151089598488) (lf 1126035154961088562) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 8855148809891132719132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089990970954121427) (lf 675614712372822024) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827377979483) (lf 1125991174495322132) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 819742003801809042) (lf 918828892922937388) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 94905178124558541550600218) (lf 8043618172535514284062) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384981) (lf 9224479997138087886856) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 882787994900512790) (lf 3211529) (lf 3211529))) (node (node (lf 86441664234464075638292494) (lf 981896879892283468) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548473) (lf 747686058225090572) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 1071933684510507020) (lf 778321) (lf 778321)) (node (lf 3359035) (lf 9076689881661633511450) (lf 3359035) (lf 3359035))) (node (node (lf 24741897609229) (lf 9150359758868735950864) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495245659191222284) (lf 115459526115364) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1974449) (lf 891790796242894862) (lf 1974449) (lf 1974449)) (node (lf 3408241) (lf 1098969576328544294) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 1335429) (lf 3539313) (lf 9002893904764476096550) (lf 1335429)) (node (lf 103365905588364) (lf 7527172381168909221904) (lf 103365905588364) (lf 103365905588364)) (node (lf 1679557) (lf 135247849357345) (lf 1679557) (lf 1679557)) (node (lf 16443662547) (lf 1125977980355821582) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301854223) (lf 963859940656201752) (lf 9224263857341322543172) (lf 5301854223)) (node (lf 16376103093) (lf 7379454319987958022172) (lf 16376103093) (lf 16376103093)) (node (lf 1744981) (lf 882780298318872584) (lf 1744981) (lf 1744981)) (node (lf 1702428837122097210) (lf 134148203560980) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1253401) (lf 1080958479508570156) (lf 1253401) (lf 1253401)) (node (lf 137451571470490) (lf 7896107270340352737310) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885013) (lf 639588115719241740) (lf 16711885013) (lf 16711885013)) (node (lf 3375377) (lf 1107967979624480790) (lf 3375377) (lf 3375377))) (node (node (lf 105014032031895) (lf 963883580894396494) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515681) (lf 882794047046451212) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 8781532961585907662860) (lf 663585) (lf 663585)) (node (lf 3375425) (lf 9076870025646728658970) (lf 3375425) (lf 3375425)))) (node (node (node (lf 84122371432581) (lf 3277179) (lf 107756703334442) (lf 84122371432581)) (node (lf 131404458745999) (lf 7895909108658213191704) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 134148203560993) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664330421) (lf 8781596013080202592270) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072140) (lf 954852741669879836) (lf 9076870056433054236754) (lf 82209907429036952849072140)) (node (lf 105015642742935) (lf 7527172387765978988572) (lf 105015642742935) (lf 105015642742935)) (node (lf 134154915848388) (lf 7231817306008113594376) (lf 134154915848388) (lf 134154915848388)) (node (lf 14020102025498824769596) (lf 1098987168514752532) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 32437673631771) (lf 1144009973803499566) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 9298113870836938735660) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 1098955282677137420) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375385) (lf 9076870023447705403414) (lf 3375385) (lf 3375385))) (node (node (lf 270361) (lf 1080983768276009050) (lf 270361) (lf 270361)) (node (lf 116561924366468) (lf 1157532865903755278) (lf 116561924366468) (lf 116561924366468)) (node (lf 16174882985) (lf 882783596853755918) (lf 16174882985) (lf 16174882985)) (node (lf 3424585) (lf 130849266024484) (lf 3424585) (lf 3424585)))) (node (node (node (lf 352269) (lf 3539327) (lf 1126008766681628714) (lf 352269)) (node (lf 7583703081) (lf 8855148807692109463576) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 1098993765584617505) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672215) (lf 84664811470868) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10403111059) (lf 954852741804097566) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 7895963155152276619294) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 9002758780282980319240) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578889919) (lf 747680004066017302) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 837756402579759250) (lf 927841589735833654) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228243487) (lf 9298140900131284402234) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 76968632811532) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 7231871359099246788634) (lf 3522847) (lf 3522847))) (node (node (lf 161631833538599) (lf 6862873421732043227152) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101460469257547055112) (lf 137449758998548) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 69826572574799) (lf 6125012664882062114830) (lf 69826572574799) (lf 69826572574799)) (node (lf 3293523) (lf 1126007667169984548) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112710479126669) (lf 1080953530431176720) (lf 1071965570347876402) (lf 112710479126669)) (node (lf 168229171806259) (lf 6198817663272125448220) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948497) (lf 9076428662987640897544) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710125068344) (lf 130849265975316) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1252030385236410391) (lf 963862690173468712) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 33539064487979) (lf 6715425577628246376478) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 7748515291257270468616) (lf 1777753) (lf 1777753)) (node (lf 2105599) (lf 9002758787979561713686) (lf 2105599) (lf 2105599))) (node (node (lf 103914386186381) (lf 1135009371618508858) (lf 103914386186381) (lf 103914386186381)) (node (lf 516129) (lf 1125988426656464904) (lf 516129) (lf 516129)) (node (lf 14967070927) (lf 9224119711366920847372) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 945840589646479386) (lf 3457325) (lf 3457325))) (node (node (lf 11879653513) (lf 7379409277394614468624) (lf 11879653513) (lf 11879653513)) (node (lf 14027399305) (lf 891801247240732698) (lf 14027399305) (lf 14027399305)) (node (lf 1974385) (lf 1107963581577854990) (lf 1974385) (lf 1974385)) (node (lf 3440993) (lf 91262820892710) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 13221568645) (lf 3309943) (lf 9002902911963730853926) (lf 13221568645)) (node (lf 26941189316623) (lf 9150485859658302554128) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 141298384584742) (lf 114912724033677) (lf 114912724033677)) (node (lf 1126035163149394130) (lf 1071934784022134798) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 96217938927759) (lf 1134996726496591896) (lf 9224317900536851087428) (lf 96217938927759)) (node (lf 65424767508519) (lf 9297933718055750565916) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 675614713312362504) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067229403) (lf 108856349179924) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 84628054252200188107210772) (lf 810743601377476654) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124077) (lf 9150566932148176764958) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 7748272099076415275020) (lf 16711884953) (lf 16711884953)) (node (lf 3490065) (lf 9002893895968383074326) (lf 3490065) (lf 3490065))) (node (node (lf 122608365592731) (lf 1144027565989544014) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 1157540562351046668) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 8781541968785162420236) (lf 1826977) (lf 1826977)) (node (lf 3506497) (lf 91262820859940) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110511187370117) (lf 3391869) (lf 134148203626538) (lf 110511187370117)) (node (lf 1071961176731410574) (lf 9297861658262689251352) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040845519) (lf 115459526115378) (lf 16040845519) (lf 16040845519)) (node (lf 1135041812513849524) (lf 9076870019049658892302) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 97316511015053) (lf 1116982328255512604) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107989974287311014) (lf 8043735265026314502172) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426781003847) (lf 74769609555976) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549821) (lf 1126015363751493652) (lf 16980549821) (lf 16980549821))) (node (node (lf 6107160603) (lf 918833290969448500) (lf 6107160603) (lf 6107160603)) (node (lf 12684992669) (lf 8043618184630142189620) (lf 12684992669) (lf 12684992669)) (node (lf 16846119123) (lf 7305586270103599759372) (lf 16846119123) (lf 16846119123)) (node (lf 3490073) (lf 9224480004834669281302) (lf 3490073) (lf 3490073))) (node (node (lf 1319065) (lf 1117024659922944112) (lf 1319065) (lf 1319065)) (node (lf 179226167279687) (lf 2416189460) (lf 179226167279687) (lf 179226167279687)) (node (lf 16107765928) (lf 1125977980355641358) (lf 16107765928) (lf 16107765928)) (node (lf 3391821) (lf 107756703334436) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 756694357259911184) (lf 1126015363751493674) (lf 1155085)) (node (lf 11879702673) (lf 7822176175558769311768) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 1126030756914511905) (lf 7583965257) (lf 7583965257)) (node (lf 140204310421687) (lf 882790193923571732) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139004497941) (lf 1116982328389730334) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 6862963501421172195358) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 882780298319052808) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310388959) (lf 891795194289356822) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 981886983952621714) (lf 1080963977066709046) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325103) (lf 630578723279699976) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 945832893064970252) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 9076545766473557393434) (lf 3211559) (lf 3211559))) (node (node (lf 100067236438178) (lf 5829873768000938803216) (lf 100067236438178) (lf 100067236438178)) (node (lf 119310502125765) (lf 882787994900373526) (lf 119310502125765) (lf 119310502125765)) (node (lf 1648386740367253582) (lf 7748326143371455447054) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3539285) (lf 1107994367903711268) (lf 3539285) (lf 3539285)))) (node (node (node (lf 774704907479523460) (lf 734172511369134104) (lf 1071972167417741362) (lf 774704907479523460)) (node (lf 33538661834789) (lf 6862900449926877265948) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157846528083) (lf 6124958618387998687240) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16712130745) (lf 91262283989012) (lf 16712130745) (lf 16712130745))) (node (node (lf 100615582834835) (lf 1134999476013858856) (lf 100615582834835) (lf 100615582834835)) (node (lf 67624193450035) (lf 7822230222052832739358) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401625) (lf 9224254817156718952456) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 882787994900447254) (lf 3219847) (lf 3219847))) (node (node (lf 103364831715468) (lf 963880282359513160) (lf 103364831715468) (lf 103364831715468)) (node (lf 1056825) (lf 76974471151628) (lf 1056825) (lf 1056825)) (node (lf 17114587351) (lf 945832893065019404) (lf 17114587351) (lf 17114587351)) (node (lf 3227955) (lf 1125984577425653786) (lf 3227955) (lf 3227955))) (node (node (lf 3154485291) (lf 8043492064049366286352) (lf 3154485291) (lf 3154485291)) (node (lf 14631420108) (lf 3355738145) (lf 14631420108) (lf 14631420108)) (node (lf 1657395039200477232) (lf 7305658328797149446158) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3539297) (lf 1098969576328478758) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 22541666230281) (lf 3449251) (lf 9002956955159259398182) (lf 22541666230281)) (node (lf 61026049810471) (lf 5829873772398985314328) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 3355787297) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528305913909) (lf 8781532962685419290638) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95668115996815) (lf 774708756574732316) (lf 9224471022924181962820) (lf 95668115996815)) (node (lf 65424633258007) (lf 7896026204447548293148) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530437) (lf 7231799291609604079624) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144052860663513274) (lf 135247849472020) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 119309428007063) (lf 918829992434565166) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 7379508369780556333096) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 9224011624975863758860) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293461) (lf 8781541974282720559126) (lf 3293461) (lf 3293461))) (node (node (lf 7010483411371519295630) (lf 1117009266760155220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5704884293) (lf 693632416597884942) (lf 5704884293) (lf 5704884293)) (node (lf 1153043564894748832) (lf 9003083041655174840332) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3342661) (lf 1071947978161569828) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 945863679390810154) (lf 110512261243017)) (node (lf 3288719405) (lf 6420178589958019465240) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 945863679390810145) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511223) (lf 82466190835732) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114910844559503) (lf 774708756708950046) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974220062870) (lf 9150566931048665137180) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232641372183) (lf 1071931485487136776) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827243728991) (lf 693636808403271702) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 102815008792731) (lf 981883685752750132) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 7896107283534492270646) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868826) (lf 693631311247785996) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3440925) (lf 882790193923653658) (lf 3440925) (lf 3440925))) (node (node (lf 3557105701) (lf 1144050655733727352) (lf 3557105701) (lf 3557105701)) (node (lf 14362935495) (lf 107756703195156) (lf 14362935495) (lf 14362935495)) (node (lf 16174915757) (lf 675618012249899022) (lf 16174915757) (lf 16174915757)) (node (lf 3359055) (lf 134148203626532) (lf 3359055) (lf 3359055)))) (node (node (node (lf 24740957921293) (lf 819744752043212816) (lf 1126035154961088554) (lf 24740957921293)) (node (lf 16174686381) (lf 7896017195049270280216) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 630578717038575624) (lf 14027448521) (lf 14027448521)) (node (lf 1117028513516011702) (lf 1098962979258581012) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1243022086335823893) (lf 783718705078321192) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416622761) (lf 7895981169550786134046) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068439) (lf 1125974681820938248) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099734106302) (lf 1107967979624366102) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 33537051025421) (lf 900822190994817082) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292319) (lf 88519813136392) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 1125976880844144652) (lf 6376087583) (lf 6376087583)) (node (lf 3375401) (lf 891797393312661530) (lf 3375401) (lf 3375401))) (node (node (lf 89462576903014139050622984) (lf 7379400270195359711248) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14564270279) (lf 1107967980363235350) (lf 14564270279) (lf 14564270279)) (node (lf 140203907735727) (lf 747675606019506190) (lf 140203907735727) (lf 140203907735727)) (node (lf 3359067) (lf 1108000964973576228) (lf 3359067) (lf 3359067)))) (node (node (node (lf 918828892453707908) (lf 783715955561054232) (lf 1108016358136594482) (lf 918828892453707908)) (node (lf 64324987412517) (lf 7822131141761518780444) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 7748272096877392019464) (lf 120410953392339) (lf 120410953392339)) (node (lf 16711884985) (lf 1071947978161569812) (lf 16711884985) (lf 16711884985))) (node (node (lf 100615985488019) (lf 819749701120606252) (lf 100615985488019) (lf 100615985488019)) (node (lf 67623924883483) (lf 7379535385880762466334) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901705) (lf 9224443968341068857352) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 1098960780235456534) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915343) (lf 1144024267454660680) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564857) (lf 76968230133772) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 882782497342373900) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 9076680874462378754074) (lf 3391797) (lf 3391797))) (node (node (lf 1417261) (lf 7822176171160722800656) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 108856349065249) (lf 1679437) (lf 1679437)) (node (lf 16175194321) (lf 9076545759876487626766) (lf 16175194321) (lf 16175194321)) (node (lf 3285391) (lf 891803990382493734) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1188972293469110281) (lf 3187075) (lf 9076870032243798425638) (lf 1188972293469110281)) (node (lf 131403519221903) (lf 6641530511643681980440) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730831) (lf 108856349114401) (lf 16040730831) (lf 16040730831)) (node (lf 139104664576213) (lf 7748524301755060109326) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 837759151358033948) (lf 9076870049835984470086) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 8855274910680699322396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109380) (lf 9076473698983914684424) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14020102025499227619420) (lf 1098986069003108372) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7969822190145161576584) (lf 981880387217866798) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 6862999537914772619308) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961242) (lf 76968632680460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227927) (lf 8781596017478249103382) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843072142) (lf 1080981569252753494) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 116561924391109) (lf 78068144414734) (lf 116561924391109) (lf 116561924391109)) (node (lf 958501) (lf 693632409685622798) (lf 958501) (lf 958501)) (node (lf 3260743) (lf 3355787300) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900812294652502148) (lf 3408255) (lf 1126007667169984554) (lf 900812294652502148)) (node (lf 3288703017) (lf 7600770210677578252312) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 1098986072023400516) (lf 1712209) (lf 1712209)) (node (lf 1684415537923153974) (lf 945838390622994452) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7674566190327676371080) (lf 837759151492251678) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 6862945487022662680606) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 747672308289945608) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186097745982) (lf 7231817313704694988822) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 120409073885339) (lf 1144013272338382900) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 8043699252721969889338) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 9002704739286475030540) (lf 6241869853) (lf 6241869853)) (node (lf 3408159) (lf 1098962979258662938) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 6198790635077291409424) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 115454224113684) (lf 40136939708425) (lf 40136939708425)) (node (lf 16107798700) (lf 7748308128972945932302) (lf 16107798700) (lf 16107798700)) (node (lf 3162451) (lf 945863679390810148) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9887797121271134814221) (lf 927831143100301328) (lf 1098986069003108402) (lf 9887797121271134814221)) (node (lf 32439284441139) (lf 7896107267041817853976) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948557) (lf 7305541231908302716936) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070710259515480) (lf 3355738132) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 30238650343447) (lf 900812295390167080) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 6862972508620426952734) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 1098953083654127624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056895) (lf 7231871356900223533078) (lf 1056895) (lf 1056895))) (node (node (lf 85837127537679366701088780) (lf 963872585778118714) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325151) (lf 891801246032773128) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 7305658327697637818380) (lf 8523604047) (lf 8523604047)) (node (lf 3506473) (lf 1107970178647670810) (lf 3506473) (lf 3506473))) (node (node (lf 11879653543) (lf 6346391609265000529936) (lf 11879653543) (lf 11879653543)) (node (lf 114912455598217) (lf 88521021145114) (lf 114912455598217) (lf 114912455598217)) (node (lf 139654084812974) (lf 891790796242845710) (lf 139654084812974) (lf 139654084812974)) (node (lf 3178845) (lf 1126030756914511908) (lf 3178845) (lf 3178845)))) (node (node (node (lf 25840603766799) (lf 900809545872900120) (lf 7748524331441874059332) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 9150296715071022415900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 981902380739747986) (lf 74769206771720) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827377979451) (lf 3355787284) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963857191877664914) (lf 927836092177694764) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 138001394393243) (lf 8855274911780210950174) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 639588114242846732) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 891795194289471510) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572614550798358) (lf 1080976071694614604) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 76968632786956) (lf 1548465) (lf 1548465)) (node (lf 778273) (lf 1098955282677383180) (lf 778273) (lf 778273)) (node (lf 3391803) (lf 9224263834251578359834) (lf 3391803) (lf 3391803))) (node (node (lf 11068316686594672508940) (lf 7822203192758487072784) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12249052440094493409292) (lf 130849265975329) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16174948529) (lf 945833992576647182) (lf 16174948529) (lf 16174948529)) (node (lf 3441009) (lf 1107976775717503014) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 1335443) (lf 3211639) (lf 9076680881059448520742) (lf 1335443)) (node (lf 1433647) (lf 7822320286348798918672) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 137447141048353) (lf 13758931085) (lf 13758931085)) (node (lf 16846348531) (lf 882783596854001678) (lf 16846348531) (lf 16846348531))) (node (node (lf 5301985295) (lf 981874339165716504) (lf 8781596042767016542276) (lf 5301985295)) (node (lf 1499191) (lf 8043537106642709839900) (lf 1499191) (lf 1499191)) (node (lf 51132995624981) (lf 1071931485487005704) (lf 51132995624981) (lf 51132995624981)) (node (lf 1702429936633724986) (lf 135247849406484) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 13745439023113) (lf 1116987276527599660) (lf 13745439023113) (lf 13745439023113)) (node (lf 137451705688218) (lf 8043699237328807100446) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368537) (lf 639588116256112652) (lf 14564368537) (lf 14564368537)) (node (lf 3408145) (lf 7305793441184017317910) (lf 3408145) (lf 3408145))) (node (node (lf 122606218076311) (lf 1080977171206242382) (lf 122606218076311) (lf 122606218076311)) (node (lf 1450145) (lf 891789696731193356) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 9002893890470824935436) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408193) (lf 9224443978236673507354) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92918464454789) (lf 3309947) (lf 108856349179946) (lf 92918464454789)) (node (lf 855780697969049742) (lf 8043483061248158040088) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972615) (lf 135247849406497) (lf 14966972615) (lf 14966972615)) (node (lf 1135043461982863572) (lf 9002956941965119864846) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82209907429036952849072136) (lf 963859940924637212) (lf 9224471030620763357266) (lf 82209907429036952849072136)) (node (lf 135802505322663) (lf 7822338307344378200092) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 7748326140072920563720) (lf 1761367) (lf 1761367)) (node (lf 16980599029) (lf 1107994367903711252) (lf 16980599029) (lf 16980599029))) (node (node (lf 50029859676187) (lf 819754099167117364) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 7379508373079091216430) (lf 12685058221) (lf 12685058221)) (node (lf 16846151899) (lf 1107962482066096140) (lf 16846151899) (lf 16846151899)) (node (lf 3408153) (lf 9224443976037650251798) (lf 3408153) (lf 3408153))) (node (node (lf 270353) (lf 1117012565295038554) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 891790796242821134) (lf 1630279) (lf 1630279)) (node (lf 16711753897) (lf 945833992576466958) (lf 16711753897) (lf 16711753897)) (node (lf 3457353) (lf 134148203560996) (lf 3457353) (lf 3457353)))) (node (node (node (lf 221199) (lf 734170311808974864) (lf 1071972167417741354) (lf 221199)) (node (lf 7583703057) (lf 9297870665461944008728) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 1098993768604794962) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672183) (lf 747682203089190932) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161207443) (lf 963859941058854942) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 8043537107742221467678) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 9076545756577952743432) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204578824415) (lf 82466190950422) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 981871590655615122) (lf 954863187500105782) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341871) (lf 9371927876426256826426) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 76969169682444) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 7305658335394219212826) (lf 3178789) (lf 3178789))) (node (node (lf 100617059377319) (lf 7379382255796850196496) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039095304) (lf 88520752660502) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826572574767) (lf 693632410759413774) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342675) (lf 945864778902454308) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112711552868493) (lf 1116982327450206224) (lf 1098987168514752562) (lf 112711552868493)) (node (lf 1482805) (lf 6346391615862070296604) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 5534662808028219293704) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712130805) (lf 134148203511828) (lf 16712130805) (lf 16712130805))) (node (node (lf 1252047977422454807) (lf 981877088682983464) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67624059232299) (lf 6862999530218191224862) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973401685) (lf 8781532959386884407304) (lf 5973401685) (lf 5973401685)) (node (lf 2105597) (lf 9076545764274534137878) (lf 2105597) (lf 2105597))) (node (node (lf 87971467575436) (lf 1144016570873266234) (lf 87971467575436) (lf 87971467575436)) (node (lf 499761) (lf 639588115115261964) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 76969169731596) (lf 17114587355) (lf 17114587355)) (node (lf 3522861) (lf 1071941381091901466) (lf 3522861) (lf 3522861))) (node (node (lf 12416524425) (lf 7526983229984559317008) (lf 12416524425) (lf 12416524425)) (node (lf 14564270217) (lf 2818867233) (lf 14564270217) (lf 14564270217)) (node (lf 1657395039200723024) (lf 1125977980355772430) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3473761) (lf 882796790993469478) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 13221601413) (lf 3375481) (lf 9076689888258703278118) (lf 13221601413)) (node (lf 61026184060967) (lf 7822347307946563190800) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432077) (lf 882796797234806822) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 1098956382189010958) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 1144003925751349272) (lf 9003083072441500418116) (lf 113810124972175)) (node (lf 34638307680295) (lf 7379481341585722294300) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 6124994647185017716744) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067032763) (lf 115454224252948) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210760) (lf 819750800632234030) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 9298140884738121613342) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 8781289767206029213708) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178773) (lf 9076680872263355498518) (lf 3178773) (lf 3178773))) (node (node (lf 105014031999119) (lf 963886879429279828) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 1071933684510367756) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 9002902897670079692812) (lf 1777873) (lf 1777873)) (node (lf 3522881) (lf 882796790993436708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 135247849472042) (lf 92919001391241)) (node (lf 8781505959783715618958) (lf 9371648634557661675544) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972559) (lf 135247849472033) (lf 14966972559) (lf 14966972559)) (node (lf 1135043461982617780) (lf 9224443971639603740686) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 114908697059469) (lf 1134996726765027356) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287310998) (lf 9298113862040845713436) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 47834326425623) (lf 74770146426888) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606975676) (lf 1099009158747635732) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 50031738740763) (lf 927840490224205876) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 9297996781644673400884) (lf 16980091053) (lf 16980091053)) (node (lf 14698569883) (lf 9002686724887965515788) (lf 14698569883) (lf 14698569883)) (node (lf 3522841) (lf 747682203089272858) (lf 3522841) (lf 3522841))) (node (node (lf 1319057) (lf 1135039058432458864) (lf 1319057) (lf 1319057)) (node (lf 179226167328839) (lf 10804822036) (lf 179226167328839) (lf 179226167328839)) (node (lf 16644636840) (lf 5682272792713718054926) (lf 16644636840) (lf 16644636840)) (node (lf 3440973) (lf 108856349179940) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1946296333) (lf 774708755769425936) (lf 1108016358136594474) (lf 1946296333)) (node (lf 16174686383) (lf 7822203197156533583896) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 5239505895649074839560) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 891797393312530452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190542357) (lf 1134996726899245086) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639145) (lf 7379472335485979164702) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 891787497708011528) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310388927) (lf 945838390623109142) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15944730714125) (lf 1116992774085738550) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 725157614459142152) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 1071933684510392332) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 9224119719063502241818) (lf 3260711) (lf 3260711))) (node (node (lf 1384489) (lf 6198808649475800924176) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 882794047717539862) (lf 13490512069) (lf 13490512069)) (node (lf 1648379043718479918) (lf 8781343811501069385742) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3359063) (lf 1126008766681628708) (lf 3359063) (lf 3359063)))) (node (node (node (lf 918820095555379332) (lf 734173610880778264) (lf 1098993765584617522) (lf 918820095555379332)) (node (lf 33538661834773) (lf 7379409283991684235292) (lf 33538661834773) (lf 33538661834773)) (node (lf 185823237144659) (lf 639585916695986184) (lf 185823237144659) (lf 185823237144659)) (node (lf 16712114393) (lf 91262820859924) (lf 16712114393) (lf 16712114393))) (node (node (lf 100615985504407) (lf 1144006675268616232) (lf 100615985504407) (lf 100615985504407)) (node (lf 32439015923739) (lf 7896017198347805163550) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 8781541966586139164680) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 891795194289405974) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1080973872671359048) (lf 1302559) (lf 1302559)) (node (lf 401441) (lf 725162012774154252) (lf 401441) (lf 401441)) (node (lf 14967038111) (lf 1098955282677317644) (lf 14967038111) (lf 14967038111)) (node (lf 3277107) (lf 7305793443383040573466) (lf 3277107) (lf 3277107))) (node (node (lf 3959791659) (lf 9297870661063897497616) (lf 3959791659) (lf 3959791659)) (node (lf 1687756) (lf 107756703219745) (lf 1687756) (lf 1687756)) (node (lf 1974511) (lf 7748380186566983991310) (lf 1974511) (lf 1974511)) (node (lf 3211631) (lf 1107976775717437478) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 40133852274697) (lf 3473785) (lf 9076743931454231822374) (lf 40133852274697)) (node (lf 61026049810447) (lf 6198808653873847435288) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920488879407095822) (lf 10804936746) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 8389566517) (lf 9002893891570336563214) (lf 8389566517) (lf 8389566517))) (node (node (lf 113260302041231) (lf 783715955829489692) (lf 9224480030123436720196) (lf 113260302041231)) (node (lf 34638307581975) (lf 7527109337371195686940) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771155) (lf 7305586267904576503816) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135045111048782010) (lf 891820483057057812) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 828750302635278472) (lf 927837191689322542) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107765) (lf 8043618178033072422952) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 693631310173995020) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326229) (lf 9002902903167637831702) (lf 3326229) (lf 3326229))) (node (node (lf 8191075032088930599054) (lf 1135023665269669972) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459212463857270853) (lf 88520215789582) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1990819) (lf 9076897039547911536652) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 1098969576328445988) (lf 3162439) (lf 3162439)))) (node (node (node (lf 756688309946753156) (lf 3539325) (lf 1071964470836232234) (lf 756688309946753156)) (node (lf 3288719401) (lf 6641539518842936737816) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 945863684692525124) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440148023) (lf 82466727706644) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 97316510998665) (lf 783715955963707422) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515577) (lf 9298140883638609985564) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 1098953083654012936) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186634747998) (lf 6125012669280108625942) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 120407194837147) (lf 1080962877555081268) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341815) (lf 7896161326730020814902) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 693631311784656908) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 891797393312612378) (lf 3473693) (lf 3473693))) (node (node (lf 3557138469) (lf 1144052854756982908) (lf 3557138469) (lf 3557138469)) (node (lf 14362984647) (lf 107762944606228) (lf 14362984647) (lf 14362984647)) (node (lf 16980222125) (lf 675618012786769934) (lf 16980222125) (lf 16980222125)) (node (lf 3408207) (lf 135247849472036) (lf 3408207) (lf 3408207)))) (node (node (node (lf 42333143965709) (lf 837759150552727568) (lf 891820483057057842) (lf 42333143965709)) (node (lf 11879653521) (lf 7896026202248525037592) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 6124949611188743929864) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371592886) (lf 1125984577425457172) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1243039678521868309) (lf 810740302842593320) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416622745) (lf 8043555122140730982430) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 882780298319118344) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 1125982378402283542) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51129237069837) (lf 918836589504331834) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325175) (lf 74769609531400) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 747674506776330252) (lf 6376054863) (lf 6376054863)) (node (lf 3408169) (lf 945840589646413850) (lf 3408169) (lf 3408169))) (node (node (lf 10920724719606218145800) (lf 8043483056850111528976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119310502125705) (lf 84664811528218) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507191861423) (lf 78068144439310) (lf 132507191861423) (lf 132507191861423)) (node (lf 3391835) (lf 1126015363751493668) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1171471) (lf 810737553325326360) (lf 1108019656671526962) (lf 1171471)) (node (lf 64324987412501) (lf 7895918118056491204636) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410819158163) (lf 8781289765007005958152) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445854497302812229816) (lf 1098969576328445972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118209782145171) (lf 837764099630121004) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550665770) (lf 7527109338470707314718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973286937) (lf 9076897037348888281096) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 1107967979624415254) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431771) (lf 954875282128011340) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564849) (lf 88520081571852) (lf 1564849) (lf 1564849)) (node (lf 9371950412022486253726) (lf 891789696731332620) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3424565) (lf 9224254827052323602458) (lf 3424565) (lf 3424565))) (node (node (lf 26941055131685) (lf 6641602564839673528336) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495245659191222340) (lf 108862456250404) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 16175194289) (lf 78068681359374) (lf 16175194289) (lf 16175194289)) (node (lf 3342703) (lf 945847186716246054) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1188989885655154697) (lf 3195259) (lf 9076897053841562697766) (lf 1188989885655154697)) (node (lf 105015105872015) (lf 6862891440528599253016) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448463) (lf 108862456250410) (lf 14027448463) (lf 14027448463)) (node (lf 139104933028053) (lf 8781541969884674048014) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9346855575561) (lf 900809546141335580) (lf 9076897071433748742214) (lf 9346855575561)) (node (lf 101717107859607) (lf 9150422815860589019164) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761551708356) (lf 9224047651573859532808) (lf 118761551708356) (lf 118761551708356)) (node (lf 14020102025499227619388) (lf 1107993268392067092) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 972878685320454280) (lf 1080959579020197934) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107381) (lf 7822230229749414133804) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844770185242) (lf 76969169551372) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3277079) (lf 9002956946363166375958) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1117010366271782998) (lf 1318945) (lf 1318945)) (node (lf 954875284611965060) (lf 88520215838734) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 565285) (lf 78067741655054) (lf 565285) (lf 565285)) (node (lf 3293511) (lf 107756703268900) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900812294652559497) (lf 3441023) (lf 945864778902454314) (lf 900812294652559497)) (node (lf 3288702993) (lf 7822131139562495524888) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 1107993268392067105) (lf 5436465229) (lf 5436465229)) (node (lf 1684412239320891446) (lf 1071939182068416532) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7674638256168252850316) (lf 900809546275553310) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 7379454321087469649950) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 7231871349203642138632) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711701987074490430) (lf 8781343815899115896854) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 102815008776339) (lf 837769597188259894) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309039) (lf 8043735281518988918842) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 9076491715581447454732) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 1107970178647621658) (lf 3440927) (lf 3440927))) (node (node (lf 1324087980348211239) (lf 6346364587667236257808) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535120453641) (lf 115459526115348) (lf 44535120453641) (lf 44535120453641)) (node (lf 16913105068) (lf 8781325797102559870990) (lf 16913105068) (lf 16913105068)) (node (lf 3195219) (lf 1071964470836232228) (lf 3195219) (lf 3195219)))) (node (node (node (lf 86321394720901) (lf 954852740864573456) (lf 1107993268392067122) (lf 86321394720901)) (node (lf 1378133375436881971) (lf 8043681219631762702360) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432081) (lf 7748263089678137262088) (lf 14027432081) (lf 14027432081)) (node (lf 13872528070710259515448) (lf 107756703219732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 47830836387863) (lf 918826693899681832) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 7379481342685233922078) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 1107960283043086344) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1056893) (lf 7305658333195195957270) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280084) (lf 981886984287633466) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9371806279240076607646) (lf 945844441561317384) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6375989279) (lf 7748380185467472363532) (lf 6375989279) (lf 6375989279)) (node (lf 3522857) (lf 1125984577425588250) (lf 3522857) (lf 3522857))) (node (node (lf 101716168335497) (lf 6420178585559972954128) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270277) (lf 84671052726298) (lf 14564270277) (lf 14564270277)) (node (lf 131957436039342) (lf 945833992576598030) (lf 131957436039342) (lf 131957436039342)) (node (lf 3318163) (lf 1108019656671526948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43432789811215) (lf 918823944382414872) (lf 8781541999571487998020) (lf 43432789811215)) (node (lf 12617973941) (lf 9297870667660967264284) (lf 12617973941) (lf 12617973941)) (node (lf 1089988771796639890) (lf 747672307484491784) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727731871803) (lf 107756703268884) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386017198226) (lf 954857689941966892) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 138001528610971) (lf 9150422816960100646942) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 5534662810227242549260) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 945838390623223830) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550798350) (lf 1117004868713644108) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 88520081621004) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 1107962482066341900) (lf 761937) (lf 761937)) (node (lf 3506491) (lf 9002956948562189631514) (lf 3506491) (lf 3506491))) (node (node (lf 11068316686594672459788) (lf 7379508356586416799760) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432133) (lf 130852689133604) (lf 14027432133) (lf 14027432133)) (node (lf 16174948529) (lf 1071934784022069262) (lf 16174948529) (lf 16174948529)) (node (lf 3457393) (lf 7305793449980110340134) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 10872832132) (lf 3252619) (lf 9224254833649393369126) (lf 10872832132)) (node (lf 26941189349415) (lf 7896107262643771342864) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679501) (lf 91262283989025) (lf 1679501) (lf 1679501)) (node (lf 16577880275) (lf 891790796242960398) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863667727) (lf 1080953530968047640) (lf 9002956971651933814852) (lf 43433863667727)) (node (lf 31339772796967) (lf 6862963500321660567580) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 1098953083653881864) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140443) (lf 137447141097492) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 31337759301653) (lf 1135001675037114412) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 7896161313535881281566) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 7231763265011608305676) (lf 16711885001) (lf 16711885001)) (node (lf 3440913) (lf 7748515298953851863062) (lf 3440913) (lf 3440913))) (node (node (lf 105014032031887) (lf 1117005968225271886) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105521) (lf 891801246301208588) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 9076680866765797359628) (lf 1827033) (lf 1827033)) (node (lf 3440961) (lf 9076897047244492931098) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110510650499205) (lf 3342715) (lf 115454224252970) (lf 110510650499205)) (node (lf 1071961176731410598) (lf 8855139800492854706200) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714439) (lf 137447141097505) (lf 16040714439) (lf 16040714439)) (node (lf 1135043461982863540) (lf 9076743918260092289038) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 82209907429036952849055752) (lf 981874339434151964) (lf 9224480037820018114642) (lf 82209907429036952849055752)) (node (lf 135801968320663) (lf 8043699236229295472668) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 9224065665972369047560) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105067245757) (lf 1071972167417741332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 50031738724379) (lf 837768497676632116) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 7822230230848925761582) (lf 12685058205) (lf 12685058205)) (node (lf 14967070875) (lf 675616912335618060) (lf 14967070875) (lf 14967070875)) (node (lf 3424537) (lf 9076897045045469675542) (lf 3424537) (lf 3424537))) (node (node (lf 1319071) (lf 1135026963804553306) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 945844441963970574) (lf 47834058006599) (lf 47834058006599)) (node (lf 16644964552) (lf 1071934784021889038) (lf 16644964552) (lf 16644964552)) (node (lf 3490121) (lf 135247849406500) (lf 3490121) (lf 3490121)))) (node (node (node (lf 352271) (lf 734172510832263184) (lf 1098993765584617514) (lf 352271)) (node (lf 11879702701) (lf 9371657641756916432920) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 1108000967859552338) (lf 7583965261) (lf 7583965261)) (node (lf 136905775308983) (lf 84665214124052) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14161240211) (lf 981874339568369694) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 9297915704756752678942) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 9224119709167897591816) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578824383) (lf 82466727821334) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 981886983952629915) (lf 963870386754863158) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 9298113888429124780108) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 882782497342259212) (lf 8389369885) (lf 8389369885)) (node (lf 3309861) (lf 8781397861293667696666) (lf 3309861) (lf 3309861))) (node (node (lf 95668787273890) (lf 8043465042451602014224) (lf 95668787273890) (lf 95668787273890)) (node (lf 12101460473106039078920) (lf 82466190925846) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129856700463) (lf 693632411296284686) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391829) (lf 1071965570347876388) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112710479093893) (lf 1134996725959720976) (lf 1107994367903711282) (lf 112710479093893)) (node (lf 31339638579237) (lf 6420178592157042720796) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 5682236760618164142088) (lf 1728595) (lf 1728595)) (node (lf 136905775554777) (lf 135247849357332) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1252047979033067543) (lf 1080956280485314600) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624059232283) (lf 7379508364282998194206) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401673) (lf 9002893888271801679880) (lf 5973401673) (lf 5973401673)) (node (lf 2105593) (lf 9224119716864478986262) (lf 2105593) (lf 2105593))) (node (node (lf 103364831715482) (lf 927851485340483656) (lf 103364831715482) (lf 103364831715482)) (node (lf 499745) (lf 725157614727577612) (lf 499745) (lf 499745)) (node (lf 14967070879) (lf 882782497342308364) (lf 14967070879) (lf 14967070879)) (node (lf 3162419) (lf 1098962979258777626) (lf 3162419) (lf 3162419))) (node (node (lf 828759099802173576) (lf 7822131135164449013776) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7969930299079227113608) (lf 10804871204) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1657395039200722992) (lf 747675606824828942) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3490145) (lf 891803990382428198) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 107761535877253) (lf 3408249) (lf 9224263840848648126502) (lf 107761535877253)) (node (lf 34637770743847) (lf 7896161305839299887120) (lf 34637770743847) (lf 34637770743847)) (node (lf 13758931085) (lf 891803996489564198) (lf 13758931085) (lf 13758931085)) (node (lf 68727597867093) (lf 7305793436785970806798) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198713999) (lf 734173611149213724) (lf 9076870048736472842308) (lf 113811198713999)) (node (lf 30239992635415) (lf 6862999529118679597084) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 675614713715015688) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204578660539) (lf 130849266090004) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107194376) (lf 837765199141748782) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 9371927861033094037534) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 9002650696090946486284) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 9224254824853300346902) (lf 3195157) (lf 3195157))) (node (node (lf 122606218043535) (lf 981901277938794580) (lf 122606218043535) (lf 122606218043535)) (node (lf 5167980613) (lf 1125988426924900364) (lf 5167980613) (lf 5167980613)) (node (lf 1777825) (lf 8781596011980690964492) (lf 1777825) (lf 1777825)) (node (lf 3547567) (lf 891803990382395428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 3441021) (lf 137447141163050) (lf 110511187435657)) (node (lf 1071961176664227982) (lf 6198817661073102192664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 891820483057057825) (lf 16040714383) (lf 16040714383)) (node (lf 2023543) (lf 82465788182548) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015049) (lf 1144003926019784732) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107986675685179542) (lf 8043744272225569259548) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65426781003799) (lf 882780298319003656) (lf 65426781003799) (lf 65426781003799)) (node (lf 2089087) (lf 1108019656671526932) (lf 2089087) (lf 2089087))) (node (node (lf 6107389979) (lf 954862087988478004) (lf 6107389979) (lf 6107389979)) (node (lf 16980091037) (lf 9298113875234985246772) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855771) (lf 9076473701182937939980) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375389) (lf 84665214205978) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 1144046257687216240) (lf 1368227) (lf 1368227)) (node (lf 117661570236615) (lf 17247272980) (lf 117661570236615) (lf 117661570236615)) (node (lf 16980517069) (lf 675618011847245838) (lf 16980517069) (lf 16980517069)) (node (lf 3457357) (lf 115454224252964) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5167521805) (lf 783715955024183312) (lf 1126030756914511914) (lf 5167521805)) (node (lf 11879686313) (lf 6715425574329711493144) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 630578715964833800) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371822294) (lf 945840589646282772) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 46732801155093) (lf 1144003926154002462) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 7527046288075924013086) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 1098953083654062088) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310257855) (lf 1071939182068531222) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 33537051025429) (lf 1135007172595253302) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325179) (lf 725162012505718792) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 1098955282677268492) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 84665751126042) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663461) (lf 6420169578360718196752) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 1107967979624341526) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648386740299874350) (lf 9076491716680959082510) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3424599) (lf 1071972167417741348) (lf 3424599) (lf 3424599)))) (node (node (node (lf 918828891648401540) (lf 756694357796782104) (lf 1108000964973576242) (lf 918828891648401540)) (node (lf 64325524299827) (lf 7526983236581629083676) (lf 64325524299827) (lf 64325524299827)) (node (lf 185823505580115) (lf 639585917232857096) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712114361) (lf 882796790993436692) (lf 16712114361) (lf 16712114361))) (node (node (lf 118208171548823) (lf 783720904101576748) (lf 118208171548823) (lf 118208171548823)) (node (lf 67623924949035) (lf 8043591150937750011934) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901717) (lf 9002956938666584981512) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 945838390623158294) (lf 3449251) (lf 3449251))) (node (node (lf 17044242358287) (lf 1117002669690388552) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 675616918576742412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 1107962482066276364) (lf 17114587343) (lf 17114587343)) (node (lf 3309875) (lf 7748515301152875118618) (lf 3309875) (lf 3309875))) (node (node (lf 3959808043) (lf 6346436645261274316816) (lf 3959808043) (lf 3959808043)) (node (lf 1786060) (lf 107762944606244) (lf 1786060) (lf 1786060)) (node (lf 16175194321) (lf 8781397854696597929998) (lf 16175194321) (lf 16175194321)) (node (lf 3244399) (lf 1125991174495354918) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 40134926016521) (lf 3506553) (lf 9224317884044176670758) (lf 40134926016521)) (node (lf 61026049777679) (lf 6346382606463792283672) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 107756703268897) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 9076680867865308987406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113261375783055) (lf 810737553593761820) (lf 9076743949046417866822) (lf 113261375783055)) (node (lf 65425170161703) (lf 7822257242551085383708) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470319301) (lf 8781325793804024987656) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144052310303523002) (lf 945863679390810132) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 972865490711134344) (lf 954858789453594670) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094009373) (lf 7822320299542938452008) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 76968230027276) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162391) (lf 9076689879462610255894) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 1144030864524427348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 78073982910478) (lf 117111747322053) (lf 117111747322053)) (node (lf 1982626) (lf 9224470992137856385036) (lf 1982626) (lf 1982626)) (node (lf 3211591) (lf 1107976775717404708) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900803498022609028) (lf 3359103) (lf 1098986069003108394) (lf 900803498022609028)) (node (lf 3288719377) (lf 6862900447727854010392) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491791) (lf 1071964474259128388) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826975031351) (lf 882787994900283412) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114908697043081) (lf 810737553727979550) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655861) (lf 9371927859933582409756) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1107960283042971656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138711704186634747966) (lf 693636808805924886) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 102814874558611) (lf 1116991674574110772) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341807) (lf 8043681238323460374586) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 7231817308207136849932) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 945840589646364698) (lf 3490077) (lf 3490077))) (node (node (lf 1315079681447624741) (lf 5756068777307456864272) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 107760797122580) (lf 1646665) (lf 1646665)) (node (lf 16913400012) (lf 7231799294908138962958) (lf 16913400012) (lf 16913400012)) (node (lf 3440975) (lf 137447141163044) (lf 3440975) (lf 3440975)))) (node (node (node (lf 42334217707533) (lf 900809545336029200) (lf 945863679390810162) (lf 42334217707533)) (node (lf 16174686377) (lf 8043618169236979400728) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 630578717978099720) (lf 14027448465) (lf 14027448465)) (node (lf 1144050111280234678) (lf 91262015537172) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1243039680132481045) (lf 819747502097350696) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622837) (lf 9297933719155262193694) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 891787497708077064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099197104318) (lf 747680004334469142) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 51131384569883) (lf 927843788759089210) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819226783) (lf 74775448141832) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 747674507313201164) (lf 8523604055) (lf 8523604055)) (node (lf 3424553) (lf 1071941381091835930) (lf 3424553) (lf 3424553))) (node (node (lf 10920724719606218129416) (lf 9150287701274697891856) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490512009) (lf 88521021095962) (lf 13490512009) (lf 13490512009)) (node (lf 140203773255855) (lf 78068681310222) (lf 140203773255855) (lf 140203773255855)) (node (lf 3440987) (lf 1099009158747635748) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2080514063) (lf 819744752580083736) (lf 1126034055449444402) (lf 2080514063)) (node (lf 64324987297813) (lf 8043492070646436053020) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605361344659) (lf 9002650693891923230728) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056315) (lf 1107976775717404692) (lf 2056315) (lf 2056315))) (node (node (lf 118209782210711) (lf 900814494413422636) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558541550665754) (lf 7822257243650597011486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 9224470989938833129480) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 1125982378402332694) (lf 3178761) (lf 3178761))) (node (node (lf 86440483642843358226989070) (lf 963882481382768716) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564833) (lf 141296639705100) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 945832893065084940) (lf 778333) (lf 778333)) (node (lf 3359031) (lf 9002902905366661087258) (lf 3359031) (lf 3359031))) (node (node (lf 33538124898341) (lf 7822194185559232315408) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052440094493409292) (lf 115454224138273) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1974481) (lf 882783596853936142) (lf 1974481) (lf 1974481)) (node (lf 3375473) (lf 1071947978161668134) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1188989886728896521) (lf 3219847) (lf 9224471006431507546150) (lf 1188989886728896521)) (node (lf 131404458746023) (lf 7379400274593406222360) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967751) (lf 115454224187425) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028021) (lf 9002902898769591320590) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44531361882121) (lf 918823944650850332) (lf 9224471024023693590598) (lf 44531361882121)) (node (lf 135802102669479) (lf 9297996768450533867548) (lf 135802102669479) (lf 135802102669479)) (node (lf 134154915848402) (lf 693629111821877256) (lf 134154915848402) (lf 134154915848402)) (node (lf 114852675792889672658288700) (lf 1126007667169984532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 1116988376039227438) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 9297969755648862617644) (lf 12685107373) (lf 12685107373)) (node (lf 14967070931) (lf 882782497342128140) (lf 14967070931) (lf 14967070931)) (node (lf 3293463) (lf 9076743922658138800150) (lf 3293463) (lf 3293463))) (node (node (lf 270367) (lf 1135024764781297750) (lf 270367) (lf 270367)) (node (lf 112163609419908) (lf 882783596853862414) (lf 112163609419908) (lf 112163609419908)) (node (lf 16712081609) (lf 78068144308238) (lf 16712081609) (lf 16712081609)) (node (lf 3342663) (lf 108856349114404) (lf 3342663) (lf 3342663)))) (node (node (node (lf 122893) (lf 3473791) (lf 1098987168514752554) (lf 122893)) (node (lf 7583703085) (lf 7895918115857467949080) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 945864784204152902) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537855774774) (lf 1098960780235292692) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7674638256168252850312) (lf 918823944785068062) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 7600815249972386922526) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 7305658325498614562824) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578889967) (lf 9076491721079005593622) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 120407194820755) (lf 900819991971561526) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309023) (lf 8855419042361449857082) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 9224065668171392303116) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 1125984577425539098) (lf 3473695) (lf 3473695))) (node (node (lf 161631296618535) (lf 6420151563962208682000) (lf 161631296618535) (lf 161631296618535)) (node (lf 48933166964745) (lf 134148203487252) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554572898476) (lf 9076473702282449567758) (lf 138554572898476) (lf 138554572898476)) (node (lf 3227987) (lf 1098986069003108388) (lf 3227987) (lf 3227987)))) (node (node (node (lf 112709673787525) (lf 963859940119330832) (lf 1126007667169984562) (lf 112709673787525)) (node (lf 168228903354419) (lf 9298122867041077215256) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948553) (lf 8781280757807751200776) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 108856349065236) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47832447000599) (lf 927833893154439208) (lf 47832447000599) (lf 47832447000599)) (node (lf 9150418326558640242840) (lf 7527055295275178770462) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798002144061472918) (lf 1125974681821003784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056889) (lf 7748380190965030502422) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280076) (lf 1080966176089964602) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516157) (lf 1071945231127920648) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 9002758782482003574796) (lf 8523603999) (lf 8523603999)) (node (lf 3195179) (lf 882790193923768346) (lf 3195179) (lf 3195179))) (node (node (lf 12416524455) (lf 6641539514444890226704) (lf 12416524455) (lf 12416524455)) (node (lf 119310502109321) (lf 882794047985975322) (lf 119310502109321) (lf 119310502109321)) (node (lf 1144046262788145326) (lf 1071934784022020110) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3375457) (lf 1126034055449444388) (lf 3375457) (lf 3375457)))) (node (node (node (lf 43433863553039) (lf 927831143637172248) (lf 9002902928456405270596) (lf 43433863553039)) (node (lf 134153036562613) (lf 9371657643955939688476) (lf 134153036562613) (lf 134153036562613)) (node (lf 1089990970819895442) (lf 74769609424904) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 69827243499579) (lf 108856349114388) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386419859607) (lf 963864889196724268) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 104466222637210) (lf 9297996769550045495326) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384921) (lf 5682236762817187397644) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 1071939182068645910) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550765582) (lf 1144026466477916236) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105533) (lf 88520081686540) (lf 2105533) (lf 2105533)) (node (lf 761889) (lf 1125976880844259340) (lf 761889) (lf 761889)) (node (lf 3522875) (lf 9076743924857162055706) (lf 3522875) (lf 3522875))) (node (node (lf 11879686285) (lf 7822230214356251344912) (lf 11879686285) (lf 11879686285)) (node (lf 1712333) (lf 134148203511841) (lf 1712333) (lf 1712333)) (node (lf 16577896691) (lf 1098956382188945422) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 7748515307749944885286) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p43018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa05ec1ad017905960d4816482d306a40b4419b834e066a0cbc1a7032d1b9e37090aa823b06ac08e41178356045a08cc1ab0231071e0d781c6839306bc0e441cb835e072a36cc6e30db119d63738674832b069c0ca4199834e066236bc6e30dad1b5637186d48da71b8c36946d18dc61b42356c6e50d5946b60d691baa24b06ac8d6511d865644723abc8130ead1e361b78585224a1e323c1c78306dd47ae1b7878f0f1947a60c08094a3cf10d41da51e58152024a117c217042a3f9a114c22906ea08ba8f1c3b707551ff622785850fca1ffc3fe915ea3c3031415651df8c12165a8eed0b30ed1476e25a83aca3b3145c23847d18f721ffc3e851d78a5a0fc28eac3ad0c7a1e6c404c7f31011208e3f98822a1cb43940e145cf8b9e0eb23f7c8070fdd474e35886848b9f1e6435888070fde173a8e8c68521e611c28e7c0c3030204028e6c0c30302052a8e5c4ad08e11e5e40f8796a39300c404a51c78d62173a8e2c18101311fb640f87eca38743ac0e147a9821e0f14396c7a90e59470600a823d00a646128a9c6e122a505ae2c7832702d546fe12880bca37b159436c475f8ebe07c28ddc46304b202fa39cc00902c90d960be873910721c0c39780a306ca057a8dcc4590b2517a637085e8a36f188c35651b5835205aa8d9c31b0d4146c62bf857701ba469c0bd91afa2ea1c8a408c00b102146b607882cf233d46ae27d856908a6164a8d4c59f0b4200e21fdc38d088a0fea384c5850e1205fa1e0c4ed071a0f028d3c4eb01ba042a8d2c1a1062e014c0b051a38dba14fc30b86a2a34309cc13b8e8aa33f13fc08c519d8ea207028cdc40500d91ea63c787a8a2e703342a09172a3332004385c7e90e15465e122844f01452d160d182c909ee042c8be8662961f151c18d86a302ba2c0641987378fd21cda55bc5ff0b2d2a865808ab7154204b453f4b01961e2c040928b44a32b16745ba474388520fc237ac6f50e8543d687a85ea961f049c0918b0ea32306848c8519389de068416480cd2323043c398815ca31f002c00351598636151c34f91590cbd4636239849ca3170b0c0d084f70196042a3acc7ff0eb145ce0d19172a313030c003478786de04343c3872790261c9a8c3c78706dd450e8a1836ea30b068c08780a723071c9c40987068eef20e43bb5181a23e057a8bfc2c90cbe043c8bec8170e571fa4395517b847217aa8bcc0f122054576308915c8e1345d43ef46f18de21c228bbc7f722eb20e439c5173821e1cc40b051718c7e45be3b48805903e20128b6c46d22d7432412f51698e9a459e3b6825ea2cb161433191210fc520461f0839e8ddf0dbc3c386ef1022198a398c731105a1c928b1c6f10ff91e9640a87ff0f491d7637a875ca2c316740eb515f848a113c2f5515d862a1a8a8adc31b0a8e198c3519159901e20ae416882a8f231f743c851578c06165a8aac6f50e59454e12185eaa2a30bbc865514f8602052a874c18102891d2600f87490def206c37b47518ea243a41d5514d851e1baa8a5c4cb076945260638006a28f1b8c2b78592a25f44b48974a8b849e079a543ca87061e0c2c5454a87950e0c6454f514589d21b7c15e833d0c6a448a8a1d1210f0d04de09b8006a2830c9c0b3c1a902cd1f9e2c287e7092144fe36d85350cfe44ee2c2913b0d7144f62c290fd227744543ef512386de448c3c34837906e20e4414513983520c841a48388a15b0e041b990aca26f18042cb47978f2e0eaa89ac501093d44ce22985630b260fa4898c50107452ebe5d78bad07111e163c2836ea25f072c0f3512d835e079a895c28f1ced44a6302864e94c31b6c36f8a60a24f0bbc13151258dea1faa862c1c505512c6636d86df16311c668628718a2471984890c6ef1021447e2c28731105a1f82884d10902b144760d4806902d11f9e3f087c7905a1f1a379c6f30fce161288dcfcb095a3f4a3d8c7e90f61446615b8637222f0dbc87e8783222b20e441b5113903e1c623b9c82d0ee52fc65f88bef07112dde178902296eb2ddc5ba8388a223093c19282028eeb204c3ba510f8c0a165a886c32504fd442e0d78596822b06ac08a4193834e064a884c73706de1bcc3c54c0b9812302c1c4510786920bfa882c47121b3436438c411b8356142408d51038356046a86ec4ad21ba0eaa380c8070e011af636d85570d791de641c8778a203199432950ff8db6156c35e50fd8db61af287dc82d0e6143e637090f78bd243d61b787fd0ffe1e22879c7bf1043201c41047cd90721f32878c7f70f6720e43d950ef8e9a1c763f9871ca1cb43941d4479d8fba1e723b0c7450e911bb63768760a1db1bb43a850eb8ea20eb4874c6ed0f3d1bae37581c2a1830a4486090d6a1cf0ea40df90e58f3a1f743a750e3a1b60eb2870c4ab21bf0eb486ec47121b71e5c86cc81f0f79435e1488262a1ab0034869c40507451c3640d870ca1a30a4425590caa19f0984864846e8f871f743e147c18fe61f02866c4030b6d432e238826321931f0c3ee876ea18f085c0e150c5903e1da2861c00d000d1d2e0e086eb8e961bac3b4826284bb0974860c1c3217f42c43b450bd84be1da4375874b03811d1640d8744a17709cc130476d8fe61db285cc0a9012d42de0e681bea16b07342d450b3903e1e5a3afc75f2163207c3a550af8426070a856c1af044942ae22582430bd1) (ReplayFast.packedGroup 6 0x1844780530b8496023c05e53098aca1a3c36a527786b249da983c3550da94c161d883b525e3158497853038ada49ca980c22103954bfe016811ca5fb15bc36b52778ade49da97dc2d901f14be62b1856909014bde2b286d4a5eb14ac90852f383c2071a978c4fb22714bbe190813b02cd4bb61e58388a5d70d4c07b856d03354ba62b885730bc14b9e127831f06091c5638a87c4a5cb12b486f52e38ada0652970c0e9075a1c843cf52df89f24b762b48388a5b71afc32752d9869a159c0a08196a5af0cac0b352d58bb2023c2ed52d38c8e0f42968c0c5099a181c23e52cf819613ac08552cd866a0adc3c252cb81da0462964c2c30c22197a963c23f0bd14b162b583550c9a1b52961c40307d94b0628582dd02394afe12c80c0a57b13ec28480fca577142c08c52b9801246d295bc4d507694ad61ee85aca56714ac1f75217881e485a958c5ed255e0d642ec52af8bda177290dc07300da094405f52098bda16ea14fc1df053e07228f9cefd090e3be21bfc37f23e546e61bf9208a3570dfc90d515d86fe457289cc37f237144ce1bf91aa9c930dfc899459386fe44e21c4c37f0b250c161bf838886070bbc1798e4885070c0c1b8830485030a0c1bc8280a55b002408892a2a533143c20883f0953f4a6458646ed824a2a7a374c6e90bd107c637681f0a277157c1a3913aa5570d1c35d52a9a22a1aea953ca6515aa049c56552a58b2a1a440a08692a54702a401b52a182be457c39ac6f10e694a7e16484f70cc24a762f4916310294a6e25a829923394a665a1812315694a5e89087dea52b05b41028098a5271ac48e852918a5a0fba947c40507d94a3625283aaa51746d40a1518183420c5c02c91808b0b1bd42c25287846e4a1a944c29123854a1e0be80a50de21cfa942c4290dc94a0e15681c8a503248c2e1891ca4ff03cc0cb527d90561f6a93dd0ab2332457a93cc14300ba024a374d163107d1b9620383ec870f1ee441f437f8dd21b941c3837f0b7216dc2038202a4ef175c36c527589fa169a939c357033149c601982d902392e8e5d08ba30b2549be304852f018e11fa936c35124d70b3c155526981320254933c24b018144661029118a4cb477412f526389fe0472930c82b0f09497e0f48260a4bb0a140e4525b80fe029292cc2110dd5495e1a682fea4ab14bc0639210a4a70a4c1315251853236d2927c31d05fd493629786969717065c04c4b8997162e241c4524b882e43c42f452498522097a923c4871ce9491616a92438a0a0462920c8090e9948fe07c84ff09ad48f670283bb18dd48ee8908662a47342cc8f15237895e0a64074523589560eaa919c45d234548c6252846ca45f12941d9522d8cb21892909c497242548ae0048006a4030f849005229801202f2913c35104554896004803a87a30b4433a42b3883e0f441d842af85660dcc157522385da435a910c2911921487e2d585a705b619d290ec3b7073d484e909847ea43714842c95219800a165a90bc00d073d485624b847d242700041d152118c121202907c1df038d48360ef829d0391482e1db839aa41305140d48592879f002c1e783a0a40f0f241d85205879a0e6a901c3cd0761480600583a0a3ff0a640e151fda22603a28fdc74106dd47e6890883c852f1d043be428b852e0a2c3c651f78f721f828fac3cd076547ce00683a109f2164a8f8c4fd0ce947be15591ed859e03ea8e0c46d076e46fe24183a0a37b07340e451bb873e0e8c1db848323670eac8d3d0db08d9464e241846ca2ff0604049517b8396071c0c39173859a0ab28aec2fb22b945b612f80cf08d9457617e8388a2b70cbc8da5159901e20ac34f513f895612bc7655119850a072a884c48b04ea45b2862c22123892d16357863886cb06841b24b0f868244623d4c4f50f5120e60d09108905b0cec89f481f889a470240dc6dd22b1204e36e915a900f1b7c8bf47ff89e245ca3f9c54123251fae0d08b0e8fd31b7c5a243c1888a0f023f2c1a3234d0fee29e83fa8fc71b748d947dd8dbe45723ecc6e122f51e3e16690c48cc71b7c33146618dbe198232ec6df0cb9196e36f865a82bf06840af415d834205720acc1a102b1056e0d0815a82c306840b046b98db61ae235dc6db0d751ad636d86b48d6f1b6c35b40a1834a028232fc6df0cbd1a7636e869c814f069405340a3834a028a2f3c6e10bcd179637085e48bd71b842f5410f8346043a084c1a30211042e0d1810a821b068c086469f8dba1a7a351c6dd0d451a6e36e869a8d431b74350477f8f1e1dfa3b2c78f0ec91e9e3f487d88f031fa43d347418fd21d023b8c7810ee11c863c087208e2b1e0438a471f8fba1c7a389c7dd0e251bf63ee86fc8f731ffc3dc47af8ffe1eba3b1c7ff0ec51f3e40987ce8f93204c3e447a390261e8a3eac82d0fa91eae41687aa8ef720b43bd47d390721f4a388c7f30e211bfe40386fe8df3207c37c4549903615222c2c7eb0b091f863f285848fbf1f8c2c247db8fc216123c5c7df0b0915263ed854886df1e2c1b747898f120dba0bcc19f02f105ee0cf817a82fb067c0be4177833e05da052c1a5014905fe0cf817ea2a7112c8a9473983521ce2371c6e3237946de37291b6a34706b48df519b801a466a8cfc1ab233d465e18a91a2a2bf06948cb50ab8dc2457a545c2d3151503060d680c0817706b405d40bf835a)) (q (ReplayFast.packedGroup 6 0xea203cc50f140e2e74028804f0b1e119c24184110002000c03c849f08d62adc5e2404f973a013c0d681a9233601442088a070a1e1644000822d00f3069c0d5807901f516465ce83e90746013e0288b9d07d2281c0d681a7070a0ddc287804f085e27c40258591138a06bc11380928b23143c5038b9d07d201444f88591082200040d381ab21be129425680fb162d16460218c18809f01441d28b9d07d2163c0d681a90b222d9c036800907ce013c5e083bb162527c62088383035a06a41be838506ee437c25284ad13e201b45ba859d170527c61d2858f034e16440d5800101f62db45e6800907ce2d3c1dd804e88d70eb486d846a938b010402189c523122f6a4e2c051173a1044503850f045b437c2568bc880f3129486f405180a22d9c5a48b8680a306b40d4919b00a22d2452c4051835a06a48cd858f0b1616440288b89174501465ce8051008e01e42138c1c80f3011c60a8b9d07d206a40d6806d0002466c503838506ee143c1158047008a06bc0d381a9039601e4170814317b501e61428383034e0ddc0d590cb04c612943b780fb0f860ab42378ab7174e12245c84051973a0fa41c1837d070a0ddc028931b00f22e640238c0a80f32e741f4931b084e281c5b3838506ee08b4233858f070606b40d4919b00da00240f3849d149629440d681ab00f22e545f78b53042e12245888a4d002627ea03cc1ad00f227144f989fb03a2085c5a649c588ce06b44e28489042e2d640e889f080f3119c0d38079138a122410b807716b2074455c4079834e01e40e88ac1162216745414079834e2d3403c807715c1292e61b859d17f901465ce83e9140e2e1c60784670b1e0e0c0d681a90b220e140d5804b233601b4618800903ce2fd45dc849d16b60f9c0e8848900a227cc00a8a4a94b329646184bd78d7e17625c3cc1d00862e1a027c04f00a12f265b6804317912e763728b9c97a312bc8654b9d835a069c04a8b6796ce00fc0238b7c96cf2d9c0218b9c978b12ac2568bd09783163c2c585911746011c60c4bb58b3216746004ba79876166c5f74b91890e2f025c4c59d17292d76256828f22112d46256828f21952a8e0e685ac940706b40d38094809f06b40d4804f140601345514b49835a069c214809494b316745fa4a0794b2281c5a4804900862d441c1837d070a0ddc5c4852d16e12d462c781ad035216448cd840700da4c6c00483e700a22d445ef852d18692d465a8852d187e0eec5ae4b5197c60eec5a84b49984214b45ed804116fa06b40d4919b183216745f34a59808a011c5ed852d1841281e5d38b9d0a5a01245c849fd84e209824e9c6650c4d1cbe0ae817b22ea1cba4e2c58f0b1616445d18489174d01460d681a7035206ac00089fd00a2274c4e289e314b203345028a07169205145048125164b2c945ef4a07835a069c4f181ab138a03ec50380dd175f2f142ce8bcc94bb1c9c8c34a5b8abe0d1c0be4a5993fa29465da837d07060e141bb8a5080a327f41c1837d070a0ddc0288bb514a316745d7412186361a7a028c9fd0002163c2c581ad034e06a42c881ab00a2287c51c80770242296452e8ba317be294404a8bcd0a5a10a461a8c3109b212b452d4a598356069c0288a390352287c4fe8121000216745eb8145181a2964244852d17f130360d381a9028a163c296849c96ff057c39a80a2964b16745eb4b178b3a2f12589c59d16a529460d581a9143e0e0c0d3837d01f62d2452c80d104fa2942541c58f0b1606b40d38591040a01ec5bf4a5d8356069c51c81a9143e051452e812517bd014600081ab034e2c944fe8b1700122d640828bcd01f2004c541858f0b160e0c0d6837d0b220144614827d04e22b9c5898077038a2dfe0498ba2964b000458b80090b3a2a0a03cc1ad034e081403c809316992a3633285ac95070e0c0d681a703520e140d58b53020a004c5e280f9164a29b454181e7038a024c6068a8c964b06ac0d38b53020a2f1407c8013070606b41c280cb16fe2c4c57381e7038a024c5928c0d80f62e525bfc38306fa09f25bcc41101292d262c7918c962f27f45c1838306fa0e141bb9194949307140f349fd80020e0c0d681a703520e140d5800b001a2da45a489fd13a629b450f810500262db454180f903ce07140498b79151927f6005800d169227f40e68a4893fb002c0068b4916d200041c181ad034e0df41c281ab162e04140658b6d01f209f44fe8ae71626079c0e28093164a2de603d8b66962f00345bc4a49801a292458b8b7996d20ddc1c2838306fa2dd40d5827d16fe09c45284b1796d20e0c0d6837d0196004c13e89fc94932da41c1837d03562922028c38303520df41c28377035601440068b7503ce2da45a48b7903a22a0c524ca49019609f458940518002163c1c181a703520e140d58c0d16b22fbc0f38bb503a22a0c55e8a49024204140668bdf179a2c5c0a2918d01f5013e0d681a9009e01444e9530b88ae4c2a997c2d305960722996c325065216f2995c3d707614ca601d803509f611841c45183848a113c2f444e1859213dc086918301491376270858709b94c9e27d84d6a64b112429e87dea6470b2432f53218ae6066a98fc50109f20eca98ec3550ad6193436c51b7865246da98dc42907d94c664158754a62f1a943495315885e0fb2989c2a303954c46256846ca61f0d6c2b98198a61b) (q (ReplayFast.packedGroup 6 0x51c1c28a51114e30ec550855f15320ce404f8ab30356289416484f7035a275436f860d033a0b9c11e824502aa2a241e88a9f0b661a74553882b0892150c3ed42e78dbe06743774279834e06a40a3838514a2054c4538c3b15422a6453b8339013e2acc0d58a25059213dc36f860d033a0b9c5dc86ef02ab06a40d689d51532051c11e8245151216c41e84153870a29440a3858b034e06a41bb8153024e04b444781550cfe2ff45504155828e054c09381a7035606a40968a13013e29ec16484f70dbe06b44e5838514a218342c5819d06ee055453784490a6e198c40a881722c61bcc855855114f22a842f686d682ab069c0d581a9142629ec16484f70c1a198c0d481ad034e272c40788151056458c2478a7d0b5e42ac53c4153813e0e143068147035a06a45858a9d09ee0b240a989d102aa09e454a8663101e2054415916321562a6c2d786ed091f14e434d4279834e06a45358553035a274458582c909ee1b7c0ce84490a6e45920aac1a70352054c5358553035a27440a38b0b013e2a7416484f70dbe0e14306819d0a26055454a844922c905560a38513034e06a40a98a6b0aa606b44e88b0b013e2a7427b86df070a18340ce8155101e205c41586f3089e2a6c2d785b30dda2a1c3514155828e2c2c04f8a9d059213dc5e6838482a7051c585809f153a0b2427b86df035a069c0ce81250a7627840a986ed02aa145413c8af50b5e1ff457d4279889201543ed87ab07f105560d381ad13c20e14528860d028e06a4331881522c642ac57d85af0b6201c457a92a700ae2e3a0a9c1471616027c54e82c909ee0e143068812813f0e145288147034e06a40a98155161609e409288bb18762a8404f8ba7091e2bdc0668bc2891f069c3108ae501962f0a04fc1a70352051c528815504f2049445d8c3b1542154436d81ad13c214ec585860d033a187430f8af715ca13c406682c1013d09e60a381551616294430681ad034e06740d4889b13a229ac61d855315421b6c13c861d0c3e2a5c547853509e20b04067809f9786145c2478bf90f961f1c5b491550fb6027c0874279834e06a453583470aa606b44e88b0b03561bb45d385390d3620a4418911522c61ae435d862f0b8242ac54d85a10b3e2d84540415594a218340a381ad034e06a40d58127025a272c4478a1318762a8433f85510676055453e830f0d3a20a4418911522c61ae435d862f0b8242ac53c85a10b3e2d845314155834e06ac0d48a130c3a187c5398a69019e2f0a0a9c38514a2051c2c581ad034e06a41bb8153148205541e886e116821b54550833b150a275412290ab04f2200c3fc882b14120c3c184878515692a163708147148218340d681a7033a048c18689eb048a42ac40187f923d620ac1608aef0c3e2a7c58686a2941318340ce81a90d3a47ac55a82c10f0b187c5484279834e06a40a38a51114e30ec5508a7706722904306819d05ce2ee4178861d0c3e2aac54882c1019e1e143b9827882ab054c1c28a510cca05521e8c1a703522ac40918b0882ab069c0d481470b160ddc36a8aa1148206b40d585ed0b42167c01e815516be004c00c8a0882ab069c0d48a8502462b120a9c38514a2051c0d381a912ba30ec5508153167e19945b14153834e2be40d48147070a29444ae8c3b1542157c36d83d1035a28040d58a5715320674122844f21562004401870b02a62c542d28b37002a13d405381550de5054e00982c5014e054c8f54b63835a28040d58a570bda16842cf8b1516c300f40098b5f96c62d843588b5e9877162c1bb8bfd956e1b525a0c66507092ace0a38ab316812a7e0a381a703522a7a559c1a703522aca5f8c2ed052224f21c2c38306fa0e141bb8bfd0b3616645a68bf097fb30042ce8b4d18751dfe3bf8834828f069c0d4814717fa2f6a61bc603242530862f685da983b10bc1f84c158c66470a607c2450bd13036580815e98171ac431f4bfd8086069c0d4814716e22fe620383ee8e6b1cd40534bf58cca169a5f7d1a707592cc625592888f1b0b2427b912282eb20ac35041738dd21aea0b8c55f255505468ac8662829b053422782450f1a0dbc0a881550e161cac8af816f02150536122817502e605c41b7870b0e5605321e8c95d034e2be40d48347067e2a84598858f0b160ddc3228b6707a12f3630686628fbf1f7c57ec7cf096d2a760d381a915fa049454e46ed834e06a43764b0b834e06a40d58a1d024a28da0a6d15f029a042a559cab302462c2a586c1230a8e2c32520c1a7035206ac520812314492f1637887889773069c0d4867f0cf62a7a5d3c1a7035219e4376c6ed15fd2e8e202800d251e0fbc724839e973307840e4803b0b5a0b3c95d4b95a63e0e225c8cb911cca12247df4b91890e122c72e4a6d834206940cf89cb005e29b25c4c1a3033e12b40724b878a0a04725bac2150b992db6616827318052d9e89b86d496b703dc2b6819696b302f491280be96a701a48da4b4f89320e225a6c40307dd2c5e1d9845307692c4e192827c96230cb412382029507181434b4a5987de11441f84a518c021a9434a4a4d800243a2525c5730da9281e20283ea93f70f2c1d049f188a2182490892df08fd271624983a08b231224237422d88de43cc3414079a58601462b183ee809f281c233858f0a1e2e7420883e900a2013c241807908de1ef4859849d243a) (ReplayFast.packedGroup 6 0x48da9d4c49d27293aae00092ce9cab3aac0638e54a74f3a9c0638e50a6c34d8432753a59e7a030c76953a385de32e29d0c4af2246494a9cfcf2f01863b1276aced501863cfa9cec5ff27294e6e87e939982fe4e5e37a8842a72b19943144aef969210a4577931aa727199432753919b5e030c6e040f581ea07229c7c49d0c514e361eb8b989e9b0bbc7a6538b894a302a9c4c42926554e1e14c81c0a70b0d54154535f8ca6193c9af83b4975b2eb459f8e62a7073afc1478f4aa7030bb41788fa8a6ff09d47e4537d86b2175c97e534fa69e3b429bdc2991d254de613a825e8f4b19843d283c49d031234740537786f204629bacb3f084e2e729b9c43308420e229b8c53117f14dbe267843107694db629883eea6d745cc292918ca6d31b5c328517387e245cc1f743d587aa0eca9b3c35104494d665a49358a18f0a3c863536585e2410a9b1c2130dd54d86329935f86aa4bf29aec29318154d6e1e984c107654d6698d842907622bbc1da5357891611ba9aac34d032d4d4e77c80c31ebd4d469a880c7018a3aca9a8cf3701863b329a7c0c31e754d3676480c31e654d2e06380c31e0d4d260618f70a68f3bac0629032a68b3dbc0628eba8f5b0f1c3d187aca68747f413153418342068c069533f829e4cf68be810ca677031c7305339a242053a99bc043009234d299ac571032d4cce93890db26214cc63868766a64b09544ea52fb89124bea3d3c7a7106545568aa8834a64709c4691532183aa4c263ae8802a60b09cc1388e82a5f7121c74152ed896a0a4c97052df8a620fc296ec2cb04f94b6e81d8f7505da417a969d0c908e147f68fe8768a59f02a401a52cd815201aa965ce2f0186390a95fc79f0f8a2c5295dd2bb1e611ffe18687fea577030c76352ab87760ea2953c7bd2196444c09480e8a2e30a4c8b8525d83c24972951c27501ad209e3b88826a533092c1824ca3994601246655289895a0eb2871c4ad21c64c42941c357032d49c625683aaa44b12ac1d6521d822a04642848038a42713e424e51a782ce01aa8cac4cb07654636200838908320fb28c3c3f1230315842995173884a10028b2c4f9094545661f685630a6544ee18e827ea247432423641db86ea0e040ed9282a1eb0f8c01c50f386460bfa874c349060910062008388a1570eec1d54e25839645cc0e34ab583c20722553caa715693696190816698771a3419186ac981f0fc452c92dc97fb0a7497d81c8974f0d2c0e54b298b1a128a571c3570bc1293e5948ae301ba293a529cba715da036c5294bc39b6a36cc1768dac97730b3c08c4ba781c2037c51a4b8f80da0cac0374b69894611f25b1c35703352d8612580be96872d0c6d482711c192d7e1e983b296b70d6436b4b538dea20620ffc20103fe0c125a1c27304ee36825a0c1e100752cfe21383f1260a0fb259ec2131bf52cee1e984c307652cde2b285d89657106c20083ec964312fc23e4b15875a4a642384b0f8a564acc4f883f0961b0f5c1d94b0b89aa0eca584c6690c9d2c16178851721952bee1398af985e2145c8674aefa5e20fc255acda5091a3892559c52b17f12ac612682249557161c2994aa7890e12246d44aa18db62c3a0a3c1a3028d09e60d282788f1b068c3c64a9f833e44ea54ec54523011ea60d187a8905b1544416448f866a123a173c2b905cd2a6e0d2932495330c2496643c987924bb240fc4f5103d201e0d188068ffb11443fe4777848a1dda1e8c23907a101e62018078952f00248c44a9585824b3a548c00925451fae36e87ea829f13dc0a741218a8e04824e2c3dd13892a3e27b932295130b3c9654a878c0a4b6a3f1c5470fc51e3e1a8878e950b0d4c5ad4a8186562d4a525c35b149529ae1ad932094d313f49694a5788c64afa520c2dd257528261a793089403142493849d588ae02f2453c5ed0b511ff6229839e8f9300041d047c78826085c8e1478786ea0e0415447858a7a0fe23bbc44f014646646074763896a0eaa377c2a703951bb627986608a2b091c1124513847217a2247c309056e1e221e8c5c70bd10e4e1248351038a08921c2c38106f609f2173c34509d6037c31b81bb0537043414d87770e4507ee1fe8157873e055622983ec82a7159436b414f859219820a6c7270219051e27b82c90f0d027e0a381ad034e06740d481ab070a1834528809f02a62acc36f815503f6257457c8a57140230ec27b8aa10abe053418b831302ae053c18d8b2116562d0c31185b5167a2cec1c993250f9212420a6c153034e07ec57c81a9028e0e14528895d18762a841a3809f156606ac52b82c909ee06b450086df0c1a06740a68b21047a1bba0a6c15303f606740a381a715f206b450081550356295c04f8ab30dbe0b240d4838514a2257461d8aa1068e13dc0a68b3f0abe18342d885b3153e2cec2a386a3089249f20fdc155013e054c55983850c1a051c52084f7059207ec4098a9e83f7051c0a9819d013e2acc0aa830d14820b240d681a7024627ac0d4838514a2231c61d8aa106760b9c1e886df0b5e16c458292a700e2015411e8b8f0f120bcc3b181fa85cf1b7c13cc245089e43d20aac09f02a62acc36f838514a218340a381ad034e06740d481ab114e2a644ea8a2514ee13dc1648c3b1542157c0aa830b061e0c245448ab5152216d43118aa7155648ec992415584f2069c0d4815314ee)))) (q (q (ReplayFast.packedGroup 6 0x9ec3b9880f0cc613cc27793329dab4eec76a8269000a166489b9064a13b4ef41344ed58b3a09a406c93bb000a119c76a8489019214c42cc93bd213a12bc14993a108da0b843de88050c7e1abc34b86011f91427689b909c9dab4eec72f4b9983c216b257cc6a50c4d1ed6256829305d604bc09591fd24a50bae25692a708e109a613482eb0f6a167476a47b585d61ed42ce8fb68f6b1ed492e848926660eec1db8af901b20bac000859d17314976175859d1cd1484e2878c1ca15718f41db86590b592e667cc8b9919711ed617593bb0b3a3f32175c26905d61ed42ce92ba9d5706840d180d48f6b4e7c90982ef05d61ed424482690b3a166492e80c3274a4d3c79684ab08da1ef43e290b30ee242ac7558262a74b0bbc891934f800a4d3c55b8f3ca4bb1ed4175921305de4e7c244826924b9448e255912321ad49762cc859d000a4d3c55b93a5095611b43de87c521661dc485590d704c6322c92e93e6a73f4eec13482eb0b3a4b2e79a80c31d95484e17582690b3a4e7a755d25d193d2e2627c865295f3122498887c50ee21ef48589113216612b4000828f0756070c0e080e704be03a487183b70776081404281cd020609c40b684110076026463442a5854a08740e54585a43a3aaa2a4cab71f950ee60cf81a301c50bae3da848905d616741dc85490086438c20886e51a8915261dc87b50912167417580d90a924ccc1db83bb000232b45cc8f8a8a930ee43da848926221ef485891130f8a1674175800521c610442cc902b156e3ed457c923723fe4a546eb43b98b3a0bac9dd8fac85d703643da848904d200042ce859927ae12b49888afb21c64ccc3de87bb0ede202c21f83b7071e0ee41dd911317120bac2a482ef04c60a3c2c293ab1f2d161600280012596001455b8f948a9303649fe921328263fb2175c293274218fc12f80e701d20bac36d86b30cfe19ec065808302fa15242c2541380024eaa909c005156e00049098feaa7fb10443a7828f038603a4102808502da02646ea53d78b3216743da8489277600147cf82ef27423f2c55b8fc8a7572e6465b52cb956e484e5cc8cb48f6b09a42ce92cb0b3a396c3da8afb0ede16642ce941305de494c7338005156e399257dc79d0f8649c41c8931095f31c8487693aa8f6f07342d547b5a776167472f446b885e4aba134c04904d216747d4426980924f5c02493fd0b3a0bc4a04851708ce0e2c57d860d282612242c88af9045a1ef43df87bb0f8a0994134826d216620843868771008a1a1413186af242612ac35890ab0d6611ac1d5843f077210543da87b710561c9c351810d0a8e0352909c2850d323e9c2ff8657242618aaa09c59d1cb14f0e255929293a717fc4e94afba2de4f0c57d8e82a7fb047c23393fca823063c04a540f8bfe1994312540d809240faa05cfcb227e0a4c5824bd185262f42a04d3bb0b3a501e0248f9ea80b3cbc02186e51a61500e0248ef4a777119c9dd54018d4a16da9ffc5991e754ff606c80c8a7f716642ce8fb2a7b7166474853bb820e4eec9ebc59d1f354eee083859d008e4d646eb522384aa02fa600c56b0da1209e4138684975b1a949dd41078b3a041c7d093590f23011c6ee439580923e82083cbad09121e44600839501b2032408f81070b3a488a083c28f095e11b43de87c5222642c44028771246e039c8ff81c10c7e4924929819f0672041c04082350db6296c13691faa4470e547d385991fba4fa47f0936326ea3f621cac59d27f64f6c2cc83950ede488c86b82f127ad4f6e9cf80050b2e16649a786011daa0bbc86b877127b54fee7d3804927494fd625793f4a7f30b3415553f786b61b629fac71f0f8648dc0958470a7e71b949f7c0411a854f5e0028fa9226e3e929e8c5991f294eee31593bb0c4d4e3601f8d30a21316649a7479198021e445d6938d27da12242ce8f97052612bc884846d1f2a1f149f4877127ae3e629c6c4890b3a4e345f38fa7052612bc884846d1f4a1ef49f488051f52302c59f8fa2a71b167424480d900024fbc14984af08da1ef43e291130ee2494c17793d1271a4f5465c53d1852612bc244846d0f8a011c3b8825f27d24d649e853f18b323f729f7c59d008e4d646f153ed8b3a3e229f5c59d1f2d45be2cc8fa4975b1e44600859d1cce396414984af175a398c9f593e91cd20bbc605916f24a52eb62e08baca7d71664732539180923e223c8d3910b3a01249ac80451ba90e5624487910f860e529c8c59d273e16749ac804727214fa60029136a7cf3b0c0618f2ca7cb07cc2dd53e38d4a18aa9f0d2e3032a10941da53df838607bc1314d138086344a9eec045009238029edc4890f271f143c983958b2211b428784a507de0ecc1f983b707294f6610292aea7af0bbc92953d5820a039a9e9c2e114a14f2677a80471b7d30060028ab70b3a1664600935b27914ea62ff93a88e331c6412f53d184e209d46f053cf8b32378238ac71508d94f36998825ea7970b648814649886a479c2f686490bb14f269e383b1076a0fb42679138a78f10642128388a6c70a3c9b15193894a464a9b1c2ef26c54f163e684b895f7121c57d53c384e2122457c53c19b52011c74153bf84ea2be29dec005221d4eee281849ca77310a495b53b7a286197a9dac56b0dad4ece15380c8a7633b5c1498feca75f1dc492453ad85264e0a9d5d1ff0102) (q (ReplayFast.packedGroup 6 0x3f8c90384d72826302400183d917ea0e7a7f1d419035e3f8c76b9413092e3fa473594250a1e120c23787c50ee2097c14287bb0e1a035c0818595000a03f488093b098133b5c2419419284a143ca0981af18123f8c2ca800522d648b42b28567282e3f9424b8e6b1fd211bc3dd87c50e1a1dc406b825f02060a1407d8657276148b676b9413035e3024a198f88a2d713e42b083889daf50940d78c09286a3b5c2b08389035e3e240019437035e3e241ec94149fdf50a43124feda8120e8276bd435035e30248b58ed71fce2c5c1c44ed7a45a45ac0d78fe3000a165423e8fe9286a5064a12850f2826302476b934f1fda12ac23887bd0f8a20143b8826104be0a147f78100a69f1994a07864f0d0e0e2420d93609daf48b420881af000a165423e8fe9284a143c9728ed6a45b06bc002859508fa3fa4a09922d269e4ec2916c1af22d600142ca847d1fd250d4a12850f1812000c916943f22720e8ca1e543f835e00142ca847d1fd25094287922d00060e84a1ecfe50b2239aa916c1af000a16541da8fe70f7a2014a0c8fe30f8a1dc4130825f050a04047f7910128253fbe0d780050b2a11f47f4942528263fb42558fef0d5e292c31c868724593fbea0c893105c2504c2ca81af134218cc4ce861f133e1a4c33d8feea2d706bc7f180050b2a11f47f49419284a143c2b18567076a3f9ca1e8fed276212ac8b58100a87b50942b285952726504a8b5c471050a45aaa1dc453287311542d3543787425052a1ad4130b2a00140d794350c4a18a4194827d05960b54a1c8fe9286e194c07e93b0a86f1654a0994350c521894194943704f950e62ca9413286a18a4312832904fa001423e943789f64fd2a1ad4130b2a00140d784fd0cce19c423e93b11fd12be62ca8af8a8672d3ca0a543188b611642d3542f8222044ca16c5ad2857169c12b912ca8530ca413e46718ce2142c07e80fb284f0d4c1554bf588b62fd2a0cc1af1fc650647c45425835e3e242ce8b4d1fc94b7618e92dca84729648a383f0a843189c329941f864e4b729d8c1af1dae3f8c7f682af276212bc4a3541d85060c041a68144a7db4fb47f2541b863a09f2a0cc2711cd5505e0d793eca82b16747f25413835e3e242cd8feaa81b4bc489983f0a81715ac34b540987464bc423f540580060e8400281af0a0a140c95a80fd0b4e095c9fec2cd03cd4fd616982d70b594f7e494892d074e24c2909c3a11d0313e41c44b3f8286159c0a44b05880a0e7a57dd035042e3f923c9c211042a40423acc4871d0118f61088217205115261778ca6884f16742138afb0eb1109e2ce8b3f00060a3c0958793084e3cd431e85991f92152489b84af1f9a011c8a892131bb518f61478fc726c6084c2cc8fcd0dd618f47e447938b3a1e4c9ba8f9e8f2716747cf8e5909124d645828792a1bb00fc6a14be9a35e05f259fc1b9167e2bec2ce875895f70a3c57d874f0ede4f7a3acc4ad051e04ac13492bf0e4243b43b880e701d20ee40e181c104be098c162816d068608d4170830917d23cbc3c4814b0eb2143c0eb83bb21b92c168768b049543155c55042798dc209e254fc6db153d49e60009278a75706bc887534b835e2ada9a2d34b26890f4622083d0a42b180c90a4b3f8b3a2cfc9d58427851e04ac9ac93f5084e4f6437582ef008e501496f8de4a7eb011c0218dc11bbe34049b1840726da37929d5c12b0b3a3cd459f93bd2756101c5f3c0431a912cfe2ce8f9f025609a414780d91e5e2f9c59f80071f464d646ea8229042e2434157803f26b6350c8b9d18d0a4e45ca9f3c0471bb54f860238f88a7bb0abc48653db8a1e052a9decddb2777011c7cf53ab87da4db42178fcd26c63f1a9a7c595269d4e9629383f0a73f16747cf523785de403a8a6c2112299442618f82fea18f1a943484b059baa431c7d147b5884e0ed2175c3d70b5904ae2ce82eb025601243da8fa6825704ac17593db22124d6458293dca21304ac9ed93d305d616749d242eb8b32167409581af156e0baa095c59d221204ac9c85109a7c216642ce93ab246e44249de939f226d48de9dd923727c701247f353aba75650329f0c59d27b6501c55b939f823e03649ac93e100924e7a9edc5990b3a0baa9a1d3d31f910bae0248fa4825712b414782eb025e04ac9a14b05895e0a4c582804527a64d640248e02a7af4cac58683d703c215a42d684fd09b54f4e0d79136a77b48dc2578293160a01247f75237895e4fd43b79253246e04bc882510981b20abc88480491fd94426024828f023e03648849053226e4d649f08e0102de22e2884c049051e2c1402284a5221238029ddc049208148de0949236a757011402493591bfd4e9606c940b1f994e7e5f38b3f04523e8c7c48dd502de085c45a53958ad2195a9c2c1af000d4d3e33293950ca6193c1659384a21310a41da509d8d4a16f231ec53127a509a6134909d0c7a00142ce913722114aee2f685a6a54f0f94956525d8b3640aa5d6c601175947f62878590a13b0124a0482690b3a4274244800523fa10449f951fda21e2fbc2558fa6a13b167413480050b3244dc7324ed58c024f8a31eced50c7a122406c826908ce427231ec2690c7a001489b93da8c7b3b5406c826908ce18f4244909d8192438c3b9c41125bd18f676a84ad0b3242742ce8afb1cce1dbc405829324a618f412f82c30612) (ReplayFast.packedGroup 6 0xcbc1938a37148a28d40f48a3313ce28bc0d88bab027227645f58c0504ea29445ff49e7a3121e3a4f1c32b0405276e0cf81a3034a26e40128a2f004e28e40058001033a004456492b906420c9c51b814b146a07a40d88a331756276c9858a431476118c4f18a3d22d628fc1d789e5874e2fca4f1c4890a5a2fda4f0c1a5033e068c1ce89b9287a0dec128824b146228cc0f48a372572291c0cf81a3073a21b409b49dd849e080a4edc36d06d2454c98481d68eeb0d4494c439d873a456c3ba8023073a276c4ee82cf033e141408c91b501d60cac57545bf817a30e422e85be93bb27744ed8775005e008c1ce8a4707424494167819f236a0dc4195832111662b4c56b8ad1159604e48838ad5176611a433e8bad1891277e128820293bb0b3ca2749db859e513c3ba802f005a008c1ce9125059e291ca1e819f0022277c19089dd15ce2bb457281e915b24c2c57483af13b5277e1ce91b493bb067c19089dd119a2b1c57f813903622eac5f5827505de2ffc5288c0493bb0c840cf89dd157606c40218b7293bb0c841b8811f0afe0db41b4836706c607a44ec86a1105220bc3bc875705ee27740d88bab180a074c13a81b917fe0aac30086270c8a1a4a4eec19f157a2ae4561930b075e2afc4edc3a7170a07e45f949d9833e0bbc33e8beb036222c409c8ac48eeb0e7489282cf148e50f40d2819f13d246d41958321065e0c9c4ed89e113be1dd4282811913ba002c014849d13b249540d88c0505de2faa4eec19f034a21248c447a783a64c643504775833e06944ef89ed1092047c2bf836713ce185c4ee813913d619f43ba87a70d3d04e609c800693bb067c0d289df13da279c30b800b00522b244ec81b117562ffc2448bf70c0618aa3bac57f0af619f4234851a873b291c167912513c62794004943d034a067c1ce8849231204dc90e89e10f1e07a44ee439d948e0b3c89289e313ca058c0ce80a9005e02d40318593060a0d440cf943d15ba1dd400482cf073a2b04282811901d62a5c56d81e911690e76241838d073a011c5cf49e5801206940cf89db11662b4c0178063152e45240038acd159e04e49218ad515a20e745df49e3948e002489282cf034a067c034806113ca21244f48a970232142428289e3073a45244f3838d179630cc25683b3185d291e52381a3034a067c0b28009015226e40498ae1059e03ac3c7921c95c306940cf944a95bf22f40034add95e607a456e4ac9970207e45f64ac195ee07a4570477595be07a457a427b905e1dd413d4a47948e2eec016802325ae50f45608ac9160f0dc40b34aeb9166001a56dc8bb000d2b2610281eb059e067c459800701d6310a560cbbb02ca018c05a8a47005e008c96b82cf033e059c1b8832f064e2b044598ac9000e0894075924315a20e748d391e117652b065dd8165148e008c05a8167065e0dc4167859300c600bc016943d033e2b040f68ada95830b3c11281af158214145ea4ac1a24a0ecc0cf839d234e47845d98b0715824e1407593b3180606c45754c0397ee44fc60151e1835e44941679107270a11dc2cb51a78c5a29040759384a20f11ec23c860723c12eee0b281a5033e002496b89db148e0b3ca1e91a71b4a0dc41bd89e103d227741c9822517764e125ead44d0231291e0d181a5033e26e4523832b00c205a2523c1a5033e068c4dc943d0b060db41b483630af606740088a31220e28dc0f48a3307260d44125822b044a28bc2e081b928aa0c141938a350362074c3ab8bd5107a1fec17986bb258e291c2e98a42a8ab067c0d18a31287a0b2c51a81b117aa0bb45f5545386420bfa997c061234507f6a1e81a3033e07f40f48a328ecb018c0b441fda87a1d940d2819f034626e4125930b009607f23b2c1a5033e068c4dc845706e20dec1958321065e02f45188a3700c607a4519822b0baa16fa0fec58306da0d9c0d1819d033e0e4c1a8822b044a175451783050b824cbc5218a35258e06c4401876503f948a605480b5245151461a981350ace065c39c9448a7db00d41669440a4530d4c0c9819901e616249148006a47748ec4174c43838e0aa261cc46327d92efe1c6846918652eee075921c97672ecc6198bbb091a310a5d9cbbf1766122c61c4bbf890e12245df544f864e09f2a26c0eb000d512e4248006a89303cc003544186560c141279440a88f166c611544588120e7aa21c133220f0c84883544184a200d2a1fcc170b3a2f928dfd1bf262150f6a1e8c13176209c45f2543d98260a145d881a303424f369e680d281c7444c0715437834606840d2819f1426008c4e54a53859e294aa1ac1a3034228945158679145945e61679178a8670d0c0be50e9859643a2a14c213037d4efe24593be8d0b471c3588684843f087c9895425854e0722529c4ff22f1293e5298a4ea83315941c4511b8172078c1f1803c972b446c7694823972a10e23f8cf4702de3b82342c68510461fc2882d10501d12aae555849ea48f491c7ff9003091639ba923d419248e39c2a0cc48d0912404a26dc4dd09b613ec1d8533581264cd404b54178612503aa09c6351da5503e15f8782a81315c40468194a7db096405e53b18c0611fa9a7c351049a0c1206bc10501ad48b6261811d01f1481e2dd85b71fc70cb43564ed78c06125c23e4c0989f2303a5fac1af27da30242c685891dae504c00184970ffa))) (q (ReplayFast.packedGroup 6 0x1d6c53a878103270e9c1e2413781d60d4416782a881e70684015819f015e06944e5802d111e50dc079862f038e001c07582ae82630e9c20b40f3826e20bc0cf81a100560044a1e80af286e29b40d289cb005a298c0798a79111e0b3c2c185810afe0da41b3800701d6490c5398131078e0e345378a4114f616bc53e860f0d4504c60758781102e04c209bc19f034200ac00880af286e06944e5802d14c61d5c0d0819f111e0db41b4800701d6075409b81b90c5e0aba09bd1210342067c2c08369026319845208a7a81e706840cf8a670b0616041b6836901e607540eb82130bd220043c0859d078d03ce44787570ff60f443738a710b82171453f83550ade1b5c88786d8801302bc015943d0b060db40d081a5033e00440048131139629b40168c3914c629e40798a7113aa4c2c1288a6714ca04dc0b9c7570ff617aa09bc36d06d207540eb821103f22d92079c1a5033e06844e585830b020db41b480f314fe0d5409b83d10dce299c2e0824b045504de1aa82cf1002200c3c0875d078a07541d381b914ea03c432682b081e7160c2c0836d06d2170c2f4880110061e043ae9161078d02d62c1836d06c615ec2e18172801302bc079800906a603b42b8819a80130684015819f015e06944e5802d016a02dc0178a6d01e60024a1e8011026e06e49b38a670422084c5d481398bda16aa09bc1a1033e298c44785830b0215fc1b683690af607543a9875b0eae1f4c3c087fb078e0f141d281370872158c0038a7704d2012428c41378342067c53185c10dce17b453c40f3826e06840cf802b015e03cc8928a74826f12941da80af005606840cf813114da29c41d38ba5008e50f2098c0af01e70d4c07689e1033502be015943d034606840d2819f142626dc1a980af0262066c53585890ace15c409b80f3142e01941f540f3834600ac0d0819f142602bc1a98131032650f40798a6b033616242b88137034a26dc05a8567144a28b41b6836906c615ec09c8a19044a08ac0dc93850b8204f450e867f0d7620f43ab83930022075450a413981e6068c0d0886b033e284c0f48a1d027a001a09bc1a10346288451681a5136e30e405e91a3144e092c50b85c30bbe2e340fc8bfa826300ac05781a10346067c50980f310d65122079c1a1034606944db8009004a009c61c85aa815f06840d1802b10d606944db819f142650f40468a21015e03cc07b8181000e288c0138a1f075e0e9c0248be0815f06840d1802b015e285c0d289b7033e284c0458a1903d650f2057c1a10346069401589b7015202bc1bc8138815f06840d1802b033e284c1a981a5136e02bc0ce8305064a286c18f8a1d065a28ac045886b0b0215fc1b383630af60ab4621862f004a001c0988197027e289433e86a1105220bc88a91210d724b245168645145104c60d081a3033e284c0d289b7011a28840458a190ace15cc5418a2d286a17842e48c4a805704dc0fe802b02620592015d41f005604dc2bf836d06d20d9c0d181a50022276439c81b9035e27ac190832f0f4e16fc4e089bd138626ec4e481b128a2074c4e387550cfa05d22dfc7a70b7e27ac1908379026e0d4c0458c43030227ba3d3c9eb06421ce44ec802b287a068c0d281c50f4d16fe4f5832f06420dec4ec8739035e06e4015943d034606942df83930f4f26fc01289e48b7f04dc01581fd0afe0db41b483670346069400894510b7e27044de89c3138e26ec4e481b10cfa1e9a4f5c1fd23691ce60fe813706a627b44f5873902d20604154473993d627b4015813706a6068c0d28321055206044f788450e72001a4f7c9d9005604dca1e81a301161ce44f249eb93b200ac0fe943d034606944f5837b06420cbc9b385bf137d27ae09b89ed13b200ac0fe8353287a068c0ce89eb060a4ae41ce89db0496092401a49ed83fa0de48da49eb826605a24f2c39d13b7276c00349bf937e26f40f489c293b300ac0fe813706a60674195813928820cac95c41398702080a015c13706a6067416780ed055200ac195830503b2091c621402b826e0d4c16780ed13b207f409c82a9037206744f2858106da0da40d28011005627d49c28029151229044f7850513f227dc309866302d707543ae8818805707f48ad81fd026e04e44ec89eb026a06744f2802a827305ac544402b86a60b3c07689e7034a001c0058029005644945448a4118860ecc2c385050c5a066c23d8bb30122283c50289f313fe04e450649eb83fa05924f4c08b1885279601680ed059e0d4c4f287751885279607682cf06a60dec6218a890116163405e41fd826e0d4c0fe82cf01da27944f3c1af0551279609b81fd13b248aa4f0c0ed0b0e2ee24ecc0ed06a604c45448587032d07f6004813706a6068c0d281fd015200d4422800701e604c40cb85710f1e42e20fec009026e0d4ca1e81a3033a07f403080b5288627841828163032603cc1ce9229270a21c49b389d893c350f409b81fd2886018400481a313c204c41ce8007215a276a4f0c0b500120d4ca1e81a3032603cc14e9367073a48a44edc87113b307a4439439d90f2001a0fec009026e0d4ca1e81a3033a06949f68035137a0e4c4df81e92886270a09cc1b113c904de0d1839d033e06944dc89d900c6018451880a9148e00244368139026e28dc0fe83ea93b3067c0d1839d10da291ca1e89e113c628c44ed91b50642) (q (ReplayFast.packedGroup 6 0x251406f94129667093c8964b2b930e0e9c4b741fd83fa0662592c0050312051404c81430a520d2c587c32306012c0e4b285c9121d2c06525835b099a065a57fc5991f552bde1b48af295eb2e447dd8fd1091a3982579cfb727023cfa578cb0102b92bb62e892fc95d718f47054ae984ee3472573c59d20452b9681582771cf51d663ac9033091639f2570d2fb206d2b760248f7c95b3394c1388f6695af13c4164860f10252b561278ad3863e080a568c2d9000601cc036824f005a44b2567c4f315952b36067810e95970b0c3ee861124752b26002941c887b10f420a4ac7927203444ca4ac59216034448b4ac3835e091c1134ac1863e0bfc1ba8202957f09cc4934abd8b3a39ba2f8c5f10bb92aee7ae81f91e7d2ae600192cc955f2c040904a93800a0c74a0e4a8994fe35fc1768d3e94ff0bcc1778d3494fb183c0a84a7b86de1cdc0ae4a7980f62252512ca251ea929de4b189610c1e256253ac8a3071a227a539c033225929c647e805912e929be029805511f129b616b827c94cf16dc129820294cb074446c40af8a9e10f40574a63835e17541134a478b3a359a522c34d249d290e0d78e3f1cea0a3c74842c7858e198251fc2450149045616a8114947b0ed458b856307110df607d81010a0a0df251dc18101f5038e06b810501c61c3a51cc14506420c0251bc28f146b070c87780e894571da43de916c938f12ac00087690ede42cc3e189c683bb00041e6920323ea15a451541d983b207741824a33865e059a518ca31195a32d413a8c7a946328c466d8277190128c61398271190d28be2b4839f08a2284a516c497009d28ae1cf837f88160dfa514cfa1144f16748194a259f020bbc7b149db93b60e743f4896093b7288c4ed81e90fd22412511c8730fd2247a510c59d1ea1287e4a18006943b0eec999404f809e11f250dd0eb037d2866229845f17ad285e0018596942b2cac1c4404f809e3fb23bac04f0ee9284e02792129423013c7404a0f809e4d3a506c04f1811281602794229407013c60749ff809e50624fcc04f22d527de02790e893eb013ca064823809e208a4f9c04f288127c6027917293df013c9e349ed809e4dca4f5c04f26d527a60278b0e8803013c20049e1809e46320ffc04f03fd27660278b4e93af013c5d149d5809e4ca24e8c04f25e1273e02789f09397013c97343c9809e0f221bfc04f06fd270e02791aa9383013c8ae49b7809e44e241bc04f22651f4e0278e488f4f013c8a34389809e0e22182c04f06091e061fe83ec8eb7013c1d7916b07e11d4e20192048e7310a496140eb956a2d0407582cf2485163e2d985aa8b17062493443998302473c1c1c0fb06fb0b3c08e437788224a2204fc771257d013e0278b4d013d07c633d881a835b20fc8b191828357143c5a641a990a606ec42741a780020e6204fc09f138206b204fc75b06fa162c0d688370b1e069c26c811f013e270c1c181a906ee06ac134873913962ef424e81f1055a1d4c6238293152629540668b3483e306b404f8269106e2adc3c041a7835a1e9c0d381a903e205141f48b9c8eb7069c0d4875b035907c60d68837013e041c39c41ad964a1e9c203804900822df204fc9b70a1e027c17089c3035a069c0d487d317be051441b8001186a30645e080431692024c5c18c31040a01ac25681f303e24afa4dbc9b713a230d441b89ce93a31e9c4db846706fa163c2c58bc1169230c426c8b9d138612b40d681a907d22abc0268a10936f2e0c20387a7936e27445d087a726da01145ef49d1936e1e9c4e18b4914060fbc9598c310822143c9728c34936f26dc3d3936d13a2010c5ed49d1808226de3d389b726da2dc40248b7c936f1e9c4db8003226e2ed24e7c04117bd273628792e4939730fc41b8be28e731ce461449c988de0ea4241920a93870df44e18bc8938300144e049c7a38248d24e1c37d035a06a48cd8bae9383069c0d4875a906f031c2968836937f14ac5a649bd8a5a2d324ddd1af02ed1d260e8874903811d463a881c28e7309a4615437d809e027c0d381a906fa0ddc39c82fe936f06b40d4840700d91e9e1be837706021e9a41bc1a703520512417c403073d0e661cc847e8fab07440df47d3809230623d3c04f013d1e062cc8c448eb7013c0a247558eaa2ccc06e8af08eab037c06d8b028ea712b425a8c468e73030c0a246e787c2485a351c1e70b55177e15384d68b7f079c2d64583828a0bfa2c0c2d9233d15fe28281168af70f1408c451d8a0611f228cc1c90492072a1f5c1d90432071a1e2c4ff0a0a11f21b6c25501810da6179836785de3cc21b1c37305630dc413e41fd86a603f40ca41d386521ab20cec55b0db609142e1911682d703f40cb413d8ca61b5209bc5570cf61ae441b869e81e70e7c24e40af8a6e1f6c015c7d50a39002605782cf01e60d4c07682a9015e03cc076835300120b3c015802d13d100ae05780f301da0b3c0d281a106d20db42c0802b03720d4c156862f026e487401580af01e603b416781a503420da41b6858103720d4c156862f026e279c0048007287a07144e780970ae2065c09e81ef13a104de0088029004629044e689d702d61982079c009015e0b3c01581a1034a067c00889cb286e29b4447802d005e02a40798351261629c400380eb026e06e415681a1033e298c2c1858106da0da42d681d50c8e) (ReplayFast.packedGroup 6 0xb4416e8035035232ec661892518d63e048569411191906a68748673071206a48c68094a2db06bc7c0829919b906a661982d1215a06a41688c33215a457416e82db000600d45b9866f05ae45b4492890d00fe31dc634827318dd45b65188c6aa2bb250c0dd891497ff2ffc43b4b73a1d230cc16d82d105ba19cc1c4916d16e621dc43f8845002e21ec2cf8887234642b45ff915ca34706bc1c08373012e025411385730bb145760d790ad0bba44cc2e3807f1bdd2dce8748673071245b45b98c330cde00140d782d105ba004c663885310b619ac2cf8863234615ac2b6915d0bb221a407c8849215a170c06d913303763b828d1c01310a6165400281af076a03f442f80df217218dc43485650ae6120404a8c03215a06ec899516d870243a400880bf22da46342f181af07020dcc04c919f844e466e8b085d8a2ef0c2418a8962a2db0e048748011017e06bc16e837322da221c8c69177013146362b383f0a2db19ac1c090e9002202fc5b98c330cde0b6c16882dd003245b42cf8c35231a037c06d896b0ada22f28c6c3b10b2a00140d7918d013224442b6818f0ace06ec4b58481180546360d7838106e645de2f68226a2e7174c113516d8b2a00140d7894b22ba0ed407e899b01be42e431b89af0aca120460181d105223b1a5b9c01121d230cc16b82d105ba0e0443a8b730032214449480bf0a0e0e248b6859f126945b62a5892d10ea249400281af07020dcc2f182430882457407e893101be45b448585dd0376171c770516d80ea06bc113808b0b8222dc2f4833f22d745dc0bf515d835e0e041b9856b0ada1764113809898d7214449681af1216025c0dd807f18d52bfe57f8fb2a28f17cc2d5513390e6004c42751179ba6166c6f850e985b644e42d58fef88b60fb2724c5f30bb9330e6618cba99b3060407c4cc3998609cc6544c998be61762619c66f000606bc16d82d705a20b741c0837311aa39243358c9921d2237c6198589222e44cc4ea82270db2234c47685c919663fbc66c4c3385b643a4335866f1932392416e886f05ae235416888d7000a0e248a3859f22ba03f44718c33217218dc47691618aca0fc28aec8e711be21bc46b8005035e15ac2b688ed0bb203e445885c301b63bfc77082912171451e001803b146143a664c82d705b6235433782d105ba44fc8744c999c920b5c16d88d50cde000c16882dd09fa141c01d8c98a27f114c877c4550b553fbe1398cf0993321bc00280fd1866322e6458c9104e63262724c2db05ba21bc8778fef227216ac46d84631c9144e622c83eca267445c2c4886f0346235c002837906e6170415985f30bba137c473921f215a03e437084610302212c17f8245230623648b1848ea22f237c2c4843b10de235c002837301fa238c6198555217218dc47686d90b8217cc2ee88e7243e42b423080751096460c3fb84158f661052877c67305ae0b6c46a82dd10de0b4446b866f0b2a00140d7838921d219ac87783b501fa238c61990b90c6e23b42b2848118060a44883cefb09563bf2877c6730cde19ac16d82dd05a20b5c46a90e911be0e242a5886f11ae00140d7838106e615b42b580f9116223b406d833f21de236c2cf88e70bb2170c7918eff05223b82877c8b111be00440d783b7002a10fc2d5884b235a01d404c817f044e1cfc2e087b9082943a61c485950f4e4e5443788d7000a0e243d385710ad223b407c8c2b11c642f631b90b99e063b4c1398f269fdf115c229884b1fdb005446d4f8185260a3c6624e8b92ce118442d4e81802e21ea726ce4d0522322465b4e4d835e32a41388c7c9c9300544254c8984e20a446444cd385e20bb46694d7f91be236c1d388e2998f004c00c885698f315ac348415986260562625c4f109ea25a23ffc8d51252225c49780190ffd31260d78bf505de331a623ccab274632b2622c1231d71310e46981b111dd30fe14782911c8130d646b8019127d30ce46b80df11c530c647d83a711fd30ae615894701b62312617c00501f20ec4001839f10ee21ec43e8881110621fc436838d074e03847824c2b81ba037c45c4c2983a231e260cc89d114a0e9c4504c0f819e032c4514c099d2a3a8471c8e8b02563932602c08f2159300e76e8ee509563b7a5ffc86f037621ca3ffc8750ffe249a5fdc8f300c222625fbc8ef00c222525f9c30d062e0c4c58d4bed8ada03e426e4be185d2157c5f04baf835e0b345d74beb89fe17cc1c44be3835e4fe25f0c2ed05de2f7e0bd93970d712f6e37082430f052f562ac855f13412f2e30982c30cbd2f261a4926a94730014141834b14712f065be8ed295632ac42ec4bbfa72e43f25cec595000a2e725dec27121792eee1d984c313d904566688fa7205a3a141388bf5035e0abc77a828f020a249408a887686c70e140d78363044d2ee61388e84976b0b3c5d7c35505552eb614093de975713e425f926f032d2e964a383a7127d2e8e1248224974313f495d4b9f8d0e16da5cec50109f611f2290c521138626dc2f785b70d0e176220fc3b3076215a420f8388971b00140d780fb24da04025c2c59b1e4d2e0e2ca8005170311f42b0847e96fb16747864b73802a004c49485a511a92dc606880cf10d52d964d889950c2624e25a7c59505020b547f74b49835e396c72b8e5d1c5e109c7304b418a120b64a154b35800a03f44c9898d1102))))) (q (q (q (ReplayFast.packedGroup 6 0x4741e583b2a8f707445de47158346068438a80d4a4633aac9188c16a4cb3aac60b800d007e2dea918c0ef23e93aae0d181a528f62d545d884891d561c3c38686f90f7648c49328c1aa4632d540d181a5003a0edc91883b296c3115c5b05419803a1bdca0c547b97621224755870d0f7648c4a3d8c1b17621224755870d0f7651f461280090b325206611947f8bfe4402a3ec4ab08d951ee5d88eab0e1a1eec5d8848908da12945864eab89123aaa9ecd3d9038549961dd801ca3ab12ac8ea83ad17de184c932547997ae17841269366996b166465a5313843a4c4a639cc7318ca31bc0958c66a8ef46b405f947588ba16eaa39c0f9098a0472a38c5670a651d76123875ca8df159c939546d876a2c5c2b1931f071151ae138906d0912416a54cc30904b62a643bd82f6a8d3491c0e88af4a8cf08ec188836ea8cb0aec06f810a93d70d2c4e546e3a76a1b8c21c84c113d527de18e89f6a8c7032c1898a950e620572a30c56328bf11441c4427b8c2e465c068827aa8bb1b442b2856b08f5516e2838674a8b315a4509545780162c34900932b09f215a43fe83889713140c5c4545589a210941d740eb87c2002c90080eb270947761b8837b0449476e8ed91dd24a55146303847d097a0e22a26c14b028a512e19091b496c3023c5b054498492079c1b98224a8870b2c155837104fd51062019314a87b05cc150865286db024c1b68098a86f4c4c151835701f150d61f18036a84705148cf8148a83f0dec1c0827e87ab130c1ea541d941a11faa0cc7950755504e0588094a8230ed458b87a6a81b14ac23f53f9a3b612d43cd880926b945c61ad9170a427155c909513f8aae44fa9f6d17502f54f1e076819aa767095c16683048e6b46940298734a50f1afc2ed457d80f60d0c2bb857d250d4e8e2269204a72f00bc08d4131887e04c2927c613249d4c860468a6aa2a7454c00b9320a72b157c04385c92735492e16c81e6a2d70f44043834322d543c6220924a882f11042e383d121e2105a8fcc551068218cc35c91f90cc1057e2a3831b02bd4dce066854102b54dae19f855d02fd4d3e2c684fd076610e2335cc3f0cd638c2998c3590da934fe13882751e7529fe6998a7f1a7d4ca613a82612662034a588c5b7162216ea98cc1d126130a445de52fb89f60e22978c32306090d9e1b38f2ea30b113427a80150582032c8c252e780aa032c62752cda306466451f436b8e0e1bc439387e106d6043216dc2db0609111e36d85c5088e44f2964c3e90b794b1e0d0854724fa1f8a95cc4ed071a1f9a94cc32f0ec949b61ee83a0a49f0b0c331523b8cd20e22914c3710d521b5a910c66d0711487619c817ca42718c435c520b8c3a19d2902c07b046e02928f0c0db057604325e5c4ef179546be0cf844300fa46ba3efc4690a9a1f7a8e0c11d07120b3c2b48100a35f157438442dd85ba142c88143c195361e8c1e0519f869a066a8cdc0ed22e315cc0cb4b7f949a46221afc36106be2dfa8b6c50b05ba19d289fc6370d7144ae22385e88263155409850e9834613dc37950bd8c8647c251fc44f147d2b361608acca03313fc1c44e8181ba0432663c607098e1202661c5970d161ab2645cded0f263fa2635c2170426380a619c31d06960c12602c5ed0bb11f4e9618b4d0fa620ba5b9c493071119ce14c84b501cd0db622b836c8cdf2964265937508521094411847a85cf45c4929417385b60b5c16882dd000a16543378c3302e619cc2c485870ac615c42b78569234e12041738c0510ee30d42cf8b72980b165432b8c05185621b40708882980b3014635801310ea223485e888298d721a442f90bd10a130160088381180a02fc4f68c6b03a206ec76989230c6e2462635c1af18063b0c76c8ee317db09cc4984b738022165432b81af070221dc4a88947129630ac0098853180a02fc96a890d13da171460181d11d9d0b9e33985870cde0b440b9856f0b2a15a432b80050ac6120416e91a70ae230cc00182db05ae2dcc01a803b07c230142cf849b0bb60b9c43b894912a2251c486894b128a30ac2e284691e350b9e2ca865705ce06ec5ff890b1246246461590bc96e706bc5b981a91986293c6464b7390ee24946158c8a9007141c22983888ff743bc1c4467382e60b6c339913f07111d5e6638e81108919ae149912a83ab40641398ff682e72dcc874866f00060b6c16b82d105ba19cc3358389234e07540b9859f007606a40ebca31124906a68b69221193505ce87481a905ba0b4416b82db18662dcc33981d507120ad41bc838106e6466c0d7822717fe45743ab81bb123a090c22087fb02e6075a3fdc1bb1216310c3aec6e504051d5e492894b121a090c1e8880110061cdc3ae81d7036223cc101806500962fec4a08313019615140b041d596e630cc3378003035e0b6c16b82d105ba0ad41c0837317da24944a18cc30076167c4a58243088207543ab87fb0bd20f442e0822712192fb60d490e90ce60e243358b73186619bc002800305b60b4416e838106e631ac01d83e107ae167c8cf8bed09462e0a8d5c915130a17144c5519f871206bc8cf83890b2a00141f8856516d20b9a4f2c00500062792173c1af0936491c4408997122e0b9c4c651a7800a03e42b680fc98d700140d780bf19763e04646818f01f106a68748673071219ac5b98c330cde000c0d782db05ae) (q (ReplayFast.packedGroup 6 0x4f1636e9461131614a409d89b7071222bc4b9843b0a8e139c1d3878ba78a1e2a5efcbd5068e2f7aa45c457007146ae8d59281a50217242e389aea913260c460898b09ce2a7aa43c84f00fa2452a42c3e3258142362cd908ca89744a40b985950d26195c1a4944b0b792f96476899712122f9449d548389da139c4c6548188460e22a25c31f03fe299a963c6e10dbe26aa028c05108713b561ac834b0d2538be9638dec8eab00643aa4da78ace0d340a08198985338c46148e2e94db171c03f8da685af1a9430086251daa29b416b544780ca277aa1fc6950aca1a4aa0cc4410bd529b61928a6c882f0e9c20b53cd86920aaa9ccc35b01314e562aa882b0fb54d06043817ea65b05b42528c2b01c221da994c8af112a398445046b78abe4e6435b53238abe309234dc82b0d351f6e0d284e70fb54c0e2b08388a5cf12bc14c8946a58f370c6f38db1025637a295cc59d1e094aa676692538b3a3c1a528c50b148204042b383888e6b155421f86dd258d0b5e84e86a50b72116c30086251daa0b5c39a8a5107121594a0d869294a31a94300866d0c491cd616b873514a20d3c18e85f9060945f676086bf1d79053e0a784f722fa042a413c82724a544c62019131105d4a0e5ec827504e6345a932c6070901496e0549334a32f06bc0838006a32309241a881c5044d3b5e14881c089ab0f3426a4e3b812a4a0c04b4e398c0e165a710cfd104ea3eba556ce39155a3902597cb2f1c7e3c2c2448f1c965f2c7c71d848d1e0d2cb67688ec704ea38ba591c83d0f9e12e258fc48b090e38da07fc0ff01fa030c0cc43f58a7a0fd235ec6370d792c6e58d8b1f06162cb258dc319062a0c3c58d4b1d963a2c8c1888b2e963b0c6418a8b1c8fb711343ed4b47874e01f47104aad895638ea278c4f122aa465a52fc7eb0626034452f82c123210fd622283f48fd7185c06887ea9553155c76b4aa5955a2a9429f854115512a965568aa50a8e2d1a556c53d0a8615145565239802a4b9a1fac38d07e948c60459302974f0d245d3522f834a1bca916c61d093546fe13882771e0144f6a348a309daf1b6c89e461f8652187a755c93b125a22dc730890a9887310c0d888b3121223ec730c343272933c606580cd125d1aae3558304990b30fc71a4acd835e0abc4b98969125224fc43d896b019e037c31b8e4089e313c45664c27846a004c92d4c25888a14f495c4c238a7a13b43f087af07f5306e6ec81d118e1305e10982171b652b866728c85091a33c23acc75915c2411a609ce8d1d22121c7444c079cc23aa41398e8c8d7b0d0435e4be583622bd25eccd4f264635ea5e3c6db06764aa4a0b461f85ae187c13f4aaf868e1ae20afcaaf02bd2ec61f6852510050dfe4e8856106fd2e8627d8ba0973716242c684d896f715ac39a4b5588b60e224f0c3fd071126e62b1856701311e06355932d0c591cd630090c68e3710643c0471780f2276420e92c28e2b194c328834f27691c4e11e87348e2301b496b806e8e1f114c23080948dff17fc3328653098a134c1c446fb883a0fb226ac3b3145e0ec223dcb3b071107762b8809116c5069e24b86030736069c1d0412f8a5a2fe202dd43f00b648045f28021183e125ca23405b80b62d52069cb7f2896473202dc021183e068c0d081a500b6120c5d880d50e1e1be400e83b7242e2dec02089bd17b1016e0108c1f00b62f1c06280d3094a11f43048c271dae308c609847b0042307c0d181a117624ca4178852d17b1034e06983b708060e6a069c1a3034a506202dc05b076e034c86a8b7a81a7008460f81a3034a067c00e86fb0e3a039402084a517b2031c296847a80b7008460f81a3033e0e841cd8be5000200341f98bb116f6016c07284a5096a11f43038c2480b7068c0d081a50e361c5c37f86f70e1a016c00d81b12681022693883b7237d0086010808918363aac60b812f180e304c0ee8be51762068c0d082710e2a034c241870f24720e820eec1a3034206940058bb116aa2f940e8827100360774069412f97622f9409781c9034606841428c1304e24f32097c1cd03463aac60b81a501d604bc5aa40218112306c25284ad09562f1c6128021054e2f942cd948080432ec40d18c0700422d545f281d1034a04be00d86fb0e2213549a0402197ca00840448c1b095630942568bc7094a3aac60b81a3034200240058bb109aa034c389870d0ede1eec60982610742120c237850f025e2f6406180fd000e04442ca8a050cad1c06282838880433aac60b83e1004113561388c128043301c0108b5503a22f920eec6f90e1d00865aa83b70112306c0d181a500421bdc3ca83a908223aac9618c1681133aac60b83cd03ba2f1c0d181a5033e13545aa89e107660ec4252841101ca1c6c38b87010dee006c0e681c9038e294c1028b61011226e40488b9a93c3301c0ee8bc709aa2d540d181a5033e2f940e8801b0df61c7491780e489ab3aaca2b8c1683bb13540618bd91d56305c02081dd16f503d607a83b289ab3aac60b91f509aa3aac60b89e1245a068c0d0886b13ae05924f0d23109a2130c0c08b9b007e27845bd5231833e068c26a886d1d56305c916c00724ca1ce45cd44d598263aac60b819f2462520c26a80f1184a48b40059385000e301c14888b8a45b520c26a8c2501e22ec45aa922d05b207245f29319180d520e0808009059e) (ReplayFast.packedGroup 6 0x1cbe1a889e701b2165433b843b0712158c34b832305fe1dd4507811f17be26bc22788688bcf165432b912902e603cc1a889e701b2067c0ba862f0cee179c34b832305fe283c08f8bdf134226a44d784e50a6a1b843ef45e7800a1654894865702e603cc1a889e701f6142c02d84178ac60e2413dc1af0836107411440f397aa016c89481750c3e05cc2ca86570c5e0014001867704f60dc4183832f0646279c34b80d901f6158c28588030712518421d92f501e6179c4b2893b115e265c19c81230a820344397427b97aa05d489481730b2a195c31780050cee09ec20b868d06920bfc4f38305023e051406c823117be248c4768343276609540bd89af10d21cfc03d844f0de2028c025915a882f09ec894817500b62f540cf81730c5e165400280030cee1a5c2b188030cd20e24a30843b08aa115c1cf92f5245a105c2dd824f04062ccc02580110f6e2abc41d883f0f561bc48b18a830f0a245c902885c950725ec3ec89128f6f26bc4b9897f132e1b8461145e797be179c4ac81231145179e2238a9f0a271394a41896a888f150429e889e882f2f540cf88d911da238c46988db11c2239c46e833909ce14f4223427b80b644a40b985950cae06bc13d80d905520d2434b8563082e115491d441780b644a42ca8657035e05cc13d80d905520d2434b856310061eda13dc05b225205d420b827b012601d40e6861f02e6165432b862f0cee144c2f38a830ac6200c2d545e797aa067c1a482ff060a047c1288bdf02f224ec49189af12121d0415f83430dc2519a289c45704b219a418283890692158c54144178bda4a1a1e8c9970c3a127a13dd12902ea016c13d81cd07a20fbc5d885aa87a32f540cf805b225205d430f85950cae18bc33b83e90d2e0d2417f811f17be24ec49189af057e0d0c370817b0e82519c1cbc5b5121109ee22a859f076616bc028405b80b60fc205ac1d11bdd016e1da912902ea187c2ca86570c5e001400181af0cee1a3405a833306ea0d442f0809904f62b6c46288cf118222dc45a85570d72172441f9163072e22c411a8bc71882016c5d4821118210e5e2d083d1119109ee2f0817317aa09ec89680110b4a16848d58417155e20f441f88410f46458c3a08397122a259c4c2844b0a250e5e1cb89191222139c21f8192872f0e5c1e8895e882f2f544d0898b124625cc4d78087082d09ee5ea819f0bc2187c13d8965131624ec4768923046a021c2f3941722ea487408f8123111f28cc45745e783662e5a13dc19f035e1b6c5578841222a1d0413d8577010e17241cb8ddf1bde382c49388d904d6073c13387828aef242c46985e7048608ec48e85b111dd0e5e04385c9243a37f41768e0a84f7255c49688df122a08d4a0b40b582ea1a34894861f02e6165432b862f035e19dc4f380d904f602d40cf8bd5072e15dc36d8347155e210488a874102fe01d4a3c822926523aac19783050462179c7308957282e237a2f3c90f282e234a2bbc62f12ca262c49d88af11da0ce4184832f057e15dc2d88a0f1212248c04c8c43010e07a46ea45779316067c0d78bd7135e2f6c8ba817f00ea021c1148922872f02d40ba912902e6165432b86770aee25944c588af065e0c149d9824f04922f5c8d589091246026404383968aef2f542ca865702e6279c06c862f068e2abc41f884122c61d040bf807507264ca41978305276608c412a91ab0bce218c03e8984816b44a40ba861f02e6165432b862f000a000c33b8adb118a233c44788c1116e0cec2ab832f0d720c1488a80b511624ecc127824904aa2f5c4598099235622d4424807f072f07a46fe40b584621b6c19d9417034a02d44248259119109ee00285950cae44a40b989e701f603640ba868d0c5e000c33b827b072e2c8c2ab93c50aee18bc0d78677068e2abc091884112ae1d04730817f121e01d4a3c8228a78b19dc31780d91646155c13d800501f644a42ca865700062f7c2bbcadb06761ae441f86f1118206bc9608a01002200bc4588849012a110c12094790452029403f88b4872f18bc0ba868d0b2a195c894817313ce036433b827b119e262c346896502460ce42ca8657225205cc4f380d9134215640bd873f22c644a40b986a9060a08c42cf9419135d09ee13d89a1119e25944c589730ab20ce409183a709ce05ec25c87cf0e7909ee2bb8b2304f6254c1cb88bc964723144ad839782462f7a13dc0050006139c13d8adb11820cec1d38b230d7109ee2738bdf155e048c41e89570f9e0e9c25c4175a25205cc2ca86570c5e001433b86930d220d244f380d901f6142ca25946104f615e41cb8577278a05d44b8899f119a262427383a716462aba9e2c88f114a15dc60c889d155e139c59145798276514a2bbc5770af105d613d85950d2244a4002865702e61a4c1a489e701f6142ca2594610c5e19dc2a3839702ea15e62bc85570ab652244b54175a252165434986910cae0d24002817313ce03ec285944b28c20e5c2a3831b034209ec36d80d90c5e19dc2948aaf02ea20ea294c8c511821e2c45e4397936e14a4884859f0b7109ee2ca86912252001432b81730d260d244f380fb0a16512ca3080d90c5e268446789b5131615640cf86dd278a0bfc884837b060e0c741908909127622bc2a3878b12e6116453989c311da0afc0d8827b132e0e5c9c9849a8f17139c1d3843f0f15))) (q (ReplayFast.packedGroup 6 0xa3c441883b025605bc8028df307460e8422c8509071214942168574907705d45ea867700b6073c002828502021f5c07089a1155e21043a0828f17ea011c52d47d7835e00142ca847d0a3619dca01938317be14c4397c9a1132e11a44d44129800a05d402d81af02520a14080872f2706500c3c2c0e1051e256c1768bf48e5f165429886968aef0ecc2848a3c87a3167484441298252012402385950d2e14c402d8005039e11f47bf81af1e9604a4287817517aa19dc6e793591ef20f4490e874110822abc4a882af171a0264491842f04263e0a1e8c96516a22f7a094c5950d2e00140ba8bd500b606bc33b85311eb6099c06c810101f60b3c15581290666259455788410e8201140bf41298a6204a47ad4267835e0abc77a894702de0f420e7c17517aa016c2ca80050cee073c13386930e5e04044a88947127a0d1c557883b1082210c88a877b0e821e149969245124a0c242bb83d102de0be22bbc93d0f0a4cb4922892506120d1c36d819f05da296c03a9243056a0b6485691eb041215da3c2cbe11de91cbe2ca82670d2e143c34981cf090605d402d8005035e19dc15780d9171a03ec16785050556482c199872f0f0a1f5c97a904908de1f143b8812904c51f5e17687cf92ca243c10982110d6d1e160d78f970b361a9480e472f97aa067c0d78bdf02f62684491896513661cec39e91750dbe13a43bd91210f9e12dc23787c50ee2097c18482c30f060be432f820704e63e5a133c05b000a099c311c7850201099e17081cf02ea2f540cf805b035e19dc1578951128e1b6c1a38aaf1082210c3a08319265a4914492862314b6099c92c8bb91f4d099e03a81af17ea3e5c7a5826704d60bf48f58231041208944864623839e016c0d782af02ea251c0b7804907a3001470092f526b24124256904086332f540d782af12a22abc4208741068e3b9477a8bdf02fe047c03a821107a224320e7c175033e016c00281af050a0cfc080872f1342038477282870c461f5c08f89eb12120c6485c81cf12750c6677a8ed303ea2f4c33b860d0d4a26d418c92610d3927ae77a81af1dca0c7c884837306ea0d2c1018923037608444768dbf23ca44b23ebc9a117aa3afc0bd873b0e7a20ac89087d70c1a2bf430e89eb13652bf62ca86770d2226d409d8121115d1f5e5c28ed28c471654349896504b6188c49d472f97aa16540d78677155e20f489087d71dca3bd4769872f050e2f84349895b0b363c9c30e896113d713a432f47d7835e036c070828f11063e5c9228a8312611cbe5ea8aaf10821d0419f81af1dca3bd47698bdf02fe047c03a8211039e0f44541890a87a306bc1a591dd05fd073e18e82ff06e609f20bac05b035e19dc46288cf02ea230c1e882af11720d0431b913f107a1c9c3eb872f039e21b461584eb057651940868ee51da6074413888b1116e0b4ca0d41cf80b6233c0ba88c307a21f5c39788c50cee06bc15788b9068244fc42186370db6491445b8afd035e0abc45c82b7179e3b94769826b23d63bd410381f5039e22d445988b105b227aa57ec8c5035e0abc45c8637051e3e5c541c2710cd51cbe46281af055e22e431b80051e0630ac4368505118e419c25692f50e5d231e58b83b5084a0e223ebc8c50cee233c02d81af07a20abc45c8341227e210c31b817511861b6c2ca800500061a4c56d87d7185621b492288b706120adc12d8c2d1ff640b47da91eb046207d40e788b3116216c4925802d1192091442447d7800a000c56d81af055e22e4781825b116e188e311828087a305d446188cf0db623142ab805b0b2a001400181af0cee03645c6810101f622d414282cf0a0a0d142f386930d2e2b6c905850f119618c42749213107a210c89087cf096e0f447fd902d042607a483988b30f6f16c42ed43d1835e11bc3e2877104be0b0c184865f16da09cc8f58f97040e3e9a0bac8cf118a016c2ca8005035e120c23e83d102ea1a5c46384690e5e0abc3c2d1ed0bcd1cbe4628005035e040445c863720de146e80a828f1e3d0f4646788c500b616540028693119a0f440b985e7020222e431b851b0c1a185c89d88b68a37120c2ca851b283618aa2f3c1af27990f464668483118a165400281af0c4a232c307863107a2146c5e481008a3741d40d7901d055e3c9c14788b887a300140d780fb10da0abc6158f2682eb00142ca848308fa231427288cf00b6000c0d786770d1a2b6c19d8175119618c4909883d22421c9c5e588b707a203ec43682af18562a3c1648f1f0916042a1e8c483169d05d64678005118a016c0d783d10c6e05d445c43d18c3e22dc00280030d1a2b6c2ca848308fa231402d83d1020222e412d8f0320de30ac256886d20ce105e58682dc87a3001402d81af02eb0abc07d80f38d4a45b202dc595000a000c33b862f0cae44a40b9817500b603cc46288cf0aae1b6c1e888c309ca105c3468adb06761ae442086690ac651841c488bf0876115c29e922f1091105e27288cf0aae165433b8697118e0c8c1a482ff0a6a11a44f3811f0a36036457e87d687a3016c0ba9129000a187428183d124ca127a1e8c5030c3a000c2b1946110060e241cf8b2881e7016c89481730b2a195c00280f306a2279c07d850b082e18bc2ca8657225205cc0ba805b01e600141a889e701f6142c39785e701b219dc34b926506460bfc08f8bdf07a1) (q (ReplayFast.packedGroup 6 0x16e2ca8005035e016c09481cf01e626840ba82af128e0a441498633133a05cc14b89310c3e1a4c34882e12276143c310847d1dbe4b4c1304297835e0abc4a38293052226ca0bac29702ea03cc4d08347039e2f5402d8595000a19dc06c8b8d020203ec48c82cf0bce1a4c4ad82ed03d205ec47f87410b6221044cd85c50d750a5e0ba80f313420d1c09481cf17aa016c00281af0cee2fd41488947055e036407d82cf0bce0aac4ad8371056224c41848297023e048c0b388a4856306bc16782b1055503ce094817500b6165400281af0cee129c3e782af01f60b3c2f382ab0d261a5c1998371107603cc00280fb0aee03645ea8a3d111e09f44638309052e047c0b34a838b6216a2318c9230c62247a14bc17b052e0be2447ca3d000a050c4478123115e18c44554a3d92ca18c44b0488f9ea612ac7aa483b835e016c3e78005055e03ec16785950bce1a4c352805b035e1f3c157800510751f3e0e78129094e2fd4148817500b6165400281010d1a15d40b9888f0a0619d490586210d261a4449282f513d61f3c92a857b1b4a4cb443b8899019638ca4f5c4ab095e3bb2447c595000a11f44a287cf095612bc2348eed05ea25223e7ceef096a4cb420b903c894f073c094817500b606bc25382af0d1a15d444789eb0c6e1f3c35281af055e1a342ba89eb0c6e28f413287cf0c1a05cc2ca86770d2218ac4a7850302324bbc9968877113204848aa8a94947b18dc346857502e6506c49249eb835e0abc346857502e61654002895105220a4c4f5893b2276187c310869108fa0bd460149eb835e26ce5418ec2911f04a402d81af094e0abc3468575039e1654349861f111e25444b2825b1275223e094805b035e129c157868d0aea165434b82f50d26187c0ba80050c6e1f3c30e847d148206bc1578945124a4cb443b80cf15591f3e0b981af055e1654002800322da19d4a2d932d0a060e8423e8b2f1289129e02d8595000a040407d82cf0bce1a4c35284a68ef7259449181e91211129e0d7805b000a040407d82cf05560dd419985e7171a03640e7812902ea2f540cf916d2886231c25381e70f9e1b6c3188961123e23a4176877a8f9f067c4b28923136623b417686df0ef708d49f69416894f04a402d800501f645b408081af2886231c16785950bce1a5c2bb81cf094e0c64255851b8a3609c41398ea28a374dfc72f44a7800a03ec08887ce8633301c7108271180d073e094805b000a06bc0e783190956129c08080fb059e179c28d877b2886223c7d7906d1d1a09dc463c93b0c6224da447c00500b604a40e78319094e04043bd883b81f60b3c2ca85e70d2e0f143e7c7cf13851f5e476863111d11f3e2ca800501f60f1423e800316d20df41ed94448ef7016c09481cf0632129c00280fb02020b3c2f38595262d146e2ca80f30d25129e25584b51dd23bf492a84a68633073c094817500b616540d7851b055e0c641d9868d0aea05cc17a90c728b51a36318863512a115d64d9863712990c660d782af1df60c6499689510c6229044a6451b839e04a402d8595000a2e3408080fb059e179c34986970aee146c491863101e6247a28dc1af1fe64094109821120c6381c218c42f0bc1073e094817500b6165400281af039e10c45c6810101f6246416785e70d261a5c4ad8577204a3fcc0f4821311fe1edc8314431934216540d782af128e18cc18c899d07660ed417a81730a0e167c4018691241627b44cd8b0d0862187c4c68229220624c448c88830b8a036c0678e3c863306bc77d82991fe50bd61d985071479073e0ba89a1068e04a45ea805b0b2a00140d7867725ea0c640e780d9171a040407d8919059e179c15586930d2e256c1b883750a1e14941c482f511fe16c410185db13361b942e2841d15d63fda17ac30b03d20bd4813877d21c21d049a041cf934206bc15789470c6626740b98675039e2684319899d0b2a036c77482d70c3a1a4429884a780923ae218cc003035e0bdc15789470c662674281850b0a0e263444183a101b647cc3368f0085ef16540028003035e03ec28285090222142c5a7898d07422d044988629227a238a144c1af24a2379a0e7c119110504a602d8129205a01240e7426788c617620e7c1cf0252016c00281011e0630ac0ba826701c2220c5ea867713422abc420874114b601d40d78ffb205a084448c90ad051220f4890811909c6142c330899c84cf04a402d8005039e04047818175128e4cb41338f6924aa41bc256906707661424463426780b605d409481cf000a040478182670cee25444a3932d0b2a047c6d28899024a25243468577129e419c2a384ad094e2a7c837843b078a270a133c947265a16543498697127a15dc83384ad20de49547b48123146622620e7c05b025240b40d78ffb02ea16540028677055e03645c680fb059e179c15586930666073c08f87cf02462e3406c902d035e3fec5ea888f155e21043a0817f042228cc44a41cf835e001415780fb059e0aac1b883330bce03645ea8bdf02f6259439d827d0ef624ec18482f6825305d402d8005039e04a428d862305c200142ca847d17aa06bc33b82af063225444a28947265a2abc420874104ce296c2ba84ad08d225242bb904124b240322bac1af2092496480a42678092099a28dc0050b2a073c23e817500b6000c0d782850202146c3eb80db01c2) (ReplayFast.packedGroup 6 0x1afc094891901721a7c0ba8177039f129c6f34177835e084410a8ff682eb18f45fa40b980b60014015810106aa06bc07d82cf05561afc09489190c8a267406c88c50b2a19dc05c81cf12b605dc08f8123114a28cc4cf944f284205d20bbcbf5068605dc498827d064e0a041838329114a183417c899f0efe04820bbc3430dbe067c161830905f21df43bc87410f06082c0bb41cf933a165434492dd133e189c0bac9310c224c147d240b9918a016c002802b02020d540d780fb059e0aac35f812912320d0c322899d0cee02e44ad86890d1e4b744cf8999126214e418a86110aa60a5c16181ce8173004421d899d0dbe23140cf82e106720bb417181e911fe2c4c49882c302ea0c1411880b90f12217c378920482eb24c44ce8595000a0cb4195899f0c4e050c3088d3f1ca504a60d78129044d03ce11489188057231402d859502ea03cc36189e7128e194c158802a8d3f02c4049463d8c7a37d2253c2131c1504a605c8003035e08a4124870f007100ae0ba805b01e61b0c4f389470d7e2314015895b067206bc0948ee91d8e3b6477f82131232089c56182490496093447f88e310be266c0fb82b904f104a6079817500b61b0c4f389470056256c462825b126204a4091944f114904a6079817500b61b0c4f3802b12b6251c12d8931000a04a434f8eb6825300ac4ad859501e605d402d86c313ce194c4a3825b1262187c34a86bf000a06bc33b8129289e050c8be821306c62462094c5311d6903ce0ba802b12b600140d782af128e04a44ce84a701e6096c498857705da1a6c34fd44f028515de5fa82911de903ce0158129133a03cc253857700923ba22bbc5311d71129e0d782af094d0ac606d82b081e706bc157894712b623140028999029603cc35d869e825306bc157894702ea00ac4ad88c500b600142bb81290d0e26640a580f30d7704b49d641298cb206bc157894712b616544cf86bb1262189c12d861102511aee4cf88c5035e0abc4a380db110619644ad8595000a4914a27898d0c4a050c452860f02464eb47b3457782ea00ac4ad88c500b6001434f86870d7615dca278143188a22922bbc99f0cb216542bb89308d7706bc157894712b62314002825b1262513c0a188a502461a6a34fc1af055e251c4ad88c5000a26640a580f3025a1a6e75a82911d7d05d6462802b12b60ce40cf805b06e60e0415a8173133a05d4441869b12620b4c47186bb0d3e0c2c18788ff1506267a35dc1af046a090c48c917313351a7e27b86df23d620645e682808d3705d44418173133a1b7c1c08373118a00ac4ad833900b606bc184869b055e0b3431786bf11c6089c48c82350f191a6e1328175110605cc4ce802b12b6016c2ca89471856194c12d80f30d0e267c2bbc627261905d60b9899d0056256c02d8595035e0b3c16a89470ca624c412d80f30d0e267c31386111e0204a67fc829920e903ce4ad88c5000a06bc4cc814b025a3da475c82991e8100ae02d8689133e00ac0ba81291856220c2bb817305aa03ca2bbc02b00b61a244cf8175025230ac441860d227624c430b8209a48626320bac175118a016c1a7868f13320a5c2a98689133e14e433b8209133a05cc4f38947067e506c4988315056e073a104c1750056231402d834f0d1e266414b85530d12267c29c86770aee251c615833f057a220c34d81cf060e0c5413e8930839f1b740cf81af0d3e20a441a917523d605f411880750412073a34dc6dd033e06bc16a82d91262238c18a869f105220d48ba91eb02fa08d411d80751232145447f45778d12267c36e834f033e06bc157878705520b3431786bf13ee089c15a82cf11c624c448c8883062a0d0c11a9143151d05d6015805b069e1a3c4cc8689133e14e40d7867702ea15dc4ce869b128e1e1c15489f7056a0b3c4988883062a13dc0a8469b97ea1654142828f0532194c816457782e6279c253cc2b05632904441417597ea00ac462805b069e1a3c4cc82970d12267c2ca8129128e30ac147829911063d3c81682fb0ca61b040b9850b05ba0c141c483e303c617f42d54129835e0abc3c3864513ee03ce4ce8611126100ae462805b069e1a3c4cc82970d12267c002859509020b840158eef1dd23b1475b814501e6183409440f38b2a06bc77980f3128e0abc322942081e73bcc7748bf50b2a0a1414891011de900ae462805b069e1a3c4cc82970d12267c079802b128e18340ba4297823e049417f8321114905d619f85530a7219dc0bd869b0e7500ae02d88c501e6251c0158ec70b363c02079c68f13321a244cf8539069e067c2ca81af0cee0abc3c382a90c8a1afc4fb8227056a267449886271232184418a8343052e3b8a015c33f050a1a3c4cc8689133e14e41a7819f0cee03cc0ba828700560a0449890b9062a1afc30a82978dba06bc34f8f21106a084c8f589190462089a015c553133e14e414b8931063a0bfc08f817b00561cea14bc60d133e1b740cf8595035e099418a86270d3e05cc414883522ea47ac0bf8231040e01d40e7c30523ba24620bac595035e3b9432981730cca06bc7618ee322762fb2079c0050b2a1a3c2408689133e0b840d782911d863b7c0798ee3025309cc85d89310ede44ec3e1817308da183c4ce40f3835e00142ca868f09023b7c34482e101e6099431586270a062812079c2610ede1f0c236848305ad)))) (q (q (ReplayFast.packedGroup 6 0x36e46d88dbd074e305c465d13912211a860a684b3119501f6043807d109d1a7e0d78ee11d9e074464b44b388aa3fba117c463000646a2094c05b0a52191435f86c303f6053458b802b05ee0b7400881290d3e26cc019802d0b422a5445a88bd10922324273822f1182171c1d3807f1c3908be3708237034a10ec0028003035e19dc22888bf14b21a1c34788cd15b6150c18786a1106220cc37891630de6029489584b3045d2a5621d819f0ab20384486894b127e214c37084e700f64e8c38186f10f661f8454a894308a2250452c85430d0e253a54ac5c7026126ce41d88ca92d3171c96648cb8b56114c89c483b8006118c22f80388a5307ec0a6805b0b2a20ec4b489b303f60ac40a68b170b1a00ac0d782af05ee0a5c16c9103002200cc016852901c224fc42985a708aa2d1c4a145298a5222e446588bd057a169c21d8455118227ae1d387a492d307ec0a6858912d2016a4e1c8d701c222c24d9c1fb029a162402d89b312d31c3c4b3835912d2174c2d349b383f60ac49e481fb029a016c2ca883b8d8620ea4c0c1af1dea3b941088dbe92d316540d786d9044e1e1c32949678126115c04c483b8ca6279c166829683f705340fd8a58906b14ec29b889e8a5313a4273896e83f7016c0028101035e0d5407d82cf0556191435f80d90562053401586870d9207ec4d9883b0b1a162421d89b708a2116c22e8779106a4b1c4e189671186212429f81a50a51259e0cf8967130226444f5898492cf25a4488896710ae14fc1a191ae9303067c4c08917122a27ae29f878a9303067c1a1916b1302216c29f807b0e11270e4668989135a45ac49049b3a8760fb2447c4530b4d20ee27484e5132520d62ac8555118120a629f854312e907ee2c6800303f61272364c00525e90ac602d8005035e18bc1588101176a03ea158c00525ea0ac229cc45108aa16da158c62f035e0abc0a68b170056016c362863d117214e415884ab13d61b244a18829012a026422e8463015a2c42414c1af1b72084403e890d10a60d6440cc24b04491b260d782af24ee115c4868093042236e2158c1af0d8a0abc7778f11056224fc1d3894324ee115c4868093042236ea158c8b90e1e118422982b11b7514e645c814d162e00ac00192e7096a3f142ce907b08120e7c387846108a6386c158c85300fa250a0a6c02b00b616540028003035e0ac4080814d0a720ecc364850b078a141432983a10d8a1dfc24392e7096a3f143e7c59d20f5121e2ca8005078a06bc362863d000614141d0850b220e121c76685ad155a07345de4487928a165425584691e0a252424386870c4a3c523bfc5950a16194c0d78005078a0ecc36280030a0a0e843bf8f031da63c7c7868aad169e1224138892e8eff000c28283a10b2a00141e2877f212e420421390668eff000c28283a10b2a00141e284ad07a23f4a3becb4f0c511b1660186c5201a12b480a46c98efa016a362c4af096a402231ec2910532441a29cc14d00b614243be414d80b605341d983d3282105363bf805b05621aec01582f7000a040436485ad0b4e095c0a6863d09d214e231ec14d0efe1b242d3805b05621aec01582f7000a04040d786c50c7a4bd460146c580b60ac435d802b05ee00140808f0325ea441a31ec2910aee3c5c59592770ba2247c1098f228a7306bc31a82bd1e063bd47728ed30cc20a3440691750c7a21b42ac85388c7b198440b872b101a06bc0a7810d04e2004431e81e705a622da0a6c77f00560ac417b80050202016c2ca8877129a0534908847d0d0e270c4a78495050224945968611237e1fa20a6c2b110ee1dfc4a682c9005613ac45c85590d9224fc2d685a704ae016c35d82f7000a04040d78c030d8a161c28687cf128649dc2e8890d0db210e41a1837300ea44bc0bf8011029a1cf23e7c3a71d96166c78a849925711b161c487a70d891b263bf805b05621aec01582f7000a04040018677094e1b24343868f0aca0e24271850124da1f3c43b894d128a253c49e82c9061e14fc53e47cf8b2a18940d78c0310321f3c3c491f3090e0a4478648199e020a4479346c980560ac417b81af00b61aec0028101094e300c3bf8003140a140493686c90f121f3c23489a50c6a2f023e7c993166a18d45be46c98d9225223c4cf1f05223bf2364c94508d24aa2362c94311721b243628779121a02640438c171b791de60d787788eff016c15886bb00560bdc00281010d821df61c4856514091de6113822904960252360c595000a000c283850324da19b41d9847d155a0a04597892f237e2cb235dc5950d8248ec329463d8ab245d429cc04702fd129e0029211173a270a17bd32d185621b2158c02b00b600140d7835505620e040b982cd05960b3c07d82af0d821afc1c4822705ee0be65ce85ac85ef16540d792b50b5a14041f2862905ee2cbc49788e1165a46fc61442f7835e0b8c17b8af5248e1d641098ae103a222c406e886e85ef230c06e888085c722d406e88728563016c1aa8005035e0aa415580fb0d8219141c4820b8a1250ba05ccb410b5900ae02d8595000a06bc015810101f60d5416782ab0d8202e41c483c505ed02e602d8005005604040d7835501f60b3c155864501720a5c105912c852f16b422f85a884170dec9d9824f039f50c42dd417782ee06bc0e740b980b606bc002802b02020d5407d82cf0556) (q (ReplayFast.packedGroup 6 0x1a5a2f4c1af0bb61764211835708a6089412485aa832703fc0c9888f0bb1064e07f802b0b2a193c0c987d90aea17a4346888f0fb646aa346c0031fb21f6c346845108a60e7c2ce908e8fb71ba42d4468d812e1a323ecc1af06a649aa346cb17035e38ac826909b2036084448c8915074e232a2bac68d0aea26723d9c27127bd064e2f4859501fe193c0158005000616a43d780fd286a16240d785a708a61764374819303360dcc1ba81e68d1b1a344d08633128d1ebe1a98be28dd306bc1ab89b28d6b1ba435a414f8592053a0c9c88f012d02be474884b10de237447284f7015d0486002800313b503fe09080ff0c8a064ca1882970b4e0f8c1668777966616ea39bc0050d0e1a240a444e1802613822fec89311e2032c43844ef8a4213bc44945e988c2169a290c5e900a614822f4c84700ae227a07fc0ff0d0e29622a6c85304b62152057c1a5015d03fe09086bf00560d6c07f8537261e15342f480ad02c917a600185e900de05922f4c1af08a2025c11385e586f6059a2a6c02b25ae14de2ca81350a6d148642c84ef94de01644264465849e16aa07fc19301fe11642db40ff8a7203fa21eca6f25410fe6426801510e103fe0c980ff07e711742db423f835e095401681e681ff00ac1ad81210d7e064c11f8097261e047c015835b02421afc0c9823f012e4c3c92a85950ca605cc2c6843b0cee03fc00883f9060a0c1c3328281093e0fcc42388a11152225403f896887e7025c1f989ad10ce26244908ac714d90fce36e87e30a8e20c4419882b22c61cdc0ae8ac50fb2266c431898507e625b21fcc00303c600e21f9c5550fb508fe56185b881ff1654090865302e600ac1ad858d0b12025c535811d01fd08be0b9837b225a16aa0c9c1210d7e00ac1ad858d0b12165422a84630252025c53585fd0342064c32980ff045e04720c9c46308aa0d6c35f8129012e162432293c7032506862ca943c8327118c001845f006e44b414b4129835e09341134121805616249fb85f300560d6c2c493f7024205cc1c081af025201d42f24129824205cc09489ab03420de41c0858900564fdc2e08193120a080c0258776832704840b9812913560684015858927ee17040c9943112f9064e02b8776825300ac1ad858927ee064c2c680050a9a0fcc2f4842308ca04a42909210825304840d0823f10021c2c2a685e900ea1ebc2c4802b27ee14a421183f3034a05cc96381290b82163421d84ef0f66012c8af898507f2155421e47b387e62c423d7c3790702266c8af804b00ae080c47f44ef89d213bc24f898c8bd300ac1ad858927ee04840b98381035e1796112888f0bb9153611f8801034206940908173258e04a42c6843b0b2a00142f2897709d216dc343848112f215343798535093e25d22f2c173286114de0998694847f0684015858927ee170411f9183133508fe0d0802b0b124fdc09084e9047e17048c18173286225ea11fc1a1024205cc963802b0b124fdc1bc83810b8208fc1f9918307f32e7c4d1423f87e6069421d854d0a6e1f843d793e50a6e10ec8c189030406012c1fc41a1824200ac1ad858927ee064c1bc83810b82163421d885f10c606844268203080216dc42c868710c2153429b823f1002179211fc17310ca4b1c21d90e9108a0b6414b41a190c6170421d81f3047e16ec2f4845108b21fdc2ee885b10ae1ecc85680750261064e2318a9e8253162401593f70bde048409480050b2a1a1c24081730b1a16a42d382d307b24e3a094c12102e6165431382d3052d04862c4802b27ee17041ad8005035e19dc15585f3153e2abc3068129261e05ac03a842305620c140a686a715e210ec0d784590b56079c0088121223a16e2090c193155a218c423886710b6215c37081a10a8e04842aa84e724f92ab696688a9135a26144b6854702421b749ca41298b1200ac9fb835b0be62a7c0d78aad08a21164a1885dd0b560924112818102512ab62c4802b27ee2abc1ad85f3155a2bf418286a70b6d2bf6123824f1c92114c8a34af1a90a1192556c58900562ab49fb4aeb8be616a42d3824908a63922557c5f30b1a19d490f85a9029a114c12485dc955b17cc2dd4a9f88ae2a5404585dc80b7226402d894e95330cd454c4a95835e115c40c85dc94bb0a345e2443d887a14dc8fb47f980224b32294c423012e118c2ee42b18846086c059809683f7419c256906e8327266c42f899f230622943fc882b024105362f981af0b52169c1f181e68253000c0d785ab03ce290401b405b8242151c578402b835e016c015814d162e0ac40fd852902e604a41578193119b290417b46a1921a038445a41939e2e064c4b38dbf130222d4350845508c6521a350ced300061a843fe8b7c8d43177448a84131e45064e2c4835924ee1b640c99139228d064e0d7824903ce504c11241298a5205cc0fd814d162e00ac02d86c30d7e191409484b30d4223340c949b38492089a466c451173e2962396c1af1199064e0d7877912ce064c4608915130a1b8411c872d10b601ec466cdb31b62084c6de472d9286245419e819f01360954745912f060a139c008802d060e21fc8f082bb14b9064e3bc89670876233403e846104aa44bc1828011005a0c1c4d98087121a244443984e703261cb48f049b3917222d4464886d067a08e42e381a3057643e203ec07d116a01fc42448cd835e) (ReplayFast.packedGroup 6 0x10e40c1838905be06bc07e82ab0cd22a1a23dc2fb00fe206c23d42fb80fe206c1c48b5f05f51b062ca86c085f72db403f881b07120b7c2ca82fb0a12141c28083190d830a0413e86a70c490c6618c81af05be00ac5d481870552206c2ca8629113e2d042ba42fb835e0b7c0158b6d1752061c154807f0b2a0bec35dc6bb0cad0bee5c28b6d25be00ac5d4808d030e495403f881b0712138c16f800512d22cac281853102920bec4e0827d04622cd45cf8713111e0b5c36c8acd0bf21b0422585eb10021cac5cb88cb114a23fc029885e972f0aec0d7840d0fc2301c335810b25ce39b259ac003006e01ac0d78b35172e1c4c20687e10cd63472389c89911e624fc4a28853089a03342a080150e252ea640d80050a62508a595c02b16560b7c4b48575170a2db492a800300d600dc08a8043172d2e7e435887100a621125cbcb351a5e318c0828d249657206c01592df06b62caa5c2cb6d24aa01fc40d83890a161b0e18c80d0890f142c05c431985be16540d791290d860aa432940d180fe206c1c485050b2a142c5a7862900060e8416f802b035e25a406886c50efe0c64243883281a31654314899d128e22944c6893101a22dc63098a4296db00ac5a3cb07168d0c66206831905324b9c603827728d625125a3d37123692d0644786d8966b06bc441887715c32b843624b23834a2c8a595c6d9165317442d34b2383462112360c99b110e037c3604b1b92d203f2583c32f0a6d2bc62ca85b104a627043494ae9a2421982570c63d158f34bc1478d7c958b08cc53d41fb851e07ea556c5090b4d17c610d85f0953f085c10a8bf494fb09cc73147df8a6a1f7a537c669225129b63f08cf110e9297e314889e936700144c7c0fd257a142ca174969835e509a419c62f0a161f642ba481b805615c48c645218d4a19d216fc07f00560b7c290881b0a120e242b892de90370b7c16c85e88a430b7c1bc837300fe00ac92b88330712044c0cb44a78eae212c7f6886e85bf05cc16f802b06e600141bc9257106605ac16685ad02e60b7c0158373000a0de492b883302d60b2c57c82cd033201fc1c483810b2a06bc253850102ce206c07f86970a4225a41f485af0bb2089c4bc91ab13b61f842cd8e6292d3000c28083ed262a0234048803512f226cc3ed8a3090370b7c1bc802b06e6001492b883302d605cc0cb81a1059a206a470c1af17ea491c4ac88fd03d2245a449c93710ea24e44978ad7112d0b7e03f802b12d20b7c35282d701fe14042b9838885bf0a0416f481b914e1b6216fd37105bd1f762d785a88fb72204470801310b90b7e03f889312d200ac0b982df0fb60e243ee85210a02495408f8379236a206c92a85010fc2301c08f8531131e238c470846911c9263e28087e1135a263444088fd1146263c0d8853b16920364a31481b835e24dc43a88d511e224bc44b9469062e1fca3eec96900fe00ac0b9889305be1f6c1c4850106f20e04001820321a60e044b4807f005605cc44982df0fb60e2428084e324aa0ad41b981af0cee1f74157862f22521afc11389791366264c5418537132a228c308881a93b73ab483882711fad26ce0d78759248e26b443788e911a6033c30982131d5926b60d7946907ca28c24bcc501035e2354485892f28d21d64923821307ca2b823eec173112616a4015818101b20de41c08203009625a403f817311260b7c3ed83890a02138c08f80030b6216cc29b8aa5243600444ba87dd131a24c452f88a492eb21d4440886b0fd6222a3eec173056a0434392882b21f61f7444b9373125d1f76a3188ab0fba22b24b4c1730b5a224e92a81730056000c16682d3112603fc34685750d4a227c89a84a1073e23e62d785a6913f001407e85950ca6227c47c888910ea220443b86130fc2290a47cc8cb129a24944a28613019e3aba465c1af01be3b9464290b919e2225a44fc00501fa26744a3898d1262184c5b88a429127001416680fd0b2a05cc3298373005615cc36c8a6b111f10bc96f48679e2e42e49ef47b3876a06bc362863d01be3c5c7698f030f663212426c08d16b120ce2ca85670ae61a5a418c937112e24e458d892f0a8229f23fbc173056a228c4ca89930a8e18440a847e196e2303c44047db8b2a06bc2b981850c9e0aba2f4c1730b59156e28085ac8a4305cc95a43f3a37e38d218cc1af165a0c647c592e71f5d0c6659681af06320fcc9738e56881b06bc49889250c7a1b121f9c1af1c422cb413a92e71f29064e9418bd915d2351207fc37906e61654349869102820bfa03fc5f7035e064c0b9807f08c2117407f85ab04aa079c05b85bb0d52080a07fc3f300fd02763468a3280ff00ac07f81930bd205cc58b858d0876165433b852108a2116420687db0fc216e430f86a50d5219d431786570b560d4c4f380ed0dd20c1488d91ab012e08c403f809d10d2218c2ad885a813b027460c87f700a635e204ecced1b16027470e47f7a7be3064029928280ff01fc42647e18b2a16d43498691069a050488447db88b2114407f858900561a343ed8097160e06623edc02b01fe17a437485aa80ff46ac48488ff120623ec47b88ef0aae0914618807f21e1148607f819302e616342ca87db0cae500433a44ef8a4213bc47c47db832605cc015800306a6279c07685bb07da114c01b86b5966616aa2adc55b0d691a362ca81350266))) (q (ReplayFast.packedGroup 6 0xb4c12b83790406150c40f8b230dbe13cc4828a3f108a2e7c43a823d153221e40a0888523f2223439b815f0c22222a51fc1af002a211c42880cb13d625e45fa8d1903f2395a4f5cd1d1cb607e473d4979851e0a440a7481f90ee214c44c89250196207a482c8eb11a213cc36f8b2310662114435844d062d23ae0d78bf5195207e462a48d1995a33240fc8c5690670a3c148933e8a87000c01b81af11e6241447b85fd11e221c41fc8c7b18fa3204139828f0fd10c6e0018037164623a446b88db10de212c44886df0592005422683170636234218bc1af062e08f402980a718aa297462b431b8b6216cc47588dd0a860c6c3f18055181920ae35d8aa290372194455805500a625f42d98904902b1aec2d3480f82ca2c1c8da47e188e644d2364c83707d91b0611c8245109d1aee01588370ada13ec89c83888d4f23ec48185c312110bee3f08a6d112d0b7e32186d882bf222c0af886a832b00ac2b68595032a29ac8cf924c858706bc1ab822681a300ac2b681af01ee4bac1a98787055e034441b84fb071228642308227012d034601580f7035e0abc1a982a9059a02be32385ac80ff237c58c80ae805706bc015807f05be206c1c480d10a160b0c1a9866905550b0e16182fb103600ac00281fd01fa1aea068c02b05be0b0c543896905f601fc40d8389000a1a9c0688509257a07f435dc42f0a191a9e01582df05862a1c4b482fb00fe206c1c48595000a1aec36086a704fa18a4282842f03f91b062ca80050c4a189c282827d06e205aa068c02b05be0b0c543896905f601fc40d838901a21aee4d9850da2e22b8c0cb40d185860bec015859501a21434349842f261d143601582df05862a1c4b482fb00fe206c1c48005069a4d54a17816a81a30bec0158a3301a20d3487940d1876600ac16f82c3150e25a4364807f10360e2435d850d285e034235dc6c905f601fc40d83890056165400280030a0a128407e839f22e20fa434b42c3800a4bd4161465b8a3641948d08fac86330a04441888910ea21ec445887f0c220e9c28d9064858700ac419835b05f6165416f881b00fe0e2418c86bb000a232c329919b261e18bc271865b0d82220c44482c3101e50b443d8003002200dc046887f087e27aa407c88904ca01d42ca8501110218a45e58613102a276c378880f2322168c43988870b8e21fc0468845147e457c008804b166605945cf480f8a02220413285950c5220ac43746c180560d6c17d85950cee0b7c40d807f07120c6435d80051196194c8cd86c10a1a0f9416f807f10360e2417d831901b219dc01586bb0c5e4c3c00288cb06b61654329919b0d82143440782650c5228c44bc87e1019e05943ed8063135b02341f649798582138c085872b102e198413285950c52264c474882ba56a26b2407c2c109c60f948968b3306f609540b387e10216053c39290fb0e6b264c4558865120a15048d246c185820d6c2ca83890d760014465865323364c3c31780d909c6000c28085ad2856004401b92ad03c604340468165060a1cac91488170cc21cd232dc02b10660d6c17d859505be206c03f838906321aec00288cb0ca6466c31780d909c625e436085010cb624dc43a892905924cfc34ec0110032005446a885104aa44b232dc07f10360e24280802b06b60bec2ca867705be0c6435d80051196194c8cd930f0c5e0364271827d05020e141838327065218342d68003225a004401b808d0e6a196c4c7880f111620ac34e4735933a261c4b788ab0e6a26c24c7c65b05924cf2360c6c1125d25e6015883306b60bec2ca82df103601fc1c483190d7600144658653233618bc06c84830d8224dc286887512f206bc1f2814f03ce33c41bd8167112d25e616f80050056206c03f838905f60c6435d883311961b041ad85950ca6466c2868629256a16a4094897891970d6c285864502d520ce01582df103601fc1c4831914de1aee0028969131d0c66015807f10360e2417d93550b2a45c4349819706e20dd41a986970632001497a850f0d7650241f488330cae059c001806d040613bc69e80491add20ce8b885950cae000c41985750a0e140c30f81670e22080c2778b348d7745c42ca819706a6195c1ab8195071238ec1f692990b5e46ac35d88cb15063e0a465c5750c3e232a541c1af2036426c791904d21460bb45a848cb8b2a195c35d8003035e20cc2ba840d0a0e140c1d087e11d4e39cc74c84271c791aee0d790731dfe41ac9738ff68d1b3ed42ce905c88f7250c48685c912a10c6601582fb10364d640ca42fb80560c64346835b05be0bec1958305049e14dc2d8807f10360e2423d85070b5511ee01583190d1a0d6c16f82fb06560c141278a830a6d0c6617d807f10360e2416f802b0b2a001423d86bb0a0e140458986290632232c543896901fa227c535857491970c6403f881b07121aec96f83d308710c6603f881b07121aec280850705be0bec23d8b130056060418c46c395e2176a35dc3b308f60bec96f807f10360b7c0158005035e1aec0c1818101fa145421c82ab26da16cc94346bb85be01fc0158595035e2ea40c382a90d760bec16f847b00064b7c0158ba9011a00dc5998187103616ac57885d10db111ee03f881b071214241d9850b24aa232c36142fb80fe206c1c482fb08f6232e285820a88f7001440d802b05f6060403f92df08f6) (q (ReplayFast.packedGroup 6 0x59c17f82fb106245dc3fb8af50eb2304c139812080b700ac05184fb09fa13fc27c85950c4a0a04068856d013a0d6c5d580030b1a284c271867722e2047c29b82fb00b6224a18ac02b014613e42ca84fd0c4a014c16f80ab09fe13ec2b6809d06b62eac001858d1426138c068867700c2057c17d8521060a2e8444993f7098a45c408f805b80b60c5418988ac80b706bc3fb8af5248e304c5978273051e016a290c02b014613fc27e82df09f62a44198c37928590b7e01580a309f613f4029808d05be169c2d983ec85bf00ac05184f90b2a13f416f8625013a014c04685210502203c198868f07e1148601580a30ada000c04e835b05be13fc02985b904b2295c18281e513a913c672c8759260a24ba158c2b111e10c6e19689de85bf014c046809d01671a1c1f8409d8056028c27d84fd0b4e014c04e80a9000600ac2b680a309fe004404684fb0b1a284c27e84f909c612942ca800505ae0a0440782fb016616bc2d9940d07e21a4c449850f05c2301c07f928305620b7c44088a3132a264c30888130576432a16fcaf503f21d62158c871120e13c447e40ff93d6304c47e40b3935a014a04ec0530056028c27d800309fa169c52b85ad285603fc04e85b10b5e01ca051c053005615b41c4846108c602cc05880a2833b0b7c2d3419588aa0672029c2b1005615b402984ff071203bc35d85a7052e11542f983b10dd2136404b8194856300ac02980ef14810286050927b0e0a25b44c8897b0f560fea035c85124f624d2029c6bb005615b42ca805300d60c9c290817309fa0c6c30f8389148a1a4c1ad82df261e0ac418245218d76000c01b806b09674fd4a1642b7800616c42d7806e80d7014c5a380531466014c35d8003006e00ac2b68595035e14dc03584f907120adc31381731b4a1a4c1ad930f05be0ac40f39146856f14dc15b437f89f212ca15bc02b09f2165400181651b4a128c34a837f073d01ae0018037005616540d7862b02ce36941bd83790d26079c15b40538d76000c029806d00d616cc23285208c4305cc35a415f8b2a1894140405380a6057c14044b388e6511424d419d8252025a0afc0530d76000c01b819d02be187c2d6415f805615b40af8053148a1aec0018037033a1654349869506b64c3c2d585fd0c4a12cc4fc45fd89fa0b7c1c485d30a51148600185fc80a7014c29080030d7617f601b80a3835e169c0b986a280a700ac2b6805309f212cc1c4405385ae014c05181f301a21aec38982bb00060bec4f58521006e16540d785fd06e60d341ad81e70d2616bc27792830ffd17f60af802b0ada06642fe838908aa025c2f781288bfb057c015856d032e036405181f300a6034435d871309fa0bec15d8c4b02161c9487d81f30e6a000c4f583a1035e25e455e8e568a43057c35d802b0ada0dd40cc852104ae093404b854f88aa150e1c4853b89fa16b2290c02b0ada0e0405181f30d7616ec015824709fa123e1ff8388848f000c01b942c81471aec12380a3049e094c2d543358712114429c85a728021882123c6bb01a200ac2b688f3062e0a04123431780561a9416b909d0b7213e45aa424791ee0fe40018037035e17f4478854f18fa320463d8af90cca3222051c6bb000600dc015856d0b2a06bc051820315a60dc41bc86a903ce1a4c34a8247056f42f42d6424780562be416b82df228e27e2029c15f0d76000c01b8b2301a200ac2b681af0cee21dc43d884510d6014c43880a310ea0adc189824704062b4c1bc86a910f2079c445833510de1b743f1824124c1091e118824f048e094c4378bff22a6221a051c325070a080a029c87b108a11344358003006e2c8c02980a3033a21bc3ab82b9062d06760d782d3070a079a051c84510d6014c11e81f310f611340018037164621d42a1875710de0674896837306f205cc0cc9257111201d443c86df01461bc4247419d86f6092492b89e510f2096c6b2415f8d76000c01b80d1035e057c0b9831b033a21dc422886b10ea0adc189852100a6150c3ab886f0b42079c124888710e60cf413c452180061aec0af831b006e14820cec0030d76057c18d802b006e03440ce85218a764a9429086650c4305cc00180370a9e16c435a454f800600dc47b88f107f228c2290c02b09fa05cc290453b805615b427e838902e61aec1ad82df0e6e451c2f984f3966616e218dc02b09fa05cc2b682810c3e09f431092a506e249bc32182df083e135a0cec56d09fa0e2421d8173000600dc591819d1252249444b88510d3a0aec029831796960c5a0cec173023e000c01b831b033a22740298856833b15b427e838903e613bc228845b06220b0421d8b23103e13d4279801500a623444758e4d114222a414682910c86067445744f38622047c423886310b6032c37089eb0a9a0504430853b0a9e447c0ae431b86220b040018037035e13cc40f854300320054425884703ce032c118831a8a8723446298271189d13ce18882c1035e24fc44e8857019608f418dcb6b13d63464146883882bf047c35d8003006e03440d78677102a20ac18d942b04ae0de416982030a86057c4b7887b127e227442b892900a6032c4f589791a31057e06886bb0cee047c40a882b0636000c01b942b05a6095c1bc82030a86057c44488651156206c49b823d2309057e06886bb000600dc33b811f102a20ac18d942b056a) (ReplayFast.packedGroup 6 0x67c2ae833f057a0c2c11981e906de2fd43a0828f02fd171e2e3890d04b60a04485469192be243c2e389568b1f016c6e68dfd1bbe38a41768273124e16e4354827e894716540d791ab0ca237347058dfd1bde2fc471542df80a602640158173217a46ac05a4251805601ac0b0805300fa05c42d384fd05bd05c627d84610711058601585950ac2502a035c06b00a600ac2ca800513d20fb41f885250d1e02dc8d5845b260501ae029802b0b2a001403589e907e2149434780b707fe4c0a05bc4fd09fe194407c84da80d7014c04c805b000616ec6d28073187201f42778d0c80b7014c0158595000a000c02d806b04a2019403080b7106e13ec23083890ac215ac0d68697028a16c419682ff280217641b9834b221a02648d580bf005e05841d1869082c3204425140b780b601ac0b080a9016e000c032839f00c200ac2c785ab0b4e00b427e83890ad215ac0d681710bb246ac30f86a509461a4617d8e990b3a398a2c7c05b00d6058405480b7000601941cf806103e600ac2ca81af0b6206b41c484f909fa13fc0af862905f6163c34888930d46014425d84c309824db45a48c07055e2d0c13c869d153e19ac60989168d47016c035806507d91a764a68bfb128a21dc56b894e8d23016c0358161005602dc2d881ad0bfb2e841c4458f835e08a42ea817082c305842c78b330af20dcc0b992bb0251163e02d806b02c22d840b880ad005616ac2d685b109fa06b41c44171835e05c4114416180d6163c02d806b00c201940258053005619dc4b380990ad20e2427c84fd09fe17f42d6800309fe13e427e84e3073e06bc5998a8b174215e417d85b1154a224c189816112de2b2c4b84313835e1a447374161954a29d418981610fee1ccc1c69121249e25f2348ce990c43084c73e45fd800601941cf81f3035e2fdc4898911122e247c439838d019a39bc6418e890032234c5998979059a24322c7d1ad03a915e60688b328a43084c6fb45158b3a384a035c05b0056000c03584fd09fe13ec01b85ad0b4e2ccc2d9837900da4dc40b341718b2a06bc28a8ed50d8e16c42ec406b80b6014c01581af02e216c403582530a4214549588569142914de2cd903e8a4300ac2ee85db250e20dc3d3921f08a250021e0cdd50426374a0bbcdff042637c20bac17702e90bf627683c080d700ac0b885b100d620dc2d386a514d205cc85e800300b615a41c4845100da07fc20e8053035e08a41ae82fd1b4901ae02981af012a08a403e81710b6214848d58e0b1bbe016c02586a51c5209cc140806a8a4300ac0b886871405094e04a8437290105c60d683890bee06b40b8805a833b165434885790d2505c620085b680b7014c2ca81af00b616cc2da81ad033a094c0b883890a7202542ee8ed50a29094e0b88252864b114421c831b89820e220d6c02b0b2a158463c419d82e2016c2da81ad0b1e016c2da85b30056165456a824f287e1a4c10183710339094e02d85b50b2a094422e8ad3287e0e220eac6210b4d06b6015859508b2274463c838882e3016c2d981710055016e029802b0b2a000c02d85b104a6299c56989e306e20c94a1f86950d2607540d6846318720e244fc80990bfa13fc1d182d70ba20bec36c84bd11260c6c19acd1d008639ea18dd283008613c213cce511d323a3c0958e3c83ab174c56141ad8b2a1a4ca1f80530056024c1f685390ba20e2421c84c10db1016e029802b0b2a00142db832d04060dd402d85610ad61a5c17f915b028901f603e88c110b601ec48a405b8056016c1c4817189fa13ec2d3405ba80216dc1968203283e093c118837500a62c4418d809303e600ac21d858d00b644240b48171035a07541ec852104f22124427886310a2067c19c8a9f0dc21a7213cc05300fa069419a833900f62254485891d06260afc13c433580a600ac33b88c9116e23043708837066a2a648bc88b88a4314dc0d28521119222d445b86e1153e0cdc34ec2bf061243da29bc8490246211a290c12314f10f6645d885500f6243a0eac5b7065a05a41ba910906362c440ea83d91a02375c6ea82ed1136215402a895487b3507c1278381035e0f640e882970b562bf46f790bd106e46aa1eccc6f18da31dc1768abe83ab06bc6e18c6703a237020d6c8b11096234c46e88e711aa2364448807b0612048c2a28055254105c600190f4816b38a42cd8dde80b750042db832d0406507c127838100a62c4418d802b0cee016c36185ab106e46ac0b883e3106e024c0d783d9052e148453480b500fa24b48ae81d4816b02d463a4171a35622c442588ed11ce06b40b845219fae16647de405b80a6001434486870295014e29b8053005615b402d82df871211741f6415b8e4a1cac87d881702b6225c455924f1145016e290802b09f613f429b805b05be369c2ca930f0d2623e41f6453780b60b7c6d38053005615b42ca800308ae0e24059852125c648c40cc930f09860dc4349816707d210e43db80728a4314c416f431580c60fba16fc003005615b4029805b07e2115c5fc80b3871213fc05940d182e6169a059c0bd017609544ea409d835e206202dc053011a0274059805a81470a3c597892f04b6256202dc02b014613f427f84fb05be2a44a16802b014613e42ca84fd0c4a0a0418a84ff09f615b404e835b1756000c2c68a1309c6014c045867706f20ad402d80d90302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2204530888d264621f20fbc2bb059225320b0c1f723d50426856827c80b73d7c2ce8f3080a709f4314402b80a600ac02d856116f5016e029805b062d01fe68082711a0901ae4788871019e23f202cc19f034621b2029c07f00d60164029802b0212058414b85ed06250426123802a80ff01fc035805900a600ac00281af0ad61b1c35f8baf0212117c1c0837905b2107c07c838906fe13e40b3926f0b05117e01580590d7e15ac5d0845e86630cc45b2860f126d117e5578388821305cc8f8407f80d60164029802b0b2a0014251810900fe15ac35f868f08be2ebc27c84fd09f603e423f85839652136a03fc06b0056014c02c84a300fe2e8414bc38904ce0a5c05ac1af0169099e211826704a50426251806b00b2014c01581af09fe0b6422f92ff04a601fc5f585db016b0d2c5d1407f805615a403f81090169117e035805900a600ac2b586c70d7e117c1c444a38056128c0b08247974201620b0c161048e0e22290c28109e239ea251c02b02c2014c02c806b0d8e1afc2fe845f883e0e04557441f8b1a2f8c00281af155e0b6407c837f083e137a1e0c6dd0dbe26c21bfc83709f605c41c4809508be08942ee406b80b200ac035883706fe15ac602437f805601ac27d8389106e117c02c8a1900a61c3c2ee90ad155d0cc630b8b64862715a42b585d885ff000c01c883b01622a5214bc5db08aa1782123c05900b617bc2ec81ad88a216ea05ac053005600142b080b482130d2c2f0407f835a0c8c0b0406b82720166015805914d201ac166810900fe06b41c4819d89f616b203fc10900d60e041b98059059e0b341bc802b14d201fc0ce86c90b59073e49685c9121506760d7822700b6014c01580050006148404c9477017a2d644ea806313a202d62c1816080ff01ac02c82cd005629a43ee805300d60e040d78373044e024c02c82cd059e000c01a810906f200ac98e8a690cee16b441b84fb00fa0e242b0816105fe047c03f819d016a44ca0cecc690b3631da084c06b00b20b340158a69052d01ae0158059263a29a402d81af00d60dd43c382ab09a613141c485fb039d01ae0ce859500b20c141a486930d2e05841a8833300d600ac02d8053021214c40b3410994d2000c123810913a223e2123c7e106fe27e2084c00300e600140a1912514d212940d782fb0746091c1c484fb0b5a07348968011006e02cc03a80990822042415784c1097a03fc4708c0909e2286c109827984f23a9a084c4e3000a000c06c84bf01fe13c43bd89e502121c8c8ba82b1116a0f0456d42b18abe05fa123c00300e6128c189419d835e01641b882ab0056279c26984c5071203c4534819d08ba1164123419d835e0164155802b13ce134c262838901e229a41f6883708ae091a035c02b0b2a06bca0f82cb288627dc13f864d06521a4a02cc05b000601ac158805900de01cc22b833126da0fbc015856902ce28cc1b886e303390cc6015806b0ad2000c02d82b100b201bc22b838909fe13f441b8a910662000c02d82b100b201cc9b68166862323f448b88c3128a22044c98997062208cc19f86330dbe1e322e3c00501f222dc492892f10ea036c597458f835e023c11440598056016c03582b10b1e01649858003106e0e7c2b482810626459417d84ff0b8e0e22189c4ef0d1101662c7802b00d620dc158856900b6014c00285c7071213e427e84ff01f20a0417d868900060e7c34883130d3a29c4351838d00b223da351c281125625045b8897c8d3b29d444e469191de225402c89128d13348c2cd8d168a9f153c41b85aa8d0f06bc12481e706e6089a2c7c2b100b6163a2e3c4550b75163e8ad85bc8a7700e44ea8457203114be27e87fa8a4320dc2d642b180d6014c00282b1080e05941f4944c85630014029806b05620fa40a242b1805601ac41b856908a20e24002805309fe03e429d81cd09f2000c14082fb09fa5164208805b094a165429089e9169203fc278852f002200dc059930b26b2137460486510b1e1a2415881f92506224a2c7c28111c2028c50d88f303d224f2297c451005620dc1f48569071213f42ca942b0b4e0dcc1bc85af05fe1a52290c02b0ad211441c484fd106e016c2d38bf90b5e4b22035c05b00a600ac2ca8005035e01ac1148779012a0dc41b9834b06b23b5413f81610d2e05c4251838913f213f405b852f02ce23e41c484ff05f6001407c859509fa19440b88003035e01cc19a866b1172250c4928951127e25144a68941033e157436d86131849128e2319474878307a445940b5816a05da16fc5211c2502d62cd80b484a305d413980b482ef06bc1e08dde816b06bc0bb8e2880d74b7c029809904a201ac03e86e5187101ae029809900b601ac6eb81751bea23bc0fc86e51a0901ae03580530132016c05a82df094623bc45a8915121a157412d890b0b1e371409191411129163e19f819f061606bc1768dc31b822e4c0be828703ea47ea251c1af09460bb41098dc285bf243c16f8213094737fc2cd8dd485bf06bc88b425180d6014c04c805b04a20b7c25186870b1e02d434885c711f624544a181e904b62fd449681bb05a6237a343c0530132016c70581751b8e1a4445a812d12361a1c2dc458f80d6094416f80530132016c2c786910b8e23ec48a88c1128607a412d8dc5125a048c13f83271141171e96385c7119226ac481894b123a) (q (ReplayFast.packedGroup 6 0xfbc1f88a79005606bc54c867f0cfa0bcc7a08af9072e28142b7937d15de10bc6e38211124216d44774397872e26d257cc02b03f22fe43544af194f23d3c28b902695df016c57183f10056165400186d125fa4d841b8837306aa0d6c28385030cce142c13f83a11516171a566c3f1005616540d793590f6a10941d981750452200c48d890f26c219fc368892280b7296453c802b050606bc02d8aeb26b24dd418d8acc80b70fc441b856914b2000c50984a515c6104453c802b0506016c577895d05e6437c8134aef8a2e01248134aeb95c629e401582831ec2202c8308ae58a2e2572571c595000a2b5ea0e8480959b30040ba8229157f248c48d867f121d2af62ce88d0955f00ac141896312e20e9c4054aa392ae262c33d8988936f000c1d083a309f626da545ca9914f22b941798a8b06052a660158af71f352a5614080050006249c56d895b073a037471a91bf1d8d2a2e13b8f6695130a04015828310162a1e32d89269507165400283c5097e29fe0fe80fa94f300ac7b58049205d29d6303847f141a4992325c56f0c9529c61a5822694df06141c44a6d8c0e2e04a284a67869e1b5a531c4552585125e24b9215106e0e6a51fd0cd1fc616ea3f1c41d0fc528ee51f8a3a94c3170464582171679297623180969493435c85f8ed6948b0fb41f7841b11d51e4e3c98e22947f124c1e5839a94771c6c47583ee87070e0c0804a35818a0df2012c25508ba017c01280c09433022c9394a15892623aa405c80b204a4d947a9480b942a202c1799068942b3d841778f7a93ff125c3018478920f023401b480b85e20bb482146bb86e6079a267c80b0e3e4f521e7c71b0e8610a498d8aef0d761584298928f120e0f3c4f5431b899e0c6a4fbc3a313a20e821edc3db071118fe109863e834f30dc4fa81a693d738ec060926706ea2e2a4eac3ff2606280a4d6d05f0d6241624bec02b23bd25e63a9871b13f22d320aac1550735241e214945507fa0ebc261838892070bcc48148a1962e22841d9490588e243649ea49038a2e4742325c64b260d23ae28f838891bb4b6c468c8d105e60bbc7af48d196ee3d42461c2ef229918fe14c863f23fd22ee14c93870c7f490431f48b384ee3882456c04700923722451c04700923702268c3b1076a13444db48a187a60e2244ec59d211517be1e685ee9127100c89883a30e2e127a448c2c902191cce2ce8e9a85b7093c16d415d82ba4ce43994887983a10bc8e28099031e14ca43ec0491acd21c6280838890df15a404a486d8426360a42dc4a5239d212e8ad81489093040c07c4847818e27a241dc4ab257d20e625680e8906300ac887482f8ada03bc0cb482b89fe4c0a40fc34b25e1206e27e881988ba4c0a40bc8d3000d01960329232902b009c23080c08cdf0b343374813880e4c520ecc1d9038d02164098a35010a4b82409c80f0f3e020c1d6480fa1da02040e147ff8082351a3fdc4ab23651fde86a9217251e14043f1c42d07111f860208d488fbf01046a547b780923e6a3cbc0491f451dee17091da8eb716647e84737a6ba202c40287358e3e1cae51580e68e4b011c7ce4723880a4c52389cf0d01863dca386c4af052603a2382c48b219d035e14780d685bf1c1416f8de88e0b2bec10882152001054e33286930ca60d540a946f9805644da371c57103f91b660228dfa8beb17d42d446c98a0227fa363c35324fd1aa65448a7f1aca0bc46b8466f84922922290c2a702010dae0d1836a89cb13943ef430f818a19ba14dc2bb053504de187813684a31284290417784a205da34dc6a90d351ade1a386b68d87141c9a746bf857e519a1ccc0c307311aee214875a8b1716242c546b587ba5012354c0d927590cc62418330829b2bac0a646a38886309a34ec57316011a5e2758e8085630d1c15845138906144a349c5ff27251a461a9919a8d1f0934531464d8a06482a2fec0c3147517ee1a0913e8bdf10d41d843658a0226da010c021183d0d7e1af83648b0719942ff862506524e72251c6530ad619421bbc0c301f5072623080312445039600084d481af0a4c80240d5973627e203fd0b30bf60eaa03bc6570ca22e6c2b6804d89fa0e2200dc3770dca1ef488984ad003605b4072810504d201349618d1e809b010c9618e7c803712b43de90b323c617f42f783770036013490b85fc809b00041cf8011009a026404a845d24cd013600084a30b05006e3de84ad0f761c3488986f90002041407380e5050a1e5c1db83a1242e120c06a80d70392073400d809b00ee013404a807e86ef1ef485983768947011c02184a28b07367c01f85828bfb1ef485983770bde1ef485984ad22261be42fe810501ce0394326868f01064a22347c2691bee010c3728d068c9b0a1404a809b237a006a2fec2691cfa010c3728d1e8bdf17bc3de90b3095a42c400882690c9a0eac2fd828f075a17f4208923d013208140df81d11f551a267b98049207119363de84ad0f761c3488982691cde0414073864d1fe119de30b8f428c9b09a423380050526401455b8e6f248e4a8c801461780923f922fed0b12226020c04280e5003206fa2fdd0b12226039c00c81c08bdf1ef4859800124e20edc4174583960a346a251cb0519f5117e1348e98883f0d5c1a880f886ff000c01b858f0baa169a18bc011002a00645b0942b1095091e02c886d10f6) (ReplayFast.packedGroup 6 0xc0d78953073a255c02a82811512249c1d3895b08e612f44ac82af019e19ac49e40558b1a013c01582830b2a00140d7849508fa29b44ac84fd055e189449e8a330cd60146066889a809f00ac1418595000a016c027820500a201540ba82f307da17742f0845b0aca4c3c1c485330cfa0f14541847d092a2a52179c04f00aa05d4028805b00560a0c2ca8005035e158c1f48533148a11f41e28495150607f41408a95151624c443a88b701ba3b6477482111b690156027820500b600ac2ca8005137214cc17987e3078a014402d802b009e08144dc853305e61f8c002859508fa1254140887107d20a0c0018303120e0234388816500aa25544a9839d10aa249c91c889a80ab014402d802b009e08144dc853305e61f8c1f480030e220594002859508fa12541408a8b0d5224ac44b805510a10c0e028805b0056013c10289b90a660bcc3f180050b2a11f424a82810a0610bc9b086d1050606bc07d82af152a15d45458a4f1e050bce02880050b2a016c015804f040a26e4299847d26b20a0c1f680970cfa0d9422e895312ae256c1c483a7092a2a22028c04f040a016c01581af0ac214cc239805107d20bcc04c80970d3a117440c85e1105612fc0cb837106e61d9413e88ee85e7016c02883e9009e00ac2b0853308e6081400281750bba178422d882b14da1b541b8837304fa013c0b382fb06050146015805b0ac214cc027805107da20dc17992ba920301ac10281e913ca0cd64ac80cf124d0c0e0d78e7b1cda08446d0405180b600ac2b0853308e6001402782f514da06bc1c484bf055e12ec2ca83c507da20dc17982050506014460083350b6a16b435d808d06ba240492d81e502ca0c143c082810605240602d804f0056158429982f307da20dc19a820505ea0e2425f84bb00a216d42d68595000a0f1423981af0966079c1bc816711df0bec73d8e6d04263a3a35dc003035e4cd401b86ba8b6b0dd412c9334866b016c01585610a66013c1f6883705e6169a181c2fb06690bd61f686fb083605d2179c56109fa0e241798a450df605d2179c56109fa0e2410283e91036116c04b85dd02e9013e17a804f07da0bcc27e89d485e70bcc015828300b60bd402783ed12c20c0ca1893028607016c17a802b0ac214cc14182f3121e06bc25e84bf26620abc4b2893d0c660c0a027c02b05060bcc02d82f50ac214cc23989590b2a0014001804f094a243c0d7841107d24df441b827b12aa25944a9838914da0e3425d84fd1fe2415482e8c1512c10bd6015828305e6243c02d8595000a16d417a856304f614cc28ec51d07110bd6015828305e623bc4b285b512ae0bd42cf895f0bb2170c7b2804920510bd6179802b0506255c4ad805b0b6a0bd44a983a71ec2012481248ef80b616d4015828305e6243c2ca80050aca4df429983ed08fa140c24745b580560a0c179890f00b6165400285b50aca4df45ad85d30a660fb423e83650b4d16d6015828305e6256c2ca864f147a0c0e7b4804920590bce02d8a790b2a06bc48089a713a20fb433e85670b6a0c0c3278b8d055e15d4179430387da29e4181859f0b5e0ed40158283154600ac405864d0cf62abc4cf464d93420e9c4b9430380b60fb433e85670b1216540d785d904521de404a837106a21d943ae86570b7205cc02d8a79000a187c3268a5105f60c0c73d45b593a20fb44808a9914f2248c556867b124216d430f88ef036a242a4e8c9a71202016c53c802b0b2a00142b183e90a6611f44e889230cf6248455685030c3a0e2422a9206955b269c48c890114f21654327863105e73da4179902c93a300ac02d8563000a1654299847d10e209ec1c483c50a06163a4d4c6331ff5163e00185a70b5a1754343858f006d269e02d8561153229e42ca802b0a6600140018473009e2af2480c05b14f200ac2ca800500061594299890108e6013c46889a707da26a49988a6d0c8650c24d4c05b120229e42ca802b0aca14cc002800308e6013c46889a707da1a7404c88b513523d3c6fa812300fa225422e8063016526a653c859500b600ac2b28533000a000c4808473009e23444d383ed13a20ec4405891107761a7404c891705e60b946e3807d08ba02cc40d80631056247c44a87f310e5269e01585650a6611cc1f4937d106e24ce4898917071a2442480c05b005615942998a9914f21654002800308fa19f41f68871073e2af2438c45310e119f6015805b0a6600142ca847d07d20d94247802b00b600142ca847d28da202c24a828115164f7a1cbc91512320e9c488405b94f200ac14183ef15c6016c5668aeb072e25744cc8a990cfa0bcc81384ab205a2ab42ca89a90c9e19ec4d385b50c3e24040da8932955b29e40158283072e257433e82f300b62b34575899915c6409c2568ee907e20014502856f15f62bbc07d85d112c7142c556467d80560a0c1cb895d15320fbc1f88a79035e3d3c7a08af9120216d44d3867b135228142b7937d15de246c21782111b8d0e5e015828314f22b8c1f783f115e20e5c33e937d12ca19e44b185b511ea012479881f90b3a34d42078f5e8cfb0e5c5718af107e229e40158283035e243c33e85171fea084c108906b085e382257dc35b261e26d621792fc8cfb0e5c0158283121e016c4ad8ae315e229e45668aeb035e3d8c7a084ad0422084c75c8dc7110e3d921cbcae315e2))) (q (ReplayFast.packedGroup 6 0x1ed62818667165e2562371c5950cd2194a34ec02b0a66107c002839103fa01940278283035e0abc2df88ef12ba24f44ad869b0d8a1e2414885171e5516fe61582f71105107e002839103fa019402d802b0506165400181af0f6a10641d9822910460e2440189fb08fa4d7c36882af0aea1a740cc839d121e30ac4c04199835e08a4032839111de0d9454f82e280cb0e4402d80050dc6016c20f883721de107c02d85690722001403280f903320dd41b988370712213427e85be883f016c2b48391000a019407c819906ea0dcc41b841f000644bc01b84570712130c27e89d5a57610e2032c05b106e0e44001806508ae11541cb8037099a16ac166912d06ea2f8a032c05b0ad220dc20f83891506130c26284fd00ca274616685ac80cb016c2b4802b0a660fbc1c484fd09f220dc0019459050a12941c88411050616540d782ab06e20dd42df806516b2073413e86291512269e4708983a1d607022dfc391000606bc01b85be883f0e4402d8005035e08a4856827b083e10ac0cc838901f603e426282aa92c749d41c446e38dc603ea495c95b01ba2b6a490c39d12a6005442a449b922a1e4a1c8c39100b6000c49589211b8a3cbc24d845308a20e7c510449b80563d745fa82830936258c502838908563d5c10b8abe92c73cbc00185050a120e84510492b80b606bc114827b0baa10ac4b183889243011c1c8805b009e00ac14181af1ba2370c177890f04263734215841b09360e24571895d09fe14146e5895b08d2256248ac2ef042237423c9c04f005606bc7a68bf48db3012c588439180920e42326c1af14c21e4a1c8c391009e016c0158003072e126c326938105e21b641c485050a120e84415c59d11b91b660158e0300b606bc2b8842b04520d9454f892b1169193602d8391072e126c5fa802b050606bc4ae864d071210ac114890f0db2145c635904e8db306bc53090448c9b0e44015828309fe14144ad895908d21b6224dc5630eb90e5e01585890a6629621c8c05b00560a0c2ca8005000606bc1e281610712114c228839f04f6106c0fa895312aa243c1c782de83eb013c01582f1008a380a0b0c595000a4be2084c1af23ba042202dc05b07da0fc40fa839107e20584027802b035e147c2b285670ac2262c46083b51306202c3c289210bc224541b28a61153e12b42558be10936380a1c8c3f107da058402d802b0b2a000c1c8882b0eba0ed42c3851f0aca159c4058785124217841b291ab082616cc1cb85a30b3e16bc3e988dd093a2d3c3128be5154e172448b43978c9a17241cb4785809e00ac1418595000a06bc32b810111de269c4a3869b0f0a23124d3c04f005612b425a8a2505da41221c8c3ff07d9058602d83ed07e205840fac3ff0eb90586015828300b6255c1f683f102c2243c0fa895b076a143c02780050006147c2b2856712ca17845818adb010e38741c88e2301b212ac730475d805616540028533078a0e220fac4ff13a905861f883ed00b606bc11481f50bb2058422d882a83eb001401585950aca14cc1e2848e82c300ac141895b000a000c1f8946f15b6067c0d791dd0eba23d411485c1009e16544b289210db60d1c49e86570202038431b86bd0aee3b94769884303ea0a1c0b04943800a06bc114841f156124ae5fa802b1eba31ac096891a86cb013c015836505da0bbc7c24921835e08a48ee90ad141e176213cc1af04f123be027802b11de0bb41788ef691df013c0158eb705de3b0244bc02b1e4a0bbc778449b85e237121b2c04f00563d5c178904e85c70b8c48c42798f0e4d9a02dc04f00560a0c2ca8005035e0fc402d8533230e15942b383b501f609e432b836517ea1b144ad894705da1a6a1b2c27906ca00ac02d9187000a0fc4299856701f6013c40c849a84f30d94015805b230e00141f885330ace03ec1da85650b0e162428783ed009e16540d782af0f0e193c9b381730b3e17844f391ab06e20e4403e8765017a10140a98278893700ac8c383b507e214cc2b2850f0b2a06bc24d822923ba42b42ec8a0f0b3e195c2ba93c8893700ac14185e10936305c48a890f1016104c5e1449b809e00ac14183911e4a3bc41778211121d09e624d827f05f609e233ec1af008a3d1a1b2c3ed000619f401b83f10056016c299858906ca095420380bc903330ac14782f714a91a7602781af1c5e389c70b84271b7d19f61b2802b00b6461c00283f10a66159c07d83b50aca161c2c4850f07da013c1418595000606bca2485e1244601f41c891ab0b4212cca1588f90fa60b343138e2f08f612740514391805606bc70e8e2d1c4636f46fe8def05de2d421b2c00300760d948d685aa86cb000c01d802b00b6461c00283f10a66159c07d84a70b5600ac8c383b507e214cc2b3850f000606bc3e985ed06ca08a403e8c7286cb013c01581af11ba338465e8c9316a2338a02dc3f107da147c02d848e8607129c632405b973a0fb42ca800500b6125423e84fd0c521894194827d0b5e0b4c2d5405b973a0ec401583f10a3e2a0c02a880b0b1a013c2ca8005000606bc140805b08fa4f7c281825b05e60abc3c3864f06aa0aa4166803b16b2129c51842f3974a250a02dc28107e2147c5418055173a16341f6802b000611cc25e8a1311ba016c17d840702c9016e0d782af009e19ac49f8391128901565ce83b107e2013c0158283000a) (q (ReplayFast.packedGroup 6 0xc002810b024a03b41ce84eb00b60244487835325fa25941a28557011a215411b857100aa01d42ca862f26c2200c4a9844d002a0294381836b222a1f3435c84b708ce1444299895c821700ac028805b0b2a0014085829b26c205cc4f380fb0a161f8a14dc005035e47bc157410b80560a0c028895b000a000c56d855900aa016c03a81af06660dc41b9835506a205fc487809322ea1d04420829b055e03ec11f810b064b142418bc50b0b590a6e4b286db12b615640cf802b0b2a18bc9b090fd0b8a257c2d0869311b209fc3568235124e45dca074125835e0abc2ca917106a6193c0b982a880cb0a6c04c405580560a0c0278065051e24f402d8055024a0fc4299856713720a6e1a88778824b03640d7802b0506013c032828f127a0abc028805b0b2a1f8c9b081730a16279c1a9892a80ab03640d7802b0506013c032828f127a0abc028805b0b2a001423e80550fc6140c9b04055800a1654240851f00aa016a032c0d900560a0c028895b00b616540028065024a120414d805587da38ec22e83890eba015214dc051000a165406c812508fa00ac141895b00b6000c0d787e3078a140c1ce936101be0abc49e412580b60144015828312b6019400193590b2a06bc3628533072e0fc41c493610a06199c28389590742491a032d3590b2a06bc21683f10a3e159c2b289b90d8a1de41a8865680a301442c3856114050146015828300a2243c02d8065071204942318461016209e634385aa824b00ac141812512ae01444878b5b12ca016c03a8005000638ec04a8855031a1ba4077812911b20e740fec95f0026170c966412580ca042e3f1805a80cb00ac1418051121e13fc27e84fb0b1e00ac1418003000a13fc1ce8051121e2d6c4b28065127a0d04040859509fa194402a84da80cb00ac1418051121e0d4454281fd0ef1014602d807500560a0c0028003035e081403292c5150a259404c809315b606642b484e309fe13e427e839d12b2258416481fd06e2049415780d9097e0ac4299873d07de1c9c3b2805102150496032805b040a2a1404c819903fa0dcc1b8802b0506000c00284ff073a13f44b082c909f2256456d819f0ad24b144b283450db6024c25e853307de25743b294470a6a226c47a827d024a03345f98ac483fb13f441b81af03fa274415441fd89fa20dc26281f597c616b2032c20500b600ac141806510f213fc0cc856d03ea0e220ccc09912ce15a41c4406580560a0c49e833d040a016c002810300ca03e48d3818d276a259404081990711020606c804f00560a0c0d784e30986131425f84f909fa13ec29989b712c2254c4ae8633010209e40fe8f73212a145c84442799ef2428428b909683fb0aec1dd883281030a6c80283bb201901960158283127a013c0028003035e019406d828f05262b6c2b6808103ea0e2427c84bd136e4fac80241f5840a016c0ccc6fb083a117404b4081a2e2016c2ca935900ee1372032c4a5009e00ac0d780651d6a3b9c761819904c21dbc2ce859b0f863b6c77191d901023b7a0ccc1af1d86013c1388e3080cb01941098ec50b363bcc0cc80810b3a3baa0ccc02b1dee3adc1418eef0a2e46044ae40818b2a00140018a2c80cb3af40248ef080b700ac1418005000606bc1c8806501024b8c0cc839d15b607d449e80db00b608a4487872d153e07f43f8405b872200ac1418003000a06641ce806501024b8c56d81f5127a036c02d883712a615a42ca81af08360e2427e8279121e42b49be837f062e19440d48c8c84f300ac14181990102016c2b4841b071213e44ac84fd106e000ca2c9375072200141ce806525c62b6c0fa893d01b6254c02781af04f213744c08ae305220fa476d838d12a909e64b085c10b2a18bc32885d112be08e422541f5872200ac1418003000a06641ce805b010220dc4a984f500ca4b8c56d8569035e4b1413c82af0c8e2594487862f12c20d142af82c903ea170420d90fd071220f427c912112b2197c5e5860d14ee074c49341f5833200ac141806504f2243c0d782af00b6020441b89530ad2000c19283ef073e2554299847305be0e344ac419981021294032805b0822013c01581af11de0664176849b0f260a3c8e1880b26ea106418d822927b9066603288ef0102129402d804f005606bc5fa828f03ea06641148365042e1f1c486880b055e106418d419983ea0194477804f17ea0a3c04084a500564dd4042880a810301941c8805b035e02042b8842b0452107c477819905c6126c0fac1f51b89107e0d7805b010210ac114857100ca0e4401582831256243c3968a9f0cfa07f61088ef0810301941c8805b00560a0c2ca8005000607f420f8ae308fa0fa4438839f0102255449589530d3a0e3c0248eba8d3b01940b7cdb3008a3ada040c05b000a165420f847d10e2000c0158ae307d20e7c1c881fd00ca23bc46e85bf04f20b8c04088bf071e2b7a040c49b00560194477804f01020bc40b78e02810302046e2449b809e00ac176849a883f107c002839103fa0194027802b05060e5c29983890d3a1b8c1428279109a0b8c495880b13f612b44cc88c5025a1e4c48a92bf101e37124fdc04f0056289417682f1209524ae002800312560e72426c06500b6107c1cb83890d3a1b8c015853308720a0c4778b4d0b2a06bc3da864f0ba21b341548823859a16a2225c44b253d) (ReplayFast.packedGroup 6 0x170402d8075000a000c3218961057a08d456d80950aba05c44a986ed082a203211ac02b05060154040864312c201442eb89570ba6257c22086cd0c5e17040028003058e20bc94f839c810300ac14181fd127a015431780510b82016c2ca80050006259432b86510db602041a08173121e086c1118305060e08d4045882f012221541ce89570bb243fc2d088d916460aec421824123d508d6015828312ca020448781fd0b2a0154328865709fa014402d825304ce023c1c484c7230d07f602a862f00a2170402d807500560a0c0028003035e09bc1b081fd12c208d49628a8512ca2b6c040855f121e43f4111883d10821d0415880d905520b3c99c839c83fb015401582830c8a07f44b2423584de0154028802b0506165432c864f046a4df42e8890f0472257a11ac05500a2165432c864f0d9a09bc02d802b050606bc11a81250552026416685d311b2090c4af423580560a0c4ab805500a2165432c864f0d96256c274826f0c5e170402d8075000a03641ad8953046a0b1c07d870f0a120e2211ac90f0bba08d42d188d8858f014402d802b0506174c045895f048a2152137c0550c5e01442e0802b05060014001826f12ca4b14322895b12c20b1c348839d067a45c406c84e900aa0144365862f0b82016c03a802b050614a41c4834512ae0d6c4a98b9d110d0d6e2aa83a702621f4425c434580a20d0e217805a858f00ac141805504de25943228961258a256c274805b00a21b34002834313ce03ec16380990126174411f85a8858f015431780510b82016c01582830bae174c4ab809512be08fc22088d9253a0b1a1a1c00500560a0c0018adb00aa09bc4b2864512c21b7c962895b0c5e01442e0805b00ea013c15a82cf05960e74495892704da0d0c487833d8bae174c4ab895f08824a7a136c559033e05fc39e91750e4e1e0c13687e484df015431780510b82016c03a804f00560a0c2ca8005000606bc35786db0102243c11181fd12c2193c5428adb033e157c1a390fd107a210488a91210e820ac406c82a9056a0b3c1658783073a249c1378a8e83fb014402d802b05060204487822300aa18bc2e08075000a000c0b9864713ce256c06c855703fa063c56d8347273507f6357805100b6165400281fd090211f428187e307da23ac22d85d883fb016c028802b0a663072040c6af00a2016c102843080ab014402d802b00aa292c218805500a2016c027802b0506165400281af06ae020406c82af032e24f42b68567051e256c8f384810d890206015828300aa016c0488957011621542218075000a000c04087d912d21ebc1ce817311b2258412084e0810300ac141805500b602444ab808b1496259402885c100ea001449e81fd1c760cf41c492bd12a602044ad86bd070e04c2040c02b0506015452589650682001400180ef01020e7219ec02b00aa292c02d8091193201420fed18d00ab0144015828300aa25940fe85d722c24cc20fec051028e016a02ac05100b601540a3c42f01310156002802b0506000c56d805b00ea06bc02a8147127a0abc06c82b10e7a1c9c3a083470db6067c0288351171a086c1558be301e20de40b982cb11b20e744b0892709ee224435f918b002623d444d885500c2080a0a3c02b05061abc028805b0c6e18cc4ad896109fa06641298267011e0e24085c56107e10156002802b0506000c56d83470abe01442e0805b00ea013c0d790fd10821d04158817d01b20abc49e828f00922fd2028c05b00560a0c002805112b6015408581fd028e1b444b2833d00ca24f408086371da616749618f0c867b00ac14181fd028e1b444b2805112b60cf451e863702e625a449e433d83fa00ac0a386d102160a0c4ab805b067a06341a28f83009241321a2c9651606170c094895e867b07f401581470da20a0c085895700aa3c8c0cb83571605051e0fe810b00aa00ac141805112b6016c0278595000a06bc19e893d068a259431b81470ace063c240895d0d363cac28b8f1e828f00ac141805102160cf449e81fd00aa013c00281af0202051a1a2c02b0ae61b4c1ac809883fb042c028805b0b2a07f419e86570ae61b3c3bc8098867b016c032818f024907f6317802b0506042c4ab805100b601d42ca8005000609ac4b286570c9e01941a9812501da0e7419e8a19232204a442a81fd11b10cf6015828300b6042c135896500a2256c4ab855500ea243c04b8b03068a43f441f87b90262254c2308507071109ae01586d716b64e62085c05100b600ac2ca810b04d6195c9be856f25fa0d6c4b386e3071109ae02d842d00560a0c028895b021624f41b589650c6e0cf4135805b0fc600ac141893d00aa01440278595000a06bc285850301fa11f434d8f2b1e3e14cc572436b8ade1b4219ec02b06660d0497e896484d700ac141810b12c20cf443c805112b624f431a82bd09d2016c027800506d60404048808d121e21540d28391046e09ac3f189270a0a2d3a1c8c1af1f2e3f641098fa684d71b7c139826b276d0dae0158283021624f402a804f035e051a19ec02b0506014449e8055009e00140d7810301fa051e34d80490aed042e02a802b050601444ad805b009e001400181af021602440468353024a243c42a92fd01da08dc4b2839d0db60d1419e82ab17c605cc16588d9006a258451e89270026051c1358cb6867b00ac141805112b6)))) (q (q (ReplayFast.packedGroup 6 0x2642ee805506ca09ac8d54021802e016c015834500b6049c0958021005604c4299891b0fc6138c089801713f6104402882c7009e04b448c91c3143613fc27e828703a221cc419891e825b11a448b85010a06169a095c021002e049c4fd805b009e00ac09580550ad215bc21988b51232248c40584ad09562f82095c01700562bdc093853300860fbc35484051055008602d842f002e049c4fd802100a20b1c015859506ca1714109812d026214cc095845310060e249b0850106d61cba095c1130056005c095882a8227005c027802b022504c6216805a8257005c01583b3101627ec208805b00060e8424190e311de10b4001839f08a20e840158005071227642828281025603ec57d893a825b00ac2b48533106e0fbc2288962824f005c015802100b6000c3f18ae3173a0fa41cf88dd024e24441c78912824f005c02d842f06ca10743f182c7009e00ac2ca8005035e1714109812708fa29b425f945d11de0abc1478950824f016c2178ae30fc600ac2ca8473092a140c140812b26c20dac49d402180a20b1c00b805b0056000c48e818d00421f8c571842f173a0fa41b2896d12f60e7c10988dd071a264424a8281025624d2010c01700b600ac1a2818d00b610b41638051123a005c4fd8131031a0d0c1b2820d02ce008419b805b009e00ac2ca80030a66268c3f183ef024e26bc97e8afb0da20dc41aa809311921d945c4894b025a22a41d08991050e2f74186854114f6122446e4127802e00ac33f8af31eba049c2ce88a911ba485c0b2418d80a2005c02d80990bba261402a836504d64a020b3c3b700a2247400b89fb0262016c027802b0b2a104441b83a913361e6425587ef0686059c178905326c210b44014167802e0d9441b841100a2016c01585951eb63d749b088030b9626e433f89a2826307bc00b412b802e013c015930502274e0479740518bda0b1c00b802b0256063402d80970136026417c88ef032a04c41c48051009e1654002836504d6193c08985ad256a0edc95e85090a022e741f2828512d20de416581670c52051c17d8a3103fa13c2089c0050f5e03f4089823e831b016c095809704b2005c17c88ef013206340ca813107120144027802b09f613e42628a85149617841b2847b0b5a096c0a382d3060a073e194815e828f073c49d412b802e0be4477805b032a04c41c480510416024c09584bf028d082e02d842f00b6005c17c88ef032a04c41c4805100561654002833d26c2082c1e28b9d01fa0d863d785ac84170e24105802b0a6616549b0801706ca016c046841107120b1c0278005000603f414289690f5e0b2c01a86b5114216b440583b70a022fe4872862902ca084c17d84f0867b005c02d841105f223bc0ca8131071201440158003094a13eca2c84c5098612fc46e880b13f64afc5f790ed091216b400b8365058e013c0e694291dae3a1217cc05b0262005c015833d08220be41a2d35910150cf6163804f051e036400b805b013214348b8819706ca0d4c23d42f9858e013c14780d900b606540988389002e1654002800305f2129425689fb078a2e7419e8099024a287a19ec05b01b216d4028802b0b2a06bc2179361055e16b42df808d0d750be6163804f051e016c0ca81310712014413792e1039a05b417c812a858f005c0278bf505da1e4a137c28f130504ae02d819500a204c404c8093028e005c015838909f6000ca2c88dd025613fc002826f01f20ac69ac84dc84df016c0ca8051026202642088093028e005c015838909f6000ca2c88dd025614cc27c84a5050616540d78285055e2eec40583ef0b6616bc2d68625039a269a095c389002e013c26284bd11de27ec09584270f25051e0158595028e17449b086d0828f0e2400b8595000a06bc3278147078a03ec4778267855e16fa0a3c5950c9e051a11ac23f0b5907f63a48af6828f00ac2998389002e00140d788a110161e145fc82af14ae044407d413180a2016c0ca80170056165400281af0b0e015404c8093033210dc2b7843302c24d84405878505360abc1b980fb047e16b401791c080ab015402d405180b604c40288055937215c41f840518262005c02a85a100b606540158595000a000c1c4850309fa142c2838051074211f41d9803b11ba27ec299880b03fa12b40a388ee83fb005c01583b31016013c4cc89a112d619fc1dd8cd3194d065622a8a5c828f05cc002818d031e051c1c484fd0a1605fe3348b1a828f118c0ca413180aa016c04c87e30103005c0158595000a06bc2c3850309fa142c33486d1114211f407d880b055e1e1202ac5a100b6051c02d8529002e00ac00192e90712140c285850700760e8446e80510bc20234253859d188d014627e802b000a232c525401780b600ac1418595000a014402a81fd01021b2c36680170a520e24098895f0ba202648b884c5119604f2098c05100b6005c2f1842f0bb9005e015828303fa014402d821b00aa020436686cb0b2a08d409e81730ba6257c098808b10aa01d42e0817f11b20014465838923064b3440080170e16254c8af84590db105fe3fc912c826300ac14180510102175c4ab823512b6155402a86cb0b2a07f4366813d127a170402d8075000a000c56d833f01c205fc39f87b90262254c28382438e1e0e2211ac02b0506014404085d712ae174c4af844100aa1b2c0fe893d0c5e) (q (ReplayFast.packedGroup 6 0x47c015800309fe0e240cc845508a2115c0c381410266247401c884f0602246c44a883505b2272c183843c809f000c04780370043160401c4017806215a4015859501f600842c6842308aa108422b84df02464df4343865105ba013c2538016824700ac2ca890f122224344278715002e0b7400a887280434d64010411386e60de4180410b8056024451c40218ad20e2427c84ff09fa165401040fb805606bc1578647287603ec1a4830106f2279a018c1af05c200c41578647287603ee02d81af0f0e0abc323805500564b142b4838909c613e407d858f035e0abc3178911123e21cc42782c9089a00543d240fb80ea004c08f8005011e02340608911124622d448b81430096018c52d891312661cec222853d0f560fda02dc1af055e191c02a862f00564b1403a8013023e00140018907007600dc0a5878f08ae27e448f8873124622d462582c914b62d4c33040558ad213fc028d439071100c617093590ad2004c0158595000a000c01884ff0712136426f845508a2115c1cf8051121a24fc4a5894110a64df404886e10ca225440a588b905ba157c239801105fa2512028c051006900c69ac80350ad2000c0188389084611542288457073e013c028c28f1f5a167482a404f800600dc13c890c80634d6401a84fd09f200c42c7890c806300c4047808d10e6036c45a403580563bec77682ef1e3100c62ca8003006e0086259858f121618a432d401799ae0a3c64a40138056000c0d7804f00b6005c1638021040a00c4208808f006a23bc1478051002612948e1880b13da108418d84ff055e00dc429893f10ee005402a401380a20b1c0278017006a23bc147805b004200c40478091082208140158595000a0ecc40591c3095a27ec0b0847d0fc61414009878f0b7d0146163804f002e00d4477828f0042016c0188091082208140158595035e0edc41b90e5101610cc4f68435100614249af8266806b008402d80310122104410282c7002e00ac0028035076e20dc08080fb050a142487289ed101500d602d80210062023c2088035040a0b1c00b802b00062eec4058051094a286c0e681d100720152028c05100b60084018808f012200ac9be8595000a040407d8b8d0c9e142c1c48253232243ba028c05b006200840488005086e15a4080835123221a3c2d54031804206bc018805102160d44089812309a62f8c2f482aa8247016c0188113031e0254085806500a2001407d82cf047e04e2089c02102160d4402889e70f1e17a2085c2c7002e00ac02883b1101600c4027811311de0a3c08582f2822700ac018805b000a063c08084c9230d014601a82c7002e00ac02881d100aa0f8446e859d00690146018802100b60144089878f0cde063c8e4411380a2044c09181e500a9048e08982c7009e005c02880210492020401891a711de0a3c10281bd0e9e1bf41db805b0b46007c04d91a2822700d400b805100420924015912d07c220aa040c2d914e5014601882c7002e016c03a804f000a237c04080510b82044c458833902460a14147829126d623bc3a08101108215ac87f88ec8247016c0188113012a026c040805107da0edc2c380350042081416380170056001446b812311de134440587510e92129402a802f01f5048e0108205058e005c0158595035e036415789e7037a4dbc36581730e9e202c327879d2519044e163801700b6013c0c7856d11de049414788d680a300c4010801706ca1de4094857300a1020646f803100420b1c00b805b00ea013c1b8837304460d440c8835906ca235c458805104b60a3c148828726d6235439e859f04fe4484474860d0cb900d600b804f00564e041b38af28027000c01a8055094e005c0158501173a1f6c4fd853308d22394442801310c1015600b804f0056334c2a48ca08063008402d8031044608141638017009e00ac02a81cd01020e2464c82b30daa202c0df874f0f3a044c32285a50cca190c179825b1759044e2f9802b0b2a05342d382cd076e4a3409e408180aa008402d8031044602042f680b1805617642d386690da9020601585950a0e168c1f284fb0bb219bc09e4055806201540b988a680ab008402d80310446086c001830500aa022c2868081071217cc8a38459171e2c42040c02100b6088c00281af010216b427e86690a160aac0b540818b2a001428392bd09f616a44b485d30c9d0156010805b0062088c00281af012a02041c4805505560aa4262866901f614242d6408188c2451a02ac021058e005c027805509fa19a42858b8d103223ba02ac021002e00ac2d485ad0ba602c2018c021002e016c015826b0062093409482c306e20dcc1a8809508c60e2404080550b5a02c61e98171173a1e14405405580420b1c00b805b009e0014343823f002203e405488ef02d20a3c2df889910ee253445c84f9061a048c3f989448063008400b805b000a044c0328779012a0dcc02a8687047e03e4058803111de0e242d384fd0b7d0156093805b04d6005c1b2805500a1049e01580170042044c02d8095024e1a1c05480430d51049e02d85a90b560204121411380b609ac00b836500420b1c027802b06ae1ba456181970d4e014402a82ed05de2bdc55d81d10d5216ec65392a7080101561638017009e00ac08981d10b5216ac283838907c6334c650405191ce23b42e188de8043005c02d80510042) (ReplayFast.packedGroup 6 0x144424290ce821f238c441801912d5042e2ca800502c21472039c5bf035e3254646807317fd02ce2ca86570cd21e9a039c1af191a323c009811f009e326c46b890d128e22e425882c5041e2fa434b406b8062000c01d8017082200ac2ca84a70b5a16ac03580930b7e08149be810b0baa32446478c9d0cae143c64b82ef0d0a326a035c455002600ac2ca818703122bb40394031800600ec01884a7002e16ac22a806b0b5a02cc2df8c8f008e3192059c5950ae229ac039c3890cae19b4027828103ad01ae2d58455035e005c1d98595055e016c0108389087217445844031802e0ecc01581af08ae2d8405f91ad06ea0dec3c3830100420e2421c85db0dc61b52010c013000a158c2b8814a802f15a400b854321de005e2c08021002e000c2b48013005600140d78031071211542288457006e51242bc85a700de05cc897837506f6066c02ac301251500c601884f909fa138c2c68021002e000c51785690026047c0158595000a0154a158011006e0dfc2d380b3009604a4039919f03360ccc1b8827d0c521ab4035942305f60fa4552815b021e25d2035c3c10b2a18a40098005026a4cbc031847f09ba23841d2812300d6033c3ac8917132e264c4408945163a08cc319878c819f24044f28917019e242a091c25101b6279449f894103ee11143d44073805615a401884fd00aa50ac2d381290006005c2c680370166012c0f1837f002213e40108a2f0b2a0014052807306e209f431486ad02464bbc997847f0b8e0c4457a8759008e2d0a091c4f909fa138c009811f000a051417d83e9154a049c0ad810f83ee043a039c013000a000c18289cb064205141f48072814b004c002814306ba049202ac03109f213f4271858d0042005c0018a2f0ad200ac1b98381215a044c169819b0daa079405f85a7014a013c05785ed09f213f42ca86290b1a15a421c80550976171a057c91110e60054427405582ee05d412d83d8806313f42c68021002e15a42ca84c10ca22ca421c4021802e15a40d782af0c8e169c22a831b13a9005e0098005000606bc00b82af0f0e191c02d805500420b340f389e7120e2a440964021835e005c05782ae802f15a400181230a76048c0188017040a15a4009802b0b2a00140018021032a16841c4865109fe1744576890715221c54096c371251500862b4896302460084001858d08ae046401b4123804215a409184fd0712115422887770b55048e010942c806300842b48123071213f4018942c825730d443b404f835e06a40278cba824b058c18240318ad2048c1c484ff0006241c018812482531744368403186e20e2427f8a91002600148da8030824b15a4091838909fe000c01d802103c6241c0098005060a0494190803180620512093c8810662091a092c56902460e2427f8003120e004c002814b006314b415840218ad2004c002800306e60de40b98113004200c4091838909fe241c548928a806300ac2ca89b50ca100860b9837300561654010865115da169a010c173006200844448877022621e41b985690056165436a8123111a0e2431984f9110216b416988750c52096c3099074804305cc01085ac824715a42c6842109bd013e0d781a91f023232010c11302e60de41b98017040a15a4015859505a6169c0ca8aed0712194427184f90c521ab401080a50352036c02781051dd2084c5d08efe81b730fc9bd8c84814b0de401581730b2a18a43568113056a253449e892512a225144a783090c2619ec29f8150809f00ac19a804f124a24ec49c828f052219ec795404f84b6033c4a24021835e0084027893d124e2564067866a809f00845fa802b035e31241778ee7020a39e2010c1af1db232ec0828e6c802f00ac2ca81af009e244400b8021006221cc052890d0246036c1b9817305a6044c48f85a71216243c576825b124619444d441238ad2153a06dc02b035e44bc1ba837b04aa0c04427890f002a312465d40a5835e0abc3c3864727fa16b202dc1130692279a010c04f122201d4009811f000606bc0088021120e00ec43988b509ea0294486805b06920b3415440a5867e036c4dd91e0804315a400184ff0712115c0104017802e15a425284110006286c0e6853b094a104400b8a1b039a470c02789110ad200c443980a508ae150a052c01909ea068c15c8075002600ac049884f030e113412080a50e0e1c2c393810d051e0a5466f8cc916ae0dbc18382e50602243a027c0170ad21294208802b0b2a000c9be808f009e470c50d8285039a00e40188757035214bc328404f8216143c0478017094a104400981af009e00c407d84a70a5a437c66040fb835e09242c7817303cd00c65298122802f00c40278017006210bc9ac808f035e03ec0918cbf0d0e129a085c09100260014085814a8063005c01581af122200c407d890d024621cc09289ed084210d418d84fd06d6247c49186331cee3b940828cc4824b06bc76e8cbf01b6005445a808d109d048e2b4802b0b2a13fc16e9103071227b426f837308464da2018c01717ea00ac0d7803109fe048c4f6890f246e3fca018c01717ea06bc54893590086356a00bc017002200c403a85690026047c0158003009e243c488812310e6241c27a8199116a13f427c891f122e0b245d08a671246296c39e91210e4e1e8c331810f091a0f0a089c02b0225048e03a85690026))) (q (ReplayFast.packedGroup 6 0x16543578657002604ec09a895b0b7e231477a8be11e050056009811f035e005c00a803100d60b6411f80d10246049456a812701c225ac42f89a112ee23fc22486db00ae04c42b18141027623144528bd50a8a2a741af84e300ea01ec14b80f282630b6411f885f12ee015c36d8449034a26642a88c230411038656a85950cae0b6411f83b3000a06bc098895112fe25cc4348909088a139c02b80e109022b82070c013023e050409d88cf115e15640708b6f153904c656a85950cae0b6411f83b3002606bc0a88637026204ec2778ac71ac104c62ca8005090204c20a8c5570db624fc429894111e611140d28057184604b2093c06b002a0b640934131835e1b1431b8ac703f6010c77a4125802a01ac16c8125024f0464068801500d60b6411f8031002e138c28585050aea0fa45a7877f12d6217c4d0899d131a24c44cc844d034a1b6c5e585350aa24a5a092c123002a01ac0098ad102760fba091c0d1002a01ac16c823f0062005c0158595000604940918b8f04fa04649218a410c52138c2ba86ad0efe267c4ce893110522b2a092c02101a2005403582d9047e00c400b8595000a000c228838909c6142c1e285050aea0fa41d08b4f0efe2664314896b10be26844ad898d1766113441641238062165400b80d10cae005403582d9047e0ecc0028003035e0e7c09181270906144c23e86c5026214f40ad812510ae214c222838d0c6e0d0461e815082b706bc362895112e618f41c6905d051e3c32092c1af0b2a195c1d98005090611f43628513024a24f44a9834102b504960d28513089214f436d85570de621040d785950cae0ecc002848308fa1b1419d815b127e18dc2fd812505de0a3c77a415b8aae1b6c54d87a30892069429e85950cae0e340ad857502a3054482e415b85ba00441e341518db6155c379884115521ae47869363207104c60d780310b2a005c068865707660014241847d0d8a008400a894112fe18dc3bf83890fc609ec4898981051e0bd2093c01500d60b6401881272486265a093c0d1002a01ac16c8127025b490c4a241278246005c068801500d60b6431b877f0231049631b868c824700c42ca801701a2195c00a806b05b208fc4a389a112b6082408ac85f12d611344bb8003073e004c08f85130a7a0e3408a88ff049e444410189e3065a24c445287eb133d045636d81a5005606bc02b823d0616361c6ac8d890d660a2a068c0150062005c2ca81af01670abc520864e815f0fd41c687ac80d716b45208014806300540188317002e00542b7803100d60dcc00183892916440a035c02b0b2a1b5c035813d011f0b3c4f3406b8a160b7417f8388806315bc00a8017005616540d782d900621e9c285806b055204f2035c56f005616541aa86530252169a018c01505b2163408c4015802e00540578457011e00c42b7834f016500c604781af00620054057825503ce004c002806b0ac615c40a2832101a22a448da40d180d615c42b18013000a05140578031062a4c92035c08f002e00c4057845707660e240358439016a3082035c08f00b6165400b8657035e005401880af04aa079c03580031522241c2df810b014b15d477a80431a5d023e0d78015006202bc12a81e708ae005c0098005000600841c480d1022a0abc0478305014a241c0a5814307d227cc19785bc821706bc08a82af0b7e000c281866d07420a0408540a5804209540d7819b264a089405241158b2a2c22047c0d1015e115c01081af002a00c412a81e7002e0ecc00982af011e0dfc2d3835d030e03ee2f68438811f06bc157837101a202bc22b802107120054018806b002e0ecc00185a10a0619b41d0827f01f6023c5b185bf0217171c59790b9131a251431b899681f70084009835d0bb6061c21c40d1815e115c0108389002a01ac00b83b3002600ac002800326fa4c840a5814307d20e7c059837106aa1b8c2df81290da2169c21785030cda4cbc13f8b2f11c2171c4c689450c7a42e2059c02b0b2a06bc154813d01661b52057c0150062005c0158595000606bc01b912d28560dd41bd87870602008405786570166106c36b40af802a00c40018037225a0dd4015837b060200840d7878704ae08c459980fb00d6005c36a8059070a01ca02cc003006e001402c804f015e24840018037009e2c8c12d830901a20fe40f48bf5204e40b49738ee881a325cc4b5896d0b8a2a8202ccb23121a24fc43b893d12a2214c4a5844d05820cdc18485c521f10056018801700561654001837302e60b3408982d30ca6008436a857501a21a3c02c803700e600540278cdd19f224f41778cd0802b02bc085893f10ee0054429410b9646042c4418845111221e411b811482171654329810b002a08dc4b5896f12a6045618491448217217c2a680df1e0501ce0018037124a24a443a8851002a013a02cc03100e6005c0b982cd00560dcc08980210b2a194c36a857505a60e040f280bf011a04542df8e411e063cac769827100b101ce0b9943880d7001400b8595090214b4009405985de249a018c017006206bc02c82af005616543f1842f0cd24d8202cc017006201ac04685bf00b2023c22b8075000600ec1d98013023e00ac0d785ad016601cc095810b021e1b145ff87890c7a0aec2758bd31e2e3bd47818f2b1da612a414682ef03a2236c46988b1077a081c384826d2362) (q (ReplayFast.packedGroup 6 0x39d2093c127002a000c01880cd00760dfc0e6805107aa10440098595000a0ddc07c84a5145e13e426284bf050a2f8c2f38371028609f431491b500c2238409689830cb5033609380cd0062005400291ad011a03e42d68129859a50aa093c0510b0e1634018801500260014001812709fe130c01b812928560b3407c8181174210e2096c92f124e242c47881e90eb104a601885ac824f033402885870b1a00c400a80130b2a00141d981250bfa0ddc07e84390ba2193c1b0412580a200c4a178014819b00c42d34051802a00c400980cd030a0142066c031019a044c09240cd80620334092c02100a1033601880cd0ad20142090c37506f60c02070cad306ea0c02066c0150056165400281010bce193c9b0814d0f4d00c600a80130b2a001441b845300621e9c1c4864f030a188c0104031906e005406c8013023e00ac2ca80050006142428092bd0bfa0ddc0c180e1019a0b345f181c90c5e193c5918aed006226744448993024a0fa40a0813500da111c09388ab2222518c49b40318026005441b85090bfa033406c8377000a4af4166818317c618bc01585950c9e2bb40708129006205041f285010a1244b45998121070a220417d814e82534b1c2808509002604cc09a83ef1502049c4c88959122e220447e8239066e0c2c3c6412787ca04865ce85010a1200ac2ca912d07ba0dec1c286290d5a1d6419880cf02410496963899d132626ac4d28865089e1392066c015000a4af428080cd0596048e0e7827c81e700ac18e8300819b20dc0028015257a004c28485fd06ee060c070802b0b2a033408985e70c9e2bb42d440e1805616540d7937d215a193c15540cd8a0216543148015002620dc28483770306001495e85fd005616a4576864f12d20de4356801701a2033402b80330fae238a068c33116ca18444c940578b2a193c314806b019a00cc02b8631123103362ca864f0c52256c51e8879066a3aba035ce83205609c47d24057835e015c7fc82111c19015e01582ef03663f7a019c02b20ea42a41779050802f24c4493892f1216231c49d893906620cdc29f8136802b005c0d782af0b2a005441b805b0042200c327835513ce00ac9b085d11045005e00a88370b2a005c32b86530ade200a00bc015106e00ac01981cd00ae005c2c385070aea04a42d4401780ae005c00a8453106e00ac3d383890aea158c2b88161004205cc2cf8a390bb601ac25a84af05ee1a8408d802f082e024c326903c80d7005422987a7106e015c2ba859f071200842b8802b0ac628e42ed81610066005c035894b12a224342e2869f1e362c342558f1280d700842b8802b0ac628e40b081af0c6e248c0dd84250d89015e0198017002a20dc02b88030ae2233476980f307c22df202bc033002e005441b805700d6161c5ce80e107ca03ca035c033002a114c41b802b035e0e242b18571004228e403585bf01a23b947698873123e13dc2cd81d1131d01ae00a845307120084089811880af005c00a84530056015c06683890ac615c40b0802100d6252451c88b9022600bc486809310a604b403d84691c4d03361f2801480af00cc4a68017002a114c41b8013023e00ac02b887700d60e242808b9d128a03cc17b8a4b12a2048c49e812512920fa409a844711320334186815c824b19fc23490a68247004c0158595028204cc5498a5e81e706bc7728ed303a2326a035c015106e00ac2b18571004216fc51c80d11219015e00a84530a12046c1c48113004100ce00a8453106e01ac46b85a501e615d40918057071215c401085bf022600cc08d4057802a20dc03588d70b4a03cc2ba812312a2005c4a685870a12015c43b82f7033602340488853121a08dc2d1894b0b8a113c94f40f388a600ac2b787a700ae1b52035c017002a114c41b802b00d615c4525838901e60494091c0d1024504965ce80e1914202060d781fb0d8901ae00b8015106e00ac04080e126fa03cc09185bf00d6270a091c015106e0edc20881af1dca048c8738f168247109445040e18026047c0028003102e1a8445a85a50ab20cfc0bd891f0e7a13a415e863515d1020600b8015106e004c015800501c2158c2b78021028a0c84180837501020344079c5750c6e169447640818b7e02044e140e1802e005422988370056200c1c4850905ee03442ba86350daa015c47440d1835e3bd47728981042610bc7914057835e0dcc1ba8056802f00542298837005616540d78017134215bc3d388030ca604f4094837306ea42d4471805787ca079a00bc015106e251c01581af0d5e005c06888e300ae15d4401859f0ae200844cd8a391232176c0dd85c51dc20a4c7fb4057802a20dc06888e3002e16543578657128e114c01581af01c2015c2848389004215c40898a39118a4e5c48c885f012606ec03d8df281c32664009802b000a05245498ac912620c7c19188ff133e06c433c8fe081a3005c00a88370d5e00c42d2857500ae01ae28480332795015e4cc85950d5e195c4a3802b035e015c4ad867f20f240841478f2a80af26642a885950d5e195c4a383410026047c01581af026616fc51c88c51dea3b940bd891904262efa018c453002600ac00281af02922b240a2811306f615c40f383e50711005e2ca8015106e1abc32b894708a606bc2b18803071215d428485011106263400b88a5019a3a4c61f8e76802f) (ReplayFast.packedGroup 6 0x54009800502860cbc37291b481c3089412485f4815f15cc2b280ae819b385c0239038805b00541f6802d019a15b41c4802109f623e2016c039024e0384010857501fe1654066805101620e240cd802d022a053c3144151826a0fc20a7c1cf002a09f41f682d30fb9045601586ad03a60cbc44f402d8aea1654328802b014e14243568317090e1dfc197832d005a2ae44ad8947131a268447c8114824f03840668013030a26cc1c440ff81c20334009800501fe049c0c2870101f9049e0708021019a03fc2ba802b236e165432880510162053c7958ef51e060bbc49390b90072049a0a7c0e10042033407f8575002a0ed401591b70b2a194402880b1035e00e41c481270a0203bc09293df029e3fec7cb82732039053e06d828f20ea09dc7da414d802a0ed401581af17ea1b147fd902105de256a093c015076a00141c489d90a02125428280fd01de04949ef868d002a0ed40d7866b04b609c45ca895a824b06bc78b900d051e419a077c015076a24941798ea520ce09c47e540e1819a014401080130b2a06bc07782cd01c203fc32782af030a156c1c440ff8ada2842077c595035e0aac4f380f70c9d0386015859506f20b2c31486ac819b01440588021002600ac2ca8005035e050c19786ad00720e240668a110c52038416582ab098a279a070c02b000a004c0588143065e1ab42ca80cd002a02de8eb80b6819b183400a8013023e00ac2ca8005000606bc327829b020215d405385bf1e563bd47818ee505de258443c895b127a2b6c4ab8a8f0aaa0a345a9817a816300ac58740af802600ac002814502960cbc180405180a20162050c013000a15941a7814a80a70a4c138892480a3005437280a100a2004c02984f906ee0dc41ba8373004200542ca8005236a050c40f8349069e02645c485bf0aea02f403e8dbe80a700ac1b886ad06e600842ca805280a300ac1b886ad06e60084009859503160e2405780150162004c0c380a106ea000c0288036816300ac1b8801303160e2401086ad06ea0dcc0d781e70b2a16b4057c50100a5028601583710d5a008400980a10316029c1c440a180560dc435680210026001405080a7071202bc0588143029646d429186e7093902c61b980af248600ac1b886ad014e004c0028349020213242b0849d028a1b9c8da40af80560dc435685950ef9029e2ca85050ef902861ba8373035e079c0508325071102861b98587023901b60098185005600140d7806c80430084039c50700b101b618082ab0296158408040218042142c02cc389007300549d28012806316747074021802a0ec401880210c3a187c0b98013000a000c01c91b5014219b41c48b8300b2018c030806d2412168412c803b060a51dc0c5806501f213742df8c2f009e043c3d9812a809f00541d8804f05e6325202cc015076200ac00181af006e0adc03d85ab289244b459985dd06ea08c418082ab0da6469c26e805900e50286332802080f700540098189012901b603180610b7500e60108003002a004c3368389164a00e401d803703c6014637280bc8073004c00a861f0042187417d866d07122c940b98005005600c401c912d06ea0c0459f4039800616ac8d685b10b5e01b427780ae806300840098005065e0c8c0a181490ace4882010c61f002a004c0158595000a000c0d786ad06e20dec1978323065a050c0a485670712141c27e850b0a0611f41d082fb07da1b942d780ff016219a43698227235604b453e8eac802b004c0158005035e00540188173004200e4028812500f6029c1c484fd01420ecc2fe837701fa1ab421c91dd12d2191461040a7814e11540d640af894e313a053c0210072000c028807b024a00ac2d8832d0d5a02841c48457006e0752050c031002a00140d784fd0cce19c203dc53900a204940108039006205cc00a8013000a0e2427e817f06ed01be334896880a301bc0108039000601442b4803109fa0e2422b803708aa08ba037c0210072000c0288569006213f41c48457006e114422a91b503aa01ba028c021007200c40b98015002600141bb80fd030a04d44b48a592475008601888370042200a01cc0310a160054009802b000a000c01c856901de0e2422a845108ae014403681430a7216ec19180e080a300c428580390ad20e24228845500a20cac2dd40518062142c01c85690712114422a85bb00a2119410140518062142c01c85690712115422880cd002a03bc22b843b02e6012c08e801100a2215c42e885909da02ba028c02b034a01449be807b048a17ac8cc80a680f726444d7896d119225ec36d855f18450146050814f119201ec48e40398062142c01c8389004300840288321024900e60a68003024e115c01c8451073e115421d8015002200c428580d90026047c0158595000a14e42dd80cd065e456c30f847d0d5a0b6c02593a90666060c5c6810106aa00240a7899b135e25b4464891d10c6139c36d855700f615f4384414f8d8217ac400870b0f62029c42b885d07f621620a6c003024e115c01c845108aa01b429c85bb065a2772093d2c10061049600a8013000a06142b18144819b114422a8031005614e430e920680a30054009802b000a0614010810106920c02018c1250062000c066803b03ca014400a80cd07aa00c42c3858d0026049c0c089d4826f0cc4068892e826306bc5118da90422))))) (q (q (q (ReplayFast.packedGroup 6 0x1784306828104ea22dc498814710ea037444b40178026140c1c48523093d00260108013035e00d4030828506a6002402d82af05520de416682cb002e06241c480570ab604da02bc4e30b2a189c31780690ab6015a034c02b035e3a447418e751d623994177896110f223640e8880680af004c2ca800505f6036c09a91b508fe01a40ce805680d3000c967405780d2015c015809d28f6020467b409d802a0ed4780906520da336c256810511050206034805728f60bbc667406980563ecc7ef82ef1f49005e0d782af0b2a4bac535864e8013018401a8021002a004c2ca8181002e0a840048625024604dc9e0815105f5015e01581af01fd00460238fa4801300d40308013030a03dc00b82a10c5e0e24271801501b200841e0850100ae0a04a27860d096600440048081131e220c43f887b111601a44354081878200544c388ab133a25bc4d880698aaa151c3c5405780c2005c3178013006a06141c484e3002a03dc1da818106a600842ca80030c4e0c64034809d072600dc2538a3100ad01a600a8061006a03dc1da80210b2a189c18c802b06a6004c0c280170c9e1b5c1c484e30302036400185dd00d200ec05791ad058a1d5c0868a310e5224b448588510de21a8a034c01500c200d407b83b5004216543138319002e18bc00981850712138c0c080d906a6047c00181292766095c0088037017a012c0b180570cb60b0460c810d01961cc40ac4057802a4f7c496893712520b2421f87a4802f004c01a81850712018407b8181004200540158a4b0f5e25a44a181130596156c2ca8627002a17840028003002e04dc02b89db11be23b42e4881680c300d40108015002600ac002806101b206140c080fd071213e42628a4b128605442ca8625050204dc17d81311d05018601a8021002600ac2ca80510a1e04d42b3838900c2189c0348653171212f4252813705f63a0c7588a431d224544754406980c200d402885670712004c09a92d9004200ac525808113f20bec03440818b2a189c00a83b50aea227c280831901a203bc06f895b133a267c035c9310c2200ca030c03500a2159c1c484e3002604d496c802100561654140815f0c1a276424a89f9263e2e24525857500c22f040a6802b01020a3c4ad899f134219ec83c406190ee25344a78951127a22640fb81f080a70cac03089de806b00541f88021002a004c2ca80030a1e00d42b089f913ee02ec1c48625050204dc02980b705f604ec07084c5097e0fb4540806b06a207d2035c281025a033c03540e18b2a008401a89f90c4a0a042878003017615841c4813700a602dc17d8015035e1e1c2d6878f0252026401b83ed00c602f205bc285002a12940158e831d623a448a880471d5216b46d484bf0f1e0262029c03513f200842ca8625050204dc00189f700a61ccc7324053804200d44fc80bb0ac20e2405b800501f21654312800313ee0a0409b801507621294009802b05f604ec06d8053097a171c1f6806b1502033c5ad85d30b71014e140801500564cc4019809900a6038408a8f0120ca383414c8084822b0384140829105de01ac49240e1835e03845fa40b7800a16542b08015016e004a07fcbf5203e03861778ff881b70cd443c40a58b3a416a029c02b20ee3ca40298fde80d316543288625050200ac03480db129a253c49e8951124a184433d8eb080d31654312802b035e2fd473a8e6d1cf20bbc53b4035802616541bb803500d216fc32980a50b2a194c009802b000a28242b28143027a0dc48da40698026165400281af01fd00d6010806900260ddc2ca8005035e00d402d82af0f0e050c327816306aa1b244e88304815f0a0400a83b511aa35fc32d4035804201a40098377002a0ed42ca80050b7e194c01a81430226282401c857507123c5c7208f031da61404138941b27bd00d62ca86530b7e0084034801306ee00541da802b0276058c05785650d9204f41b9827d0c4e038401a8a8681c300540d782f327be2cb41f991bf0cd5034600a83b510cd02be2ca86530b7e004c1bb8015076a008401580390aea0e2478b8ef51e563c0c28082ef1546254c1d3895a80d3004c1bb8595000a189423e8281015e01a42df865301c203442ba8f1f21723c9c86a8b1f125d034614080150056159499883ed21aa026403185c700fa2d0c59640698b2a1894140800508fa005400981af00b60abc3c381430c9e058c1aa830507da43540348063012a42b403e812d01a22d0c6f040af80260ddc2ca8005035e02bc07fc05b055e050c32791b506aa0de415440af80260ddc01585950b7e194c07091b502760dc419580ae81c316543298281002600140a1889f141215d2057c0af25ee15d205dc56125f502c600a80bb24ce0262057c02b1e563bd47818ed31a5e0bbc0fc88f480a300541f8402d8026001459f4021805a014405780b10042004c00280e102920cbc07f827d00561b5c16988a681ff00ac00280510162004c0708149065e1ab4010802d015e0e2436b85950c52140495d40e18042014401680af071200ac36b80ff002616540d780e106f204540c082a9174204f208ac0e106f600ac00a83ed00a200b405786d7035e08942d785dc81c300ac028802d015e1b5c00a83ed004206bc2d785dd01c200540158051005a02bc36b86ad004216542f88305022a18a436492ba822b0b4c2d440ff8162) (q (ReplayFast.packedGroup 6 0x48aa00ac3df07b5004e20889cc801319a41f285a6800b0bbc3a5400380060ffc00a83ec8007004c0028009005a00bc01980030202044453740038066005401683b5002e0024009802b0b2a00140018a410ca600dc01c8a6b006a0e2436a83c50a0a1424053802106e20d3c5a783a1081a050c1f6865b236a2a0403182f311c201f41488288806b161c9bb8034807300b40198009148215d402c8021805a165401980091482194c01081af0a0a14240538b4f026e0344077901d051e41d201bc02d0b2a00cc0048a410ca6005c010802b000a000c85681090232490c2bd86270b0e142409b9331062e0e842ba80b5029a03bc0519074806b004c0158005014215948a74033805a00242ca81af006602cc004802f02220162019c009059e00bc0098005035e0d54154811101da0e242b2814b028a013c2c9402f805a00242ca802f00660b74327865306aa023a019c02f005a00240d0811d0012142c28480b8805f00b40048013000a00bc2828389006a15fa017c009005e00cc881811b090d00ce2ca8021001200bc16e8625035e0abc016837302260b5416c8051026e15d467a8fdd0066299480e402f805a00140048013005e14241c48035830a0e0a017c009005e0dd41bd838100da121c1c4402f801206bc92592c10b5900b600484ff00b1005e0048015002600ac002801709fe0e242b68561013228e40a540178012004c00280170a120e240c4807b005e0e0c08b40178012008400a8013000a005c01c81730a160e242a5802d031201ec0a58099047e159401a8b8d148100d600a809900a601d42ca81af0c5e195c03283510eea17041548307064e036401b86dd009a015c01a88bd12e6254c33d86b68073005c00480150026165400281af0072194c32782cf06aa0aa48e68181238a47a42b281430eea0e240b18111016100e600a801300b600e40c380988073016c1a883590071016e00b800900a200e41678969053500e62ba803880a3004c015800514961b542b2814a8073008400991cf0072005c004859500a2256c4ce805b248a18944c6860f0065016e4ce85950c4e01aa028c013239e00243bf8058807300541da8989133e25c44a789b1074e18d40924017802a004c00b814107e1005e00a80170226002411a8094802f013c08980750012008400a8013023e00ac28583890a9601440c485a101320d2c51c87790ba630cc18085c1060e0c7c00b805b0bce036431780370dba013402b8035125222f44b988db007223da02bc0150026047c4c588c1125a237c01c88fa809b004c08f88c5134224c447f88e30073067c0bc8347057e08ec8fd4037802a26244b8899f006b139c1ad4017801200145284009804206bc0048173006a00dc2d0804f03ce169400b8a9115a616e200bc009002a005c02683f0802f015c00a8009006e168401a80b50bba005c009834f069a0d2401c91ab06ee16fc1c4866d1e41015e01a800902e600dc2d08021139616e2027c02b024100de01a80170012008400a803700720e2427e850300ae018404c8669009d018602b80030076004c015834b147203cc09d808080af000c01d8013005604cc0a08a930101013e002800900720e2427e803502e6179c07e850300c2000c01b803b002a0ec40d7919f0b7e013c253810f025602fc362824b17fe0e143d94051802a004c0158189012a02641a58a390ef2159496a403780e6002201ac01507e200240b9804d006a159c1c4803700de26ca01bc013006a04d400180090ace0e242818507002e0084034805716c6022c1b186e9006e129c02840578042002400b8035002604d42b3838900d2000c2818507002a00ac02b803b0cda19a42d0828114960bec8d58eac80af00840048017009a00d400981350ace0e240b980570b4213ca02bc5030a0e015c040c595035e18ac17d8051015e39d40e88e6480d3005401580690bc219a452540698006140c2838173002a06bc5b1808b0be200dc0f384a700a2015e336828080a3165431582fb190d00d6004804d02e6005400980050006050c1bb803513ce014403485650bc217642d0824d0b3e00ec182805702c6162a034c009009a004c1bb8173006a279c2df801700560e24283850300c201a436a810a80a30024026801306ee00d4015803907121b5c0404035802600140a1801500420dc401a809500a601448da40818a0e140c030810a806b0dd40098009009a0ddc00b80150056000c01a856506aa0d641c485bf0a0e140c03080690da217742d08b59007601f418140698006141c28183a10056199c3da8f291de60bbc780404d8ac2013202bc0090b42165400186570b7e167c5ac803b094e013a028c0630b7900d600480130a5a149c1c4850709fa0ddc08540178012183400b8009000600d42cc859b1cba01cc1d040358c1a00240108281002e00d44ca8615125d00d6004860d002e01841408035091a122c459800900c205cc02b80510ce901860098595000a11fc291804d08f90146004859500ae0e2402885610aca195a02bc0150006141c27e83b107424f7c83d40358c1a00240b9801314d200d41bb8969030a48ea00bc173000a140c00b8389093e331c33a40358c1a0a040048173002a004c2ca8005035e29a402d82af055219141b8835306a2050c0a580990bc246d400b80db08fa00d40ba90d505c62cbc48b4035802a) (ReplayFast.packedGroup 6 0x6cc0e041798b3a4232079c59d01e505de00684d482e705b49ed41718b3a39f2052c59b014904962cd8dfe8217166c78540d18b3a338a04fc59b1c3d005600a809d13d20052010c809004102763049218802b005404e80d1013e4dc479b409f8092027a068c09f013a0054059c0431a95027e04e80151f4101663ef8f36802b167400a853125be4db404f809d169a042a00ac125002a016429589e925660fc421680d101661674000945f138a057e0218d3681a32acc02c40b380b204944f4852b07e210b452c92b3002a16740008f5116e649b44f04059802a0274092859d1ede02cc4188f7f00b2034465240b3813a02cc96f936d0a62027c813859d20ae10140218d768167049400a815f0a5618244f492b307e22964216859d1ebe2dcc059415f802a02747b14125824a2acc04e8015024a4dc42ce89d71edd049604e859d024a4b7c9b68531013e057c2018e1082bf02742ce8125008e057a085c6f90215057e29892df26da027c2019032824b00540af8125008e057a0b3c4031475057e00a8dc5002a00fc699409f818e273a04ec09f26e202720aec06100ce01b205cc59d2061027604f80b9013a05740af80d31e65057e05c809d1c8602e404e815f1e6a027c1348017193e0eec24487fb02cd057e9ac815d813a02e40acc8a31e5d03762448e42813b027c4eb80b9013e02742ce88310dca2fe408a8f72813b02740ac859d1159027e0b9936d0806027c06e815d02e205cc44792df0822057c0218d4d04262cc44188d5082eb010c69841738172027c698804302e3057406e83a5013e119c0dc817125be4db42988411085a3e6c0b989e100e63b14256828f21c64afc13792e109061c840b6883124020f7407382af09ba1d546554173813e05740b88f9b0a623e74134842702ca3b120b8c09f01723cba0b3c8311e79057604f815d02e6027c021815c82bf3eac37c93fa81bb027c0af817102ce03745f3416782e2057c04f816725be10a45f3417182be027c0b88173808e34020b8c04302bd05ae134934c82d34f3c6ec4167813e02e479985990df23cea0afc09f02be059c96f84291f3d059e05c809f02be4d6479a415f813e057686e8dd4829f4e346e0409f813e051c04f814f0172119c0ae80d11062010c68a8d3518a24c6469e415d8172027c0a78467022601ac7238f4f194207445de829110623d6a04fc14f02ba059c96f84110a62223c2ce809f02d2030c0218d831ae634a4109815e82d31044a26816d0302010c6b981691a51027e73e902304e205aca2680c31dd60a3c256809f04bd05ae0b681811dd605a614784ad25c1059e0ae814f25be10a4058814f02ba4b7c214859d008640c20b2c1812899057605c815d0086056605c8a20813b02e49ac809c829f053c9b6840302b2291c02381618b3a341a0afc28f095a470a0a7c1590172053a0aec59d1a6d05660ac936d0806010c01f812082b716747024159808602e401f8dc482a316746e4414f99fe05360238d32828f100c9b6413d8b3a03de09e804701ed050601f8d72827b37dc01f8d66826b011c7024127808635ca092c04319fd02e609280b901a6049a092c049024e005409a8f9d1cb209a4092813b8dca2fe4208850f026f4aac86d8590826b02e40938015080e4c6c7cf41339bb64dd46ef41319f3e4dd47d1412d80820114680412b8f861e742558b148253122472c4127802a01249f74125802e32aa05cc015016b01140248dd4802b02d455980b5002a02e42ce80d3024701248194109853212d44c14105839a50a2077cf1d00563c7a05cc0b5002a034c02480b9016a048c07781090b3a0412084c83b02120a443b881d104be09c463f40ef802e09a44188e7d207209c405fd3af1075005605a811f01de0034202928f0ffa1c4400a921b0bca02fa00ac40507de149400a4123816a275c2ce8049204503be02480ee824316746fb411b8b3a415a08cc59d021504362018b4d2586143c20889c8816b04340208119009235ac29580b50b3635b208cc0490082043405c88311ade045e5a692c3022b143c20890e082270004449410f9afa00ac6bd410d8082167443e410b8b36421a084ced721da20ea082c831207103fe0218d0a81ef010c68340f38b3640da06dc11114fd02e602480b926b2036c4eb80ef8b3a03b60228df681b702e49ac80da81c316742cd8e1481bf010c6c240dd8e86149421483cf07920eba06dc0410092011468140d3880a1bec3fb4015802a485a068c00b112502f638b839a8173167405e80b9008236042cd8d8d019f1c5c16b40bd817202f2065c403102102f602080451a1102ee0238e0e8173275c2ce8049206102de2ce907c816b069c4ff40b38f9227d423c40b18b3a3602057c03f1ad1029e2cd9098814716742cd907e81431674842409d8b3a3db2047c411076e0082045c1e105d502062ce8f6e80fb09c412f40038006455a03dc0031c7101ce00180d280df000c661406d80062dfa035c003231d01a60018b6680cb000c54b406380064522030c0032311016e00190c2800f000c0034059a632393a02bc6b10c7d014e30193fe80a308140e68c21114e1abc32c863a809f308432592ae809b12bc01b4039801a103c8dd4037899e302a01ad35b275100ce0018596805f160c13e939c805b0414339402b80062ada010d2bb180a19645a240178006))) (q (ReplayFast.packedGroup 6 0x46e2122c0431a8d06560c0923f239d007600e824500b210440ca823c848b1b9411ec047008634020cac01f026e4aac3cd80470f82377404d8d9c826f011c634401f808e376200ec059003e082c0558411026e082c12581950eb6007465a419595ea3eec7c68fab1f7e39747e18bef042609d417784a503ce097209bc41d0822082c12581371f5e3eec6588fd51f220eec177821321ca430414286ff1fa504de208820b049604dc00e8cad18f632a411e848904261bac5f7828510b5007603083bb25561e543cc879b0f3e42cc37b87ef0eda1f04876801d1cb6026e8fe8bf8803b012c0c08075013608142e6927b003a040c2fe80f9094a0a148578a2b1cad026e0c0809324f2026c170801d032a098a09bc4111f1a3f0c109802b048d02ae0308181013247a402e80ab14e2050a00fc1810416007c3728411026e1d6c7dd413795ea2fbc25284ab0a423f742cc8240803f010c105824b00c206043728411085a007c7d78fbb19623f54955879b0eda4834893828501f2498c8e7401f8c1a09142088181026e08145b0801f18f612245f784a50956148465b401f80ea03641d283bb25561e543cc86f70fde173493d801d003e040c0e685fd284a129426b932709fa2fbc50584890fd104de0c086ef01260174526850f21c232dc09b8e66848b10440c082490489092e9b6853102b9092610284111f864df412382a70bfe03e49608650848f09042e78fc0848b060437780930482017486f850f149909067dd84ab1f8108f617082ef239a14c465c423b88ba51848f44235808e379202cc0591f46275c11a4239a6224324893405980b209047cd405980b2089e4df81938422100c5a681af14c623ac50a810587ba0e6a02cc0591cb201640828fa1022e3e9c9a58fa527563ea41d2848b277e3cbc9618079035e10445318bef21c610e42528ec5054e473a02cc9d7080604140c993ab26da01644eb823c8327089c4eb80b313ae010c6a982ef1a9e2d340c98d170a1e1c12113c10527a6275c05989d7020a4d2c0218d531aa20bbc25581ab252500de1498036823b060408e8383044e10b426b422783020e642c585df01f1085e2558c0a820b041410b802b04223f6408b8fce842f041410b802b04223e5c08b8f90842f041400a8217005608447f081171fa9085e10b8213020a00ac10889d7044e0bbc37582910475089e7da81171f5d041610b81051f263ec47eb8e63002a3f6c177827504c21da43b7840321661f0c08680491f9e4a4479c4105842e04147c581bd0806089c7cc936d0471089e20182ef04c21da43b790b30f8604340248f9125223cb2082c217002a04144eb8232820b085c12082ef042600549618b4d00f206bc10d84110a1e178c53186850b9a0e2411387f507ba19a487681050b59090e0248f308483275c117c0431a89085e7c4822f0056084410b422f9f4a3e6c00a840310223ea41d28e5904823e8410d8b5d277e122c7628f2f258601e40d7841114c62fbc21c822f0711090620192911e5e01040228d4301a6375211fc28f24e212b40cb423d822e08ee0218d5084730124796423780923cda0bac04902e908d60218d4c8467010c6a94231896a015a117c18107ba12941be839a844f3e9c021805b1aa1089620992248447012479e421b80021f4a108c4030421085e7d081171f4d084624b92c2841f499c8f4420d8fc6123c1f6404d85260132105c00f00c108261b681c6840f014c51341fd80c234a20fbcb0d156a191c04541e7850a473a046c59d1f2901c6046807083af4dd481a41d38b3216746a741cfa55e4cc460241bd839e09c40e94053a6b2014a0d6c5990b3a3e920cfc6b105cd053601f814c82cf00fc0238d5480a7059c9ba81bd00a6067c0b48603142d067e02981d7035a00044f4819f03fa07dc0f3419f808e3e240238f9d033e442a0fecfc3036316640018fde835b080c00084cb162e46548a58425035a14b40d888ea83c7011ca0a41d7808e07262ce859b000640da029c053037b000c0dd405380a625f41d281bd039204c409941c983ae374c6f281c91b5e031400341d783c6075c9f08007018e03140fe82038006042a0fec217051e1bac17881f483f7011c79741f9808e3e9a0fbc8c30b3200cc3018fa483eb16640018f3a83af075c00341f19f3a07a60248f3283cf230c7ce41e580923cfa0f1c0471f5106f60de85150b3a011c81a41bd80a625f400380c503c606f40ce41e3800e031c029897d08ce16740f1821711ba1bac1478047268d078e0228f42837b16746f481bd1b6d076e81d81d580923dd2029c0532216180c0b4405383aa014a098c0470261014e3928007018e0114029910a83af031c0228f3283ab167400380c7008e01147a841d384ea3e520e7ce5704e639d20e4d3631ba906f69b18df6821706f42ce810a837b3b442cc8ec88377029457f4051853247fc028938682d303840b441b18a1229fa0d7c403147d06b6187914a82d705ac9a8415587fa05520d4c5870d85069e20185bc81ab11cc06a41a5a7a23e320d1c59b1e4106860078006833f180c8b7419d8b3a38620cdc59d1bd106660ed8ab5244e4bca0cbc79b21661c743954195850a21220c8cd73002e33520c7cc5b00b633820c6c79b0366459a0c5cea1020e3a5a0c4c1bf0ec206da0c2c59b1de5060e138925f036d05fe37c903682f7) (q (ReplayFast.packedGroup 6 0x145c17893c28037007400d809d003a01640178059003a01b47d582691f5d01b600e801b00da09a42cc93e91fa101b602c801d033e006c03b806d01b24eac07e407780b23eec00e819f003609047e08077052607a472e81970ee64a2203bc059003a067c036c0492699006e00e80590036031c03b806d02523ea40628ec51f36031c79782f101360862094c12900f6031c0f280c706d206c404d8222836303142cc80031da101b606381f08037007402c801b005f3ef41348fce8037016400e819f003601241348faf1faa05ac06c93631f22093c125401b80b200740cf804900b200740cf801f1f7601b4799934d018605940218d47003632bc054800103c20a7c2c2401b803a016400d931109062e4414f802e833f3e741348fa080db01b41348fd51f5e09a47e982ef013601249a8409b896a067a036cfbb1f563f0c1208fc105de067c3588903269900760368fa3003a01240218f39025e3532036c01d12fa007402c809b00da3ea47cd8f9d02763b147ce83a51f4e12d40cf82f1035a3cbc30181dc80db026c0368dd5008a01b400e809b1e5e14b46ea803f17f2350a036c09b1f523e6c02c8f9d003a015c797828305e204ec0d8405780ae01b20d8c01d01363ea402c8f9d074a3e9c35893f306d610740208d43002e32ac1dd859916723e941f381a18c06125459041659d923eac7e193631f1902ae030805d001d026e00e80ab00b2026c0b24175896a091a0b2c24313d207941b481650066181c11141658d6205942878ad70c0605d41f84165904e0124759409b8156026c00e805902ca005c09481b10a5a0e940d08a7503ba180c9f841a1874a18bc0d081dd8a5a11fc24084f909be15a48eb41b193d208ca0b2c01d13d2026c0d88129003a02ac02c816503ba01ec76993631f2d077601981a18c0606820b2c165270906868eb817588224fe408541658a5a2fe400740ab8156005c11e80ab002e007403681748253000c9fd4101941a1202036c52d02c901760c091cd00da0c8402e83010696024a055c09b003a01640558101025204bc451419985de011c6e98de3026f084c8604129847a04064f481a100ae090c0f2836900923cb410986eb0b3243041428f3b1e7a180c33284cd0ca502ae05580470086228c0978d0081574e14024800f03ea015e29680568137007402c804900863ccc0978d4680af0574948401d803a015c7d18043002e353202bc01d00ae04dc7d040578156007402c80571f3a3e6c76284271f1239642449333156a4bcc1db8351042e04ec15640578156007402c809b01fa04a47638f8b095a00547db8057020104a60218129084e005c6a04129802e349a07ecec91f563e349b180151f85026e00e8129003a016404d801d0156005c0cc92f301fa0774112822b808e375a0eed2df03ba037207ec01725e6024407e8225956a0a140218d271a2e354c2448238833300740558199002e4bcc0488248842f2ad41688b9881234b7c04880dc815702ac7d0801d026f005c05940f9830203e2055c01d015604dc10b8f2e843304ec7d34217802e4fba09bc0ab00b200747ce8e59091204dc7ce813b805606b209bc007002e0e947d384ab08da1ef48598805044a37540c080f901ba0a1410b8fa8815702ac00e8129802e05d2080cfb501fb00ac9fd40f981f20404088802310de135a055c0ab02520072014c2a70dde509407e8519005250dc0c0822a8253005c1178007002e04a402380431a02345c0c0848901ba354c17780fd1a82084c3758285239e03e4252802316f22fba094c0470086340468b8d510302122425580dd08da354c3de87bf0f8a0bbc35890b3100a20843b893c304c21a0431c92350a222b3a07ec2a7284a00a407c40dd8a625132055c059003a026e00b824480ef1e5c79c401d803a3f3c6598077082201647de8fa325561e6c02187c11a9a026c7314077803a3e8c02186e51a99007602c801d1f3a3e8465580771d8a04a450e407780b200746558fa100ee3cbc0208d431f3a04ec72c4077803a32ac7d080591f3a3e6c03b8f89002a3ea405592ab0f3620240d6802b1f4e0a4410b40ab80b210442098dd500c202ac0074077803a3e8402c8f9d195601dc95587990f361fbc40485991f4a4f4c0158fa91f4e471c88c821680ef007420884131baa47148f482190dca162c060858d0419007602c801d00ee07a411b80fd00923acc06e8a1c80ef007402c823703d201dc07ec049193d01de03b84a5095603f40248f2d1e623cf400a82131e7e0da42cc86eb1e760a14a3f40fd80ee12ac25280491e7a0a9ca1280fd0b320b645c3802f1e7501de1dd83ab0f3601243e080dd08d9007602c801d00ee1e4400f824d026e287424480471b3909360238dae80ef01dc128824d1f5e3e44766801526c63f52126c24d045e094c21380431a81094e0218d2684a3092c1268faf1d9a4dc4127cfd505de16647e886e5005610448ed8fd2849b1b945fc84110a1e4b942cc90e11da200ac769424b8166092c02193d303a5092e12480430b3200ac6a742498086349c6a98d51095a3514123c2ef033d01de7dd8fab1d9212b403b801525be3e34208928927563f0414981971cb901de7dd8ec9095a3eac1d28fc305de4d8c0cf8f8d1f820a940218d471cba1b94208842d083a4bf494492e521c6065c2878b91050a17fc03b86510cce) (ReplayFast.packedGroup 6 0x24e00d8bf90dca143c20880ab01d5009e00792f3156a0874156821707ca009c3f1809480df008c02e9385004a006c037859d02463dba037d313241a024c9c280250036167446e908f206a019c037800e81274c4c90693850126019e203806681274e14012801b001e1674344859d11ba01bc7a89023005e40ea037c4ab156a0a14037826300e304ac3b7406f9ebe417c4d6890280bb008c02acb4d00f214ca00fc01f1f8d00a625a90ab0ec5008e014938500ba00940118fc70056029a011d385004a017414f82a5005200ac0378023018203e45a68079080606bc02a850f0dae295c1ee8669073616b406a8655050a1e3c049816d003601c46c78043208901c605a81a2804b10bc110802526290176014938500ba038c7e38a170c1601c405b40e380ba00a49c2801b142e182c03880c10dca101c5fc8411085a143c07180a101d716749728f0881c748340ca82a300cd03069c2802301f2003a038c05b00d6100c02a8717020901762178221218a03aa014c05d054a00a414f806f8dca101c5fc802b03fe16f461d806f02c601c40a140bd8056421a02ec05d0052016c00b8077017a167482a907b1d2a420c6708f05009a420205ec05b015701dc2ce86e517f21044287805f1e0e422484593f920ad017e97290e11e190176014938500ba149c0ca82a3053a017402f83e900cf07fc2de85bb142e17e4355860a80bf47a402f83ec805300a403b9385004603e4007805522160f749618b4d0806143c1cd84830932140c06a865b0c1606bc95a862f054a295c5768655050a0714049816d01c611bc3e2859b0ee2097c8324023a70a0604055806707d6008a033d20d270a003c033812d00aa442c1f483dd017a182a014c029018203e607c87e307e2149c10640f9a5e6087455a81e107ca085c2d68669055903060148077270a003c060805481df12641cd40c18b0e170488583dd169a100c961839b0822120c24c92070a06035430585e314ae4ad431782a5039a1b5c32a82850f1e024c0b680c101c7166c0778cef1d5241b413880e281832d34287809d08de1ef43dd87c50fda1d143b8859b0b9a3c0471f81831de501563f1858b13c20fb2014c5c1270a060405580c1005203e4151805506f6008e97981e1022247a41f68815004617f440d85ac82231f8c98583e5022103060c080ab0a4e4e140078067032a0a74151812d023a015420e837b0182024c0e2910b256a4884305412d80ce07742c6811c81d745ec04c4095812a51c41f840b5895a441204bc3231095009604b8025038d02ae0a5814506422e9c180408b8a661624216926880ef170400fc07712fa007a03bc0eb016a007c00a812d26b2022c7c480771f1608a47c880ab042a1be414084a1037a2c9a045c08b161a4f4c5348ab4825b02d4a2b80eb803e006c0758fb9002a05247c740eb816a006c00f801501d63e3a05ac12d00c600da03bc0151ba5018e0cc801f00c6005437c81a480c7018c0cc812d003e02d49b8807683330594031415d9f3a4f4c0d6412da6b2018e031801b2779018e00d801f00c600547c7406380363e7c7d6801f00c604b40accfb9029316649a1412d80363cd406987e080c720c4031406783020a9c2908bfd28e5018e00d8fc500c63f2c72f8fb9091209a4298938526da003c0ae80671d96052417093a080c7006c0698be6803f006c00f80530332007c031801b00a63e7c02980c703e1018e00d801f00a63e7c031810780923cd2031c01f020e018c007812f003d041e0c9801f803e06c40d48159025a067c06580451bb2041c02080171a01077e0238fa0833f06a49c48158825b06a40ac801f2712032c7998107002e04b20acc19f003e02d605a8158833f007c0cf81b18f6e3cc20cfc1a9085206c400f819f0dca003c00381070ffd067e2148f33020e067a0d8c7390353006c00f8199a80e3cd203bc00f232e01dc6ec40ab9cae12247c6401f815600dc0d8801b003e4ef40cc8fa11f123e746ea8427007e3b146a18b3b13e106660d8801f046a011c0b4802b0331007e00d93bd003e4cac04581a913dd007e00f803784563e6a00fc1b100364ef40f2801f19563e748cb800f1cb22fe437289ef0a4e2cec9ad88a11d8a3e9c2528036803f007c00782ef17f2101c372803313de143c2938411263e0f4c0d4935b114216b42d3860b094a077c2f1878104fa18b434c8683103a20943f687c316ea11c46ee401fa32e007a0f2c2351f5106c600d93bd02cb25e48fa40ab836207a40558429265602ac21481651f5e3eac134819f800e1b940074165815607940cf80c3020e05920f2c0ab000e4a1400740ab823e006c7e68f9f1f1e079410981f11f8a3ee47d684271d96397c2448fcd1f3e0bbc055850f0a4e1bac867822d050a099428d869913a606520f4c1b126b2006c7e28f9f1f7209a40f481f1802e2f9a0f4c01b1f723f14134938503d23eb47cf82ef1cbe12240078bf90a1e164486787bf0a3620849a591d31f9507a69ac8fcc83cb3eb47cf8f8f26c64b2a0eec20f238906c610d801b00b62d3429381b117ce3e7a0d8c4290e360ec41e58388835711dc90c4111822200f20b9c4b526b9055e0638017099a4b440c08a34829f102c0ab406d8ef601b2096c12d029d04a641d87210e1903f61498736813b4b0c20881ab25c901de01f8d4680db4b940b992ec805f)))) (q (q (ReplayFast.packedGroup 6 0x2d401e80b70b3a038c9e9802b1c3202ac177877113fa368a071c0e313ae03fa071c9d7022e4d2c0218d10816f030405a859d1bee00f405b8dfa818302d400180470b3a030481989d7012103062ce803d016a03040159039007e359c372811517f10376961840300f2106c1c480d587ba03ba060c0b5007a275c08b934b007e35ba05ac0b502d2166c02380b50b3a40da05ac03d015e0e940a3806a815f02bc05a80c0819f48242db82010d5903066e2804319fe275c0a840b5815e02d4060804904220482060c0b5015e00f40248dfb024202de08b934b1c0102d60578049024902be0578045008e2882057c04513ae0532055ce111076385a01ec03d013e028603b8130813f01dc0994081808635d201ec03d010237e4018c0431a12275c018409b8c0604049d84081810200f44eb859d008e40c204bc18b04d23a5204ac40525210206023803d015d01ae0d780792586298c07d403d807a0204023803d00d602060b2815a80d700f403589d715cd01ae01e81650b3a050201ec03d010201ac04a859d13ae4dd41778e13115a368c4fe876b17f220844f8850f26b6474c70b4095808605940b0406b810201ac0b2819c8103011c01ec03d0b3a05946fb404d895e4d7201ec165007a0134103403d80a607dc58681e1156a0f5c9eb80f501e200f42d58017187101360b2806b009a16740eb404d8b3a40ec665803f1ace39f40228f5101e600ac4f8903916760134775406b812a02049f3806a81031be404a8081013d0256040816527a605a2040c04700d701ac0ae806b02ca3e7a035c06b02ca0202048c03f1ad501ae9e9853680b3009403d800e804b003c4be80250b3600940078193012a003c0358193004a016406280c700a61674001809111ba3c2c0bc80a30136424a035c025001e064c035809580060292035c00f0326009403580918b3a000c848406b8b3a003c0c98059012a02440358f70812b167402980570a5a475c5a680330822180c0bc80a31e164fe4849402580b20092048c003001d016605b80b4804b003c029801e801f4d64007401380ee3ec2007c00f016e004c00780ab004a000444981188027003c05b8059001e004c10d93d3037502069e980f280df006c7cf40638c020b5c352943f13b10166007801f0026016410d93d30145016600f801304364f4c02c405fa6923c2a02cd3ab04d2166c84880591e160a4c095876f00fa3a6a02cc59b0186018c02f4025a7a6004a011c01b1f59003e9c28025001e02ac011801327a60462011c00f270a009402d8013169a033c05585310b3636440208f7c801f003c02c802300c6004a035c04901e5018e2cd859d009205fa007c0590046003c009937100d5003e009802300b24e14007806b07d614c406e809100c6061c90781d90c0a270404b869480d7166c37c805e80c70374048818122f5017e2ce8f7080b3008c9c280250026006c0ac402380264eac02c9385004a01ac01180130df2166c0198b4d080601e4287868b041a069c0f9805f20ca045c83a405f87ba0e6c241850308de4ad43dd81cd0e8a012498281b680b3004c9d59385004a01ac011801300b21be42cd8f87022e3dda02cc06b00b60244037402380b23f1c0318fac80274d6401180b701c6004c0558a27002602ac071805f0092020202fc0130156038c08d80230026038c055805f0182025405082ef0f9e026c1e840c18186494a02fc013113a02aa02ac0771f9d00be03b8fbc80274d640608023016e09a400980e3206a408c81d903100aa3d442cd802f206e4d2c81c405584d2030c73e8eeb095a03f4082401381aa030401180f901c60154134811f00be4154009935280bf030c13482ef00be3a54782827104c22fe43b7850f0f862f449ab9081269641fa02fc0c304d22fe4372850f0822017c972934b021503e606a802304d2038c84181d504d2030c787801397f2004c37240d58182008c05b826901aa03e408880e3206a408c7a89031005e04162cd8093207103e606a80c1004602dc08280e3266e09a407c8269008634dc6c08d87005e360a082c0d5004609a407181da81ab0304011826901aa0414071859b012504461348001112640ea082c0d50046030413480e301f3010c2cd80eb8056361206ac023018602dc13480d501d6044c81a9039204639f48188eeb095603f2075c023016e0354134800101c6010c6b981fd1b02361c0ba8d8281c7044c01140d58046030c060826901aa3a1c821903b20a640bc77b82710526271c12f40d5804609a408980431b110306011801f016f08849808c1d085e026409f92e90d8d02d601293848157006c7e2406f80de0604104406f839638941a98208803f006c00f4023a6b2008a02ed3d504e21c62013c4ad1209008e0139385004a017400f80230b3601bc053c02b207d01be2cd802b00923dda02ed385004a017400d80270046166c037802b208d0256015811880df166c0158adc80bb009c011805d270a009400d859b0b3a01bc049c02b206d01be02d802b1ada01047ac405d804e008c9c280250036166c2ce805d005601247b8405da70a009400d859b004e008c02d8b4d0806027401581af15560e6c2d19425008634b2013c023004e01565fc86e5085a14ca013d385004a01740138023003e16747b680411b01009e011806f270a009402a80270126006c2ce80ab2109) (q (ReplayFast.packedGroup 6 0x4c649248c930ed21dbc402815902563c120acd375161a4e2c784414b822204bc9a28467001d04be088859d02d50446088812f04d2167401e412f82223c149ac80451b6d044608880491dd5044600881110b3a3b0c00d80671d9a0054078411184d23be42338111001e3b6a088c01502163c3c015851705e2434478640958422025206bc12f27c63d12039c01502960564298813302224dc441886f900b616640a392df0822401406b8edb00e603da06bc0d723a9052e0ac8015028e3fc437c808c826700540ac814b0b3a04ca088c0150221052e00a814b0221007600e8f9a8297006c4478066822b3fd41348ff0822304540a586f900b6166408a814b26b24dc40a381108297014c007411582b23e3c0a38114821304247e2406380c610240a54159a75600920aac1d1016d054e00780431ab905460218d58829b004c7f940958b36016a046c59900b73fac0248f951e92016c77181510b3a400c86a921709060edc1e6900b26660254809405b9e92030c7f5808d2006016c0a641519fd605360218d5e82470f74091414ba80217dc0314149808e01b20a0c01b1f1d01e69cf903080db04646f481411bda01b40a180791bd6045c0158df280f301b40a1811900f237a20a2c02b028737fc0b4804313ae343a0a0c0670b3637c4108819a827f0fa459b853282773fa41348fe48247100c09140db818a12fc06d4139a02209a48004135818a0682054c0a90e2103c603d8c1d0a3e03c2099c847028e3ffa098c28f00ce05ec12f40e5801e3e22017c0e5005d04662ce806681f7046407d40798e3601e2096c42b274904a600a9082824f45641f741258056407a08ac59d1ff904466ac803f1bd101e603c89d90ea5043e21493752656480c6724013802616740878135003a4a14093810f803a05dc08887390039004e00993750039042603380531f9e17bc7dd4105a6ea014c02a401d803a16747d6808f803a1674033801b011e0054217802b0092033c798408fa7f60072040c4ab28fa1fec5f7808f0f79007600e8135008e00744eb810480db166c033401d803a01b400a821b20aa417c02180491ae64d4c40990590462417401580a480db007410d8faa803b01b400e808120ae4154052802b20ba0054095874f016a4164a14804303a20642040c10913ae0202084c1090b36016c0218117021d042602189d71aed00767d58fad003a1c8c1174021896a4e1c94d81090e9a0edc2088020821b1e743e1810c815b000405680c5018e3074217931508ea147c1fe811480db000c0dd806d0b36100c94880491ecd01b600a806d0045048e249839a8243117c753411da6ea384c9dc8f08813f031404f411b8946276208ac11513d502b686a8493012a10143f18a07142a02b4388408b9ade00fc700408381063074a38808a8233011c689411587460e841ef89e0820304046b341138086360207ec4af01f90446023810580863412080c0411ea103fe024815e80c338fc0308e5281f735c401f8e02810710bc98a8c1d0106077205ac033085e30742358c05040a15949988641016903e696092bb1402229a013c28f004d027e266809e81eb10a406e409f8c06027c24040dd81ba0fb2067c0cf07e103c621781ce81df34ec0158d3c81c700ac6cc40dd87fe0772067c527039d0306015902c816f0a3c3a540afa6ea421201bc16f008e00da050c18d2339027e2ff81528107163411d40578186015a035c01b1f8d01660078f90802301640084025804a0042007c00f0021019e033806b1bba25f4041806700d6000c6ee408380ce01ac6ee80531bb6006c036816880d700440338dd3002a019c0418dd90022374c0358ddb1baa379404f8d9d0912375c17791230056378a04fc06702d2020e00880671ba60054033806b1bb6020c01581171bc5020e033806b0106376a035c067074a027a033c0a100ce077c03580af17f21b94287841121c207e2035c02b016e00440d2806b0182019c00880151f21030600880b70182045c7cb40c1906201aa05bc01500d502d685b88a680d7006c041806b016a06b402181d2816b09147ce409b8856229c4018138810701b400d406780a64eec03389bf0036019c108806d8bda06ba035c5ed080e033a033c0471f3a00cc30181ac807b3b340298eca806f01246d6401180d600dc03580111baa01b41c5803d013637740338082813700440358dd504d2005c11e403d802201ac6ea806d0716020c01e8067818e14b404d8168807b0044035803d0036375405a806d18d20eec1c58ddd04d2001c11e8d9d09124ccc6d7821f241a05a40158066816b01ac03680110df24f3a041c06b114501b6008806b1bb237544eb823c802301ac008806d016a1c94063852d0136011c0d6406d80d602d43928011000601149ff4011807a01ac06e80b703be0044023813a80230044023826900363b1410f920d000e00fc0338d42802301b4015801080db09a406081f900da020c09440dd80d602d439240b792fa00f403580b5016e4f4c008c5990021030602281fa816f4f4c7dd80451e664b7c20888311f8212ac57a8bee816b275c03580af808e4372055ce8500563a0a048c047012101ae05580c102b602d4057803d074a051c06e806a816b02ac060815b0156030401e859b1c1a0e9403c92c30872055453190cd0c36442a047c805011d02ae05a80030182) (ReplayFast.packedGroup 6 0x3560698093080e4a444eb859d11a2055465140938126019a069c01501a600540c980030b36167406f80f281a7019c078801a807b00f4113802d1fc9033e28f820c807b00f41138043005a356201ec03d00da019c4eb81e28153011c7f2403d807a0234049c813003502362cd808c807b014c06b80531ab6014c01bc0431fcd002e2cd8093207d001e00380670b3a00f4003800b000e00da01ec007007a3bac01bc9bd006d00f608c8007800602a40038f0b0b363b22003c03d183a147c21791d7262a001c39183fd13d500f6001803d01530e2c085403d807a006c05480030b36010c78580d31a5902a62ce80ce807b119c054803c8017011c6db4007800e002c10140cf9dd608440c240a980a602a2049c59d042240c2027c09300cd00062cd8015028638fc75680f90066013c00040c98b3a02547f240c79d62166c73440c580263fc2061c053015f053481240ad802e3622054c59b0b3a3c541088f048133005c78693191925025e20180d48127166c0a1408d8006016a000c00119b1021e000818e807700045b440178002005a01ac59b00b608444eb8d5c805f00ec01a8227005e405a01ad00f00761ce401a87d2807700ec80340858dca037203ed2df019d01ce2c380da80bf00546d5405581fe0402028c00d029d01369b18012807716747cc403580da003401f8d62800f0004003402f9f32166c0928117204100b6001808c8053003c7c740018436000200cc049005d0006000802904d2004400c90051f1a166c015805a803300040148269002200d48038467003204e4016805f095e091c09d403580220004014826927d2016c2cd8f8c805f01cc7a14019805200440008467027600a4134801100020544023881300d9000610d802f0032086c017802904d2397410d802f000200b40148467012e00b401d805f051e00a42cd80150e9a1db412f8265101200bc10d826908ce3a7c74d804d006a3a7201dc21b005e00b402f828f005209a40e1862100330004016802908ce025c9ba8120800300b402f828f005209a402881c3038200043b7825f03663972000c1cd040a017c01484ad005a0a3c13480010f3a1c7c1d592891072039c1db841102da021c0818019013200ec638405180be00a4256802d051e09a43a7874d0f3a1c7c3e1876d07564a241dc8839262211c412f84ed087e154c29a8619012500be016805f051e00a401784ad00a21d3c858873480a300bc028801b00be00a4016828f095a065c1d6841127b10146016802900be08fc14784ad032e0eb421f846701b2032402a84ed010a047c134807d01521da43b783c7222642c43e187a11072070c23891750aa650ca017c21b005a017c147802f00fa1da485881c300a24dd4014821b002209a49ac82de80a300b402f828f0052086c017807d0ed242c440282690252028c015908101fa014483e40a9805a017c147947a805f00a41348fb926ea00ba02cc067183a007a02ac02d00be0a3c01484ad2622438c3de87c50822444c858877101d2070c94a8130805b086c01640458086355a016c02904d2119c8118013001e0452014c055005a004c0148053003a016473d402d8052014c016801f00ce06ac60e402d8b3a011402a8015005a00a40c98e7c805b00a4063802d0152012472140a98092015400a802d0052031c02f8e5526c6230c2ce93a71b3602b4725402d805a00a40338053003e25f4078408f99ea08446744055802200a402a80c727223cb202ac055004a00a202cc59d011d015601480c700aa00b47224055809239ac016c59d008900a6061802900be0364064933b0b3a086c74b4029805a017c06c80c900b20a3c09980551faa031413187692162201401485991fa201440158fd2805300a47dd4059801e39c402c802d8b3a02ba014c0450052017c14780a91fa24de43b490b100aa036406481c3038208140e681470066308445386410c1500a602f828f008a02a437c8fd5018a098c3b48805216242cc0168cb128ae3f140e081cd07c200a45468fd2805b011403b810900be0a3c1318769222600ac0168fd2818b0bbc7d040a980a6007c0568066808b02bc047821b008a031c0088676808b017c1478bbd03a2031c2cd804500063dc2022c001009201040228df71ace328c20380a8811f02bc10d805320aa00447f8808f204502be05780c3801e3fd40099026815f003c057821b1ffd02be13880af0436005402f828f2116097c2cd8769210e42c4402802b211205cc0289084815f017c00a821b211641ec8199363015d017e02f821b01864d1402493468187086c02f8111018a16741ca816a80bf000402f84d50222030c134805f01da3d4402380431b924a1469b40ed84d2017c024935901d904be0248f4280bf09a4097815900be086c30b4093976e1f9a02fc0150296056402f82690222030c049821b204640ec46e851721a1024e02f801502b209a410d8e7d204640ec81c93bf0125056602f82690222030c10d8f5080bf052c02f8269025e0444061804904363d0a02fc21b002609a408880c30092392c799801504e2166c46e826100be1dbc015812b0e25052e134814b00920444061821b1ed9052e134821b206104be08880c5001d009603d8024823743542ff86650235044610d812f02223c34015810a822304bc0888e371df2052c76d8ec904e2005478793450522))) (q (ReplayFast.packedGroup 6 0x1dbc3b390b10f861d143ea9429040a07ac0db8265000200a40bc881302d100a62ff8665273a464c32940018002009e028811a80030044004800f04e2166c0008ad8800b00440038005001d007e4eb80198012166c2ce802b19cd00560038047003200242ce801480330024008800f000e0bbc023859d003206cc0da80b7003e084c3af9428803f00242ce817702390066008800f0012001c17782610ed21d9c8588745003206fc00dc1eb036d0066003804702ee003c9428c1a802b004c0b292851c31004e00a800e8023003c0098006801f004400c80098012275c003800900ee019c02194411a990026001801f001e002400d8f8c803f000c00780091f1a000c033800f0b324d6402d80250282035498a86f90bda000c09f401b8006003c2cc805b0006019c007935900560504217807c8013002408280250126000c05980068013001c033800900364a14122401b800e0024012809304890026033802700364e24033801f085e4c54096848f0bda002403e401b800e000c0098427002a019c0139359004a006c049842f0b32020c0168ed0804f001c01380250092001c009801501aa3cfc28782ef0b32434479d802b1e79009e003801300ce009c00a842726ea10a479f8eb31e720bbc95b821321823cf2013c049000d00860758d86803b000c05e400b81420eaa003c00b000e019c03b8fa3006617b400e80250b32479c21a86491f4a0c4c2ec92b100d1007600380771f46007472c800b0912020410c401d80060072005c003001600760038fa08017001c7ce8003000e002c0728003004a001c00e806700de396400a80cb00b21c8c655850f0106009c762400b800e002c00380768017002c7d14007800600d40128031001e00640178007005200542ce8d672076332c0e880f3005640e402084ab00423d441058eea806b00d42ce8075005e00a407b4035805e16749ac8df6806300c40178ae6806300bc018802502e2000c0178007001e0064138859d01e600ac05f9038806300bc0149389027900be018802b0052166c017804f007e35b2018c029000e05940128117011600be001800f0032059401280070196043408b87470b3602ac01781d1006207cc0db827101820132018c00302ca00940078019000e0054086874f0196045c014859b005e1f54102809d080616ec52b812722fe014c779402f99a200ac6674007800e000c0178dfb0b36014c823402f80060244014c003001e00644eb80f30b3a005c66581d1005640e473e93092045008645d80210d6240d200cc0190b3a166c7f2805b00a601b44eb81668033010c00c8029250a0522014c59d02ca356200cc025005200c401a859d006e0064017403785de166c02d8e6f13fa1dbc095802b200900d6018859d018900c601889d7008900c6012802913ae00c40218d188063275c2cd805b006200bc17789fd021a1dba018c40326da018c560909c805300a402580030b3a00d47ff40298006054a012c003001e00940148037006100a601280030052003c2ce89d71ff900c60128d5a8053000c0144025804a00ec018803d00aa3ee4a20801e80ab000c00980151f9a0bbc7e284270b323b2c7e4802b1f960a4437582050426221c035403d8062004c01e82ef002a16742cd8129213e014e02a92c2807b004c01e81d1016e166c0218049006216740298d8d1a7234ac6c0808500ab025c3f140538b3a004c4eb8813014641f401582132182420201ec04318b616744eb8ce08063019c0238030807700940dc8f9f199a166c05390411cfe4c640574025804a019c065803b0b3a02ea01dc02500ce032c05c4025819601e400b80cb004a3ee400f8d490b3210bc0208fc91e6a00b6015807c804b010c0584023813601f2005c067086a480c7ce40079452000e003822700a601e400380530016000c2ce8be68017000c003822700a6044a001c007004a030c11380530096000c7dc8ffd00f6420400b808726323a52001c0030232008c5fc4007805a00ec0338007001630740678135004500b601d82270022014c00e802d1fe100ee113803b007a004c573403d844e0724005897d008e166c0788003028500ee008808c804725f407880cf0076014c01e8022809b004c92e403d844e029201dc97d01e2002c09180530146007a005c01b0b3a004400d803b00160324003859b00b6084402b812e8017002c00d803d000e00ec00d804d0422275c024859b0086015c69d404d802a001c01d804d0092015c7ba404d800e00ec005801b002a01242cd8043009a027c7b881571b090136177859b009a339409b808e809b0124177800703a2292402b8f728077006c008800700760054026806500aa0b7c70c82ef2182038404f8e1680cb37dc02ac211009d013600d800b0076011c01ec03d002a064a01ec015000e332c73e859b263240dc04f90388077004411380a900d9002e00d801100160254008800b1fca010c00b8d588017002c0038011002a032c16f803d00e623740268607099a027c01d404d8dd60a44066403d8016032c003806501ed002e00b80070196015c02a40078022001c01e80d3009a035c029800a81af001c01e80d3009a012400180530146166c20192911eed013600a80531f3e019c7e6804d00d63074296810681ab019c60e801a81a700f400380d3002e024c203929113ae005406a859d03b5) (q (ReplayFast.packedGroup 5 0x1c00780110002002c02380430006003400282911c2e275c688400d800e00240078003001a011c02181d11836275c6264003802200240078003001a002c2cd8013052200140e8801519de014c67140158022001c004800f00160bbc00990c104260a4400281d1021e009403890d68027001c0018001001200440078013001a012494286e517f2275c01284110a1e42246748e9d1ee64b9486f81d1013212940f38bbc802700240038001001a166c02180150026014c6ca40138022001c0048013001e002c17780430522435c86080050ed2084c0e890b1016a317a00ac007000200240078011001a002c0218c591b0e07441488004801b002400080130022003c003800b05de010c00689fd0ed242c400a80cb002e361c05a886d2181005600380470086005c0658d06801b001c02180cb002e347a005c0090b3a001c00780130016011c02f80c700a63a7a005c009002600042cd859d002a003400590a900a6425200ac0070012004c2ce804701f6275c70c400b800e0044007800900264c64024800b194d003600380130086032c056400b800e0044004800f00260004148930904e245a485781cd2632008c67940018012000c009859b0002002c01590a48017001c0018043001a000400589d71a41002e008800f0012001c177800b03a209c44fe87690ece42c43a2801b0fa9003600480010b3a166c00e400b8012000c000800b01a2001c001800b0002010c4eb8c5c80030004005c017001216742cd8007008618bc06580208003002400780070c5e0004006859d0016074402180070012166c0238c4d18b2014c630400b80120044007828f0b360014005400d8012001c02380490b36010c0068025000e0024021859b002a004c0018007008e18bc0a280830056001c007800918c2364c0e894290b3a1d3c0868020802b00ac696400d801218bc077859d001a33f439c8d28801b03d458583cd1a0d002e00380130086038c6cb40018022001c0078009002a00942ce800d0016007c0e8801904e22ef4142800104c207bc0f681888033004c4eb8e9e801700240038011001e166c2ce804700920a3c256800b0032074402e807f077e02dc3de81ef05d24c448e58a370a6a12442a9817d0dea1f2a00cc0090026167401c8cea801b00440038009001e005401282ef004e0a3c05b912703a21da43b7801921661f0c0068088804f001c0088009001e007c0e88005050a0bbc2cd8049000227f4014800d004e0182014c00700220024177826104ca27f40168007002217fc177866513a600a432886990f7e1abc4108680805b00242cd87328003003c0038009008e007c0e880490ed2) (ReplayFast.packedGroup 0 0x90b3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43018 : (runProg 6 (evenMask 217) (s43018,get4 s43018 0) p43018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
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
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h82 h85 h89 h101 h110 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s43018 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3831,Z7593,(R u65 Z21 65)⟩,⟨(R u118 Z1141 118),Z4854,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z1954 101),(R Z6390 u82 82),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u113 Z2924 113),(R Z7116 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u5 Z314 5),Z4094,Z7739,(R u5 Z314 5)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5077,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R Z2135 u97 97),(R (R Z6753 u74 74) u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7231 u74 74) u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4350,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5267,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6887 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3385,(R Z7350 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z761,Z4622,Z761,Z761⟩,⟨(R u96 Z1652 96),Z6061,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),Z6992,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3613,Z7473,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3869,Z7632,(R Z166 u3 3)⟩,⟨Z1193,Z4913,Z1193,Z1193⟩,⟨Z2010,(R Z6466 u85 85),Z2010,Z2010⟩,⟨Z2988,Z7143,Z2988,Z2988⟩⟩,⟨⟨Z375,Z4158,Z7796,Z375⟩,⟨Z1396,Z5147,Z1396,Z1396⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6781 u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R Z3182 u54 54),(R Z7258 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u5 Z620 5),Z4414,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1548 96),Z5459,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R Z6910 u74 74),Z2333,Z2333⟩,⟨Z3430,Z7392,Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4690,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6130,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u116 Z2672 116),(R (R Z7042 u74 74) u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3652,(R (R Z7505 u82 82) u85 85),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3885,(R Z7658 u85 85),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1218 32),Z4932,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z6585,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3026,(R Z7186 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z405,Z4222,Z405,Z405⟩,⟨(R u32 Z1425 32),Z5201,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,Z6811,Z2223,Z2223⟩,⟨Z3249,Z7306,Z3249,Z3249⟩⟩,⟨⟨Z660,Z4478,Z660,Z660⟩,⟨(R u32 Z1579 32),Z5744,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),(R Z6946 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,(R Z7412 u89 89),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4738,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1840,(R Z6222 u74 74),Z1840,Z1840⟩,⟨Z2787,(R Z7068 u82 82),Z2787,Z2787⟩,⟨Z3703,(R Z7529 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z287,Z4030,(R Z7698 u89 89),Z287⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5055,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z6728,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3077 u52 52),(R (R Z7208 u74 74) u82 82),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z531,Z4286,Z531,Z531⟩,⟨Z1466,Z5228,Z1466,Z1466⟩,⟨Z2241,Z6839,Z2241,Z2241⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7328,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z697,Z4542,Z697,Z697⟩,⟨(R u32 Z1629 32),Z6022,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),Z6969,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3525,(R Z7435 u89 89),Z3525,Z3525⟩⟩,⟨⟨(R u116 Z1025 116),Z4773,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1860 116),Z6313,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7092 u82 82),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3759,(R Z7566 u82 82),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3855,Z7598,(R u65 Z62 65)⟩,⟨Z1151,Z4863,Z1151,Z1151⟩,⟨(R u118 Z1962 118),(R Z6402 u85 85),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u113 Z2936 113),(R Z7121 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z325 u3 3),Z4110,Z7752,(R Z325 u3 3)⟩,⟨Z1368,Z5097,Z1368,Z1368⟩,⟨Z2145,(R Z6762 u74 74),Z2145,Z2145⟩,⟨Z3135,(R (R Z7238 u74 74) u89 89),Z3135,Z3135⟩⟩,⟨⟨Z587,Z4366,Z587,Z587⟩,⟨(R u32 Z1520 32),Z5303,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6892,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3395,Z7358,Z3395,Z3395⟩⟩,⟨⟨Z765,Z4642,Z765,Z765⟩,⟨(R u96 Z1658 96),Z6074,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z7000,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3617,(R (R Z7489 u82 82) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z181,Z3873,(R (R Z7639 u85 85) u89 89),Z181⟩,⟨(R Z1197 u85 85),Z4918,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2016 101),(R Z6494 u89 89),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z2996 u114 114),Z7167,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z380,Z4174,Z7852,Z380⟩,⟨(R Z1407 u89 89),Z5163,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2200,(R Z6793 u82 82),Z2200,Z2200⟩,⟨(R u118 Z3193 118),(R Z7275 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u5 Z632 5),Z4430,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1558 96),Z5592,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2337,Z6922,Z2337,Z2337⟩,⟨Z3436,Z7396,Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4706,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6153,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7050 u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3660,(R (R Z7511 u82 82) u85 85),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3982,(R Z7671 u85 85),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1232 96),Z4942,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6649,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3037,(R (R Z7191 u74 74) u89 89),Z3037,Z3037⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4238,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1432 32),Z5208,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,(R (R Z6818 u85 85) u89 89),Z2228,Z2228⟩,⟨Z3253,(R Z7310 u82 82),Z3253,Z3253⟩⟩,⟨⟨(R Z669 u69 69),Z4494,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1599 96),Z5954,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2373,(R Z6950 u82 82),Z2373,Z2373⟩,⟨Z3498,Z7420,Z3498,Z3498⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4749,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1845,(R Z6246 u85 85),Z1845,Z1845⟩,⟨Z2807,Z7072,Z2807,Z2807⟩,⟨Z3710,(R Z7536 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z293,Z4046,(R Z7704 u89 89),Z293⟩,⟨Z1310,Z5060,Z1310,Z1310⟩,⟨Z2084,(R Z6734 u82 82),Z2084,Z2084⟩,⟨(R u116 Z3086 116),(R (R Z7214 u74 74) u82 82),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4302,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1477,Z5239,Z1477,Z1477⟩,⟨(R u48 Z2248 48),Z6846,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7332 u85 85) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z721 u110 110),Z4562,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u32 Z1637 32),(R Z6034 u74 74),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2432 112),(R Z6973 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3555,(R Z7442 u89 89),Z3555,Z3555⟩⟩,⟨⟨Z1044,Z4778,Z1044,Z1044⟩,⟨(R u101 Z1899 101),(R (R Z6355 u82 82) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2865 u52 52),Z7097,(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3763,(R Z7571 u85 85),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3860,Z7614,Z141⟩,⟨Z1160,Z4889,Z1160,Z1160⟩,⟨Z1977,Z6433,Z1977,Z1977⟩,⟨Z2959,Z7130,Z2959,Z2959⟩⟩,⟨⟨Z346,Z4126,Z7766,Z346⟩,⟨Z1375,Z5122,Z1375,Z1375⟩,⟨Z2162,(R Z6768 u89 89),Z2162,Z2162⟩,⟨(R Z3152 u117 117),(R (R Z7245 u74 74) u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z600,Z4382,Z600,Z600⟩,⟨(R u32 Z1530 32),Z5333,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2301,Z6899,Z2301,Z2301⟩,⟨Z3417,Z7363,Z3417,Z3417⟩⟩,⟨⟨Z770,Z4658,Z770,Z770⟩,⟨(R u50 Z1726 50),Z6110,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2485 112),Z7019,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3639,(R Z7494 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z186,Z3877,(R Z7643 u85 85),Z186⟩,⟨Z1201,Z4922,Z1201,Z1201⟩,⟨Z2020,Z6534,Z2020,Z2020⟩,⟨Z3005,(R Z7175 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z386,Z4190,Z386,Z386⟩,⟨Z1411,Z5183,Z1411,Z1411⟩,⟨Z2206,(R Z6799 u82 82),Z2206,Z2206⟩,⟨Z3222,(R Z7291 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z645,Z4446,Z645,Z645⟩,⟨Z1570,Z5658,Z1570,Z1570⟩,⟨(R u101 Z2341 101),(R Z6932 u82 82),(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3452,(R (R Z7400 u82 82) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z894,Z4722,Z894,Z894⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6185 u74 74) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u118 Z2775 118),Z7055,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3677,(R (R Z7518 u82 82) u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z3998,(R Z7685 u85 85),(R u5 Z256 5)⟩,⟨(R u96 Z1241 96),Z4981,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z6716,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3047 u115 115),(R Z7198 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z478,Z4254,Z478,Z478⟩,⟨(R u96 Z1446 96),Z5215,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2233,(R Z6827 u85 85),Z2233,Z2233⟩,⟨Z3258,(R Z7317 u82 82),Z3258,Z3258⟩⟩,⟨⟨Z678,Z4510,Z678,Z678⟩,⟨(R u96 Z1603 96),Z5970,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R Z6957 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3506,(R Z7424 u85 85),Z3506,Z3506⟩⟩,⟨⟨Z992,Z4757,Z992,Z992⟩,⟨(R u116 Z1850 116),Z6286,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2821,Z7081,Z2821,Z2821⟩,⟨Z3721,(R Z7549 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4062,(R Z7727 u89 89),(R Z297 u69 69)⟩,⟨Z1315,Z5065,Z1315,Z1315⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6738,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3094,(R Z7220 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z548,Z4318,Z548,Z548⟩,⟨Z1485,Z5248,Z1485,Z1485⟩,⟨(R u48 Z2255 48),Z6878,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3335,(R Z7339 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z737,Z4582,Z737,Z737⟩,⟨(R u96 Z1643 96),Z6042,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),(R Z6981 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3561,Z7450,Z3561,Z3561⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4785,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6364 u82 82),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2870 118),Z7104,(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3822,(R Z7578 u89 89),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3864,Z7627,Z161⟩,⟨Z1180,Z4907,Z1180,Z1180⟩,⟨(R u101 Z2004 101),(R Z6454 u85 85),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u50 Z2966 50),Z7136,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4142,Z7791,(R (R Z352 u67 67) u69 69)⟩,⟨Z1380,Z5143,Z1380,Z1380⟩,⟨Z2176,Z6776,Z2176,Z2176⟩,⟨Z3158,(R Z7253 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z614 u74 74),Z4398,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),Z5416,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2317 u37 37),(R Z6904 u74 74),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3424,Z7369,Z3424,Z3424⟩⟩,⟨⟨Z774,Z4674,Z774,Z774⟩,⟨Z1756,Z6118,Z1756,Z1756⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7036,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3645,(R Z7500 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3881,(R Z7650 u85 85),(R Z190 u67 67)⟩,⟨(R u32 Z1210 32),Z4927,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,Z6557,Z2028,Z2028⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7179 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z398,Z4206,Z398,Z398⟩,⟨(R u32 Z1418 32),Z5194,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2214,(R Z6805 u82 82),Z2214,Z2214⟩,⟨Z3234,(R Z7296 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z651,Z4462,Z651,Z651⟩,⟨(R u32 Z1575 32),Z5716,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z6937,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3460,(R Z7407 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z936,Z4734,Z936,Z936⟩,⟨Z1820,(R Z6198 u74 74),Z1820,Z1820⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7059,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3684,(R Z7522 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z267,Z4014,(R Z7693 u89 89),Z267⟩,⟨(R u96 Z1247 96),Z5014,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z6721,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3052,(R (R (R Z7203 u74 74) u82 82) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z512,Z4270,Z512,Z512⟩,⟨(R u96 Z1456 96),Z5222,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2237,(R Z6835 u89 89),Z2237,Z2237⟩,⟨Z3262,(R Z7321 u89 89),Z3262,Z3262⟩⟩,⟨⟨Z692,Z4526,Z692,Z692⟩,⟨(R u96 Z1607 96),Z5990,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),Z6961,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3512,(R Z7431 u85 85),Z3512,Z3512⟩⟩,⟨⟨Z1021,Z4768,Z1021,Z1021⟩,⟨(R u116 Z1856 116),(R Z6301 u85 85),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7085 u82 82),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3739,(R Z7562 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u5 Z303 5),Z4078,(R Z7732 u89 89),(R u5 Z303 5)⟩,⟨Z1330,Z5069,Z1330,Z1330⟩,⟨(R Z2130 u97 97),(R Z6748 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3108,(R Z7226 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R Z559 u67 67),Z4334,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1490,Z5263,Z1490,Z1490⟩,⟨(R u112 Z2269 112),Z6883,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3352,(R Z7343 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z746,Z4602,Z746,Z746⟩,⟨(R u96 Z1648 96),Z6050,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),(R Z6988 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3589,Z7459,Z3589,Z3589⟩⟩,⟨⟨Z1101,Z4810,Z1101,Z1101⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6374 u82 82),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z7109 u85 85),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,⟨Z3827,(R Z7585 u89 89),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3832,Z7594,(R u65 Z22 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4859,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u118 (R u101 Z1956 101) 118),(R Z6393 u82 82),(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨(R u113 Z2927 113),(R Z7117 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u5 Z315 5),Z4098,Z7740,(R u5 Z315 5)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5078,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2136,(R Z6754 u74 74),Z2136,Z2136⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7235 u74 74) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z4354,Z565,Z565⟩,⟨(R (R Z1517 u85 85) u89 89),Z5271,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6889 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3392,(R Z7351 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z762,Z4626,Z762,Z762⟩,⟨(R u96 Z1653 96),Z6062,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),Z6997,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3614,Z7484,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z178,Z3870,(R (R Z7633 u85 85) u89 89),Z178⟩,⟨Z1194,Z4915,Z1194,Z1194⟩,⟨Z2013,(R Z6481 u85 85),Z2013,Z2013⟩,⟨Z2991,Z7154,Z2991,Z2991⟩⟩,⟨⟨Z377,Z4162,Z7828,Z377⟩,⟨Z1403,Z5148,Z1403,Z1403⟩,⟨(R (R Z2188 u74 74) u110 110),Z6783,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R Z3184 u54 54),(R Z7262 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z621,Z4418,Z621,Z621⟩,⟨(R u96 Z1549 96),Z5492,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2334,(R Z6914 u74 74),Z2334,Z2334⟩,⟨Z3432,Z7393,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4694,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6132,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u116 Z2673 116),(R Z7043 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3654,(R (R Z7508 u82 82) u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3886,(R Z7659 u85 85),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u32 Z1219 32),Z4933,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z6641,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3031,(R (R Z7188 u74 74) u82 82),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z443 65),Z4226,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1426 32),Z5202,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2224,Z6815,Z2224,Z2224⟩,⟨Z3250,(R Z7307 u82 82),Z3250,Z3250⟩⟩,⟨⟨(R Z665 u69 69),Z4482,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1580 32),Z5745,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),(R (R Z6947 u82 82) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,Z7413,Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4740,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1842 u52 52),(R Z6230 u74 74),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2795,Z7069,Z2795,Z2795⟩,⟨Z3704,(R Z7530 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z288,Z4034,(R Z7701 u89 89),Z288⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5057,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6729,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3078 u52 52),(R (R Z7211 u74 74) u82 82),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4290,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1471,Z5235,Z1471,Z1471⟩,⟨Z2242,Z6841,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7329,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z705,Z4546,Z705,Z705⟩,⟨(R u32 Z1630 32),Z6026,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2429 112),Z6970,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3531,(R Z7437 u89 89),Z3531,Z3531⟩⟩,⟨⟨(R u116 Z1034 116),Z4774,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1863 116),Z6314,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2840,(R Z7093 u82 82),Z2840,Z2840⟩,⟨Z3760,(R (R Z7567 u85 85) u89 89),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3856,Z7602,(R u65 Z65 65)⟩,⟨Z1154,Z4865,Z1154,Z1154⟩,⟨Z1963,(R Z6404 u85 85),Z1963,Z1963⟩,⟨(R Z2942 u89 89),(R Z7124 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z334,Z4114,Z7753,Z334⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2146,(R Z6765 u82 82),Z2146,Z2146⟩,⟨Z3137,(R (R Z7239 u74 74) u89 89),Z3137,Z3137⟩⟩,⟨⟨Z588,Z4370,Z588,Z588⟩,⟨(R u32 Z1521 32),Z5304,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z6894,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3397,Z7359,Z3397,Z3397⟩⟩,⟨⟨Z766,Z4646,Z766,Z766⟩,⟨Z1712,Z6076,Z1712,Z1712⟩,⟨(R u112 Z2476 112),Z7005,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3618,(R (R Z7490 u82 82) u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z182,Z3874,(R (R Z7640 u85 85) u89 89),Z182⟩,⟨(R Z1198 u85 85),Z4919,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2017 101),(R Z6506 u89 89),(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R Z2997 u114 114),Z7168,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z382,Z4178,Z382,Z382⟩,⟨(R Z1408 u89 89),Z5173,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2203,(R (R Z6794 u82 82) u85 85),Z2203,Z2203⟩,⟨(R u118 Z3202 118),(R Z7277 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u5 Z633 5),Z4434,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1559 96),Z5603,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u101 Z2338 101),Z6923,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3437,Z7397,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4710,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6177 u74 74) u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7052 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3672,(R (R Z7512 u82 82) u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,Z3986,(R Z7672 u85 85),Z247⟩,⟨(R u96 Z1235 96),Z4945,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6697,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3038,(R Z7192 u74 74),Z3038,Z3038⟩⟩,⟨⟨Z471,Z4242,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5211,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2230,(R Z6819 u85 85),Z2230,Z2230⟩,⟨Z3254,(R Z7311 u82 82),Z3254,Z3254⟩⟩,⟨⟨(R Z670 u69 69),Z4498,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1600 96),Z5955,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2401,(R Z6952 u82 82),Z2401,Z2401⟩,⟨Z3500,Z7421,Z3500,Z3500⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4751,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1846,Z6253,Z1846,Z1846⟩,⟨(R (R Z2808 u51 51) u53 53),Z7075,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3715,(R Z7537 u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4050,(R Z7714 u89 89),(R Z294 u69 69)⟩,⟨Z1312,Z5062,Z1312,Z1312⟩,⟨(R (R Z2105 u9 9) u33 33),Z6735,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u116 Z3087 116),(R (R Z7215 u74 74) u85 85),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z541,Z4306,Z541,Z541⟩,⟨Z1479,Z5240,Z1479,Z1479⟩,⟨(R u48 Z2249 48),Z6847,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3320,(R Z7333 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4566,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1638 32),(R Z6035 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2433 112),(R Z6975 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3557,(R Z7443 u89 89),Z3557,Z3557⟩⟩,⟨⟨(R u5 Z1045 5),Z4779,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R (R Z6357 u82 82) u89 89),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R (R Z2866 u52 52) u54 54),Z7098,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,⟨Z3764,(R Z7575 u85 85),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3861,Z7615,Z158⟩,⟨Z1161,Z4904,Z1161,Z1161⟩,⟨Z1996,(R (R Z6449 u85 85) u89 89),Z1996,Z1996⟩,⟨Z2962,Z7133,Z2962,Z2962⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4130,Z7767,(R (R Z347 u67 67) u69 69)⟩,⟨Z1376,Z5132,Z1376,Z1376⟩,⟨Z2164,Z6769,Z2164,Z2164⟩,⟨(R Z3153 u117 117),(R (R Z7246 u74 74) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z601,Z4386,Z601,Z601⟩,⟨(R u32 Z1531 32),Z5342,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,Z6900,Z2305,Z2305⟩,⟨Z3418,Z7366,Z3418,Z3418⟩⟩,⟨⟨Z771,Z4662,Z771,Z771⟩,⟨(R u50 Z1729 50),Z6111,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z7031,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3641,(R Z7497 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z187,Z3878,(R Z7645 u85 85),Z187⟩,⟨(R u32 Z1203 32),Z4923,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,Z6541,Z2021,Z2021⟩,⟨Z3006,(R (R Z7176 u74 74) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z389,Z4194,Z389,Z389⟩,⟨(R Z1412 u89 89),Z5184,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2207,(R Z6802 u82 82),Z2207,Z2207⟩,⟨Z3223,(R Z7293 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z647,Z4450,Z647,Z647⟩,⟨Z1572,Z5666,Z1572,Z1572⟩,⟨(R Z2344 u110 110),(R Z6934 u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3454,(R Z7401 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u50 Z898 50),Z4726,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6193 u74 74),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u118 Z2776 118),(R Z7056 u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3680,(R (R Z7519 u82 82) u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z261,Z4002,(R Z7687 u85 85),Z261⟩,⟨(R u96 Z1242 96),Z4985,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R Z6717 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3049 u115 115),(R Z7199 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4258,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5216,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2234,(R Z6828 u85 85),Z2234,Z2234⟩,⟨Z3259,(R Z7318 u82 82),Z3259,Z3259⟩⟩,⟨⟨Z679,Z4514,Z679,Z679⟩,⟨(R u96 Z1604 96),(R Z5974 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R Z6958 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3508,(R Z7425 u85 85),Z3508,Z3508⟩⟩,⟨⟨Z1010,Z4758,Z1010,Z1010⟩,⟨(R u116 Z1852 116),Z6287,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2822,(R Z7082 u82 82),Z2822,Z2822⟩,⟨Z3733,(R Z7550 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4066,(R Z7728 u89 89),(R Z298 u69 69)⟩,⟨Z1316,Z5066,Z1316,Z1316⟩,⟨Z2110,Z6741,Z2110,Z2110⟩,⟨(R u116 Z3098 116),(R Z7223 u74 74),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z550,Z4322,Z550,Z550⟩,⟨Z1486,Z5258,Z1486,Z1486⟩,⟨(R u48 Z2259 48),Z6880,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,(R Z7340 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z739,Z4586,Z739,Z739⟩,⟨(R u96 Z1644 96),(R Z6045 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R Z6982 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3564,Z7451,Z3564,Z3564⟩⟩,⟨⟨Z1095,Z4792,Z1095,Z1095⟩,⟨Z1924,(R Z6365 u82 82),Z1924,Z1924⟩,⟨(R u116 Z2872 116),Z7105,(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3823,(R Z7579 u89 89),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3866,Z7628,(R (R Z162 u2 2) u3 3)⟩,⟨Z1184,Z4908,Z1184,Z1184⟩,⟨(R u101 Z2006 101),(R Z6457 u85 85),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2978,Z7138,Z2978,Z2978⟩⟩,⟨⟨Z353,Z4146,Z7792,Z353⟩,⟨Z1385,Z5144,Z1385,Z1385⟩,⟨(R Z2183 u110 110),Z6777,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3179 u54 54),(R Z7254 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z616,Z4402,Z616,Z616⟩,⟨(R u32 Z1535 32),Z5432,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2318,(R (R Z6905 u74 74) u85 85),Z2318,Z2318⟩,⟨Z3425,Z7379,Z3425,Z3425⟩⟩,⟨⟨Z775,Z4678,Z775,Z775⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6121 u85 85),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7038 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3647,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3882,(R Z7651 u85 85),(R Z191 u67 67)⟩,⟨(R u32 Z1212 32),Z4929,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2030,Z6558,Z2030,Z2030⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7181 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z401,Z4210,Z401,Z401⟩,⟨(R u32 Z1419 32),Z5197,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,(R Z6807 u89 89),Z2217,Z2217⟩,⟨Z3235,Z7297,Z3235,Z3235⟩⟩,⟨⟨Z654,Z4466,Z654,Z654⟩,⟨(R u32 Z1576 32),Z5720,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z6943,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3462,(R Z7408 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z941,Z4735,Z941,Z941⟩,⟨Z1822,(R Z6205 u74 74),Z1822,Z1822⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7061,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3697,(R Z7524 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4018,(R Z7694 u89 89),(R Z273 u2 2)⟩,⟨Z1255,Z5015,Z1255,Z1255⟩,⟨(R u112 Z2070 112),Z6722,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3073 u52 52),(R (R (R Z7204 u74 74) u82 82) u89 89),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z518,Z4274,Z518,Z518⟩,⟨(R u96 Z1457 96),Z5224,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2238,(R Z6836 u89 89),Z2238,Z2238⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7322,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z693,Z4530,Z693,Z693⟩,⟨(R u96 Z1608 96),Z5994,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),Z6962,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3514,(R Z7432 u85 85),Z3514,Z3514⟩⟩,⟨⟨(R u116 Z1022 116),Z4769,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1857,(R Z6302 u85 85),Z1857,Z1857⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7086 u82 82),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3742,(R Z7563 u82 82),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z308,Z4082,Z7734,Z308⟩,⟨Z1333,Z5070,Z1333,Z1333⟩,⟨(R Z2131 u97 97),(R (R Z6750 u74 74) u82 82),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3109,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R Z560 u67 67),Z4338,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1502,Z5264,Z1502,Z1502⟩,⟨(R u112 Z2273 112),(R Z6884 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3355,(R Z7344 u89 89),Z3355,Z3355⟩⟩,⟨⟨Z747,Z4606,Z747,Z747⟩,⟨(R u96 Z1649 96),(R Z6053 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2460 48),(R Z6989 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3591,Z7460,Z3591,Z3591⟩⟩,⟨⟨(R Z1119 u54 54),Z4819,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1950 u54 54),(R Z6385 u82 82),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2882 118),(R Z7111 u85 85),(R u118 Z2882 118),(R u118 Z2882 118)⟩,⟨Z3828,(R Z7586 u89 89),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3852,Z7595,(R u65 Z31 65)⟩,⟨Z1148,Z4861,Z1148,Z1148⟩,⟨(R u101 Z1957 101),(R Z6397 u82 82),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u113 Z2930 113),(R Z7118 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u5 Z316 5),Z4102,Z7750,(R u5 Z316 5)⟩,⟨Z1360,Z5083,Z1360,Z1360⟩,⟨Z2143,(R Z6760 u74 74),Z2143,Z2143⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7236 u74 74) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z567,Z4358,Z567,Z567⟩,⟨(R (R Z1518 u85 85) u89 89),Z5280,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R Z6890 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3393,Z7353,Z3393,Z3393⟩⟩,⟨⟨Z763,Z4634,Z763,Z763⟩,⟨(R u96 Z1655 96),Z6065,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),Z6998,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3615,Z7485,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z179,Z3871,(R (R Z7634 u85 85) u89 89),Z179⟩,⟨(R Z1195 u85 85),Z4916,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2014 101),(R Z6485 u85 85),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R Z2993 u114 114),Z7155,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z378,Z4166,Z7831,Z378⟩,⟨Z1404,Z5158,Z1404,Z1404⟩,⟨Z2189,Z6786,Z2189,Z2189⟩,⟨(R u118 Z3189 118),(R Z7263 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z622,Z4422,Z622,Z622⟩,⟨(R u96 Z1556 96),Z5511,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 Z2335 101),(R Z6915 u74 74),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3433,Z7394,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4698,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z6133,Z1765,Z1765⟩,⟨(R u116 Z2674 116),(R Z7046 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3656,(R (R Z7509 u82 82) u85 85),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3974,(R Z7669 u85 85),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1221 32),Z4935,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z6642,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3032,(R Z7189 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z447 65),Z4230,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1430 32),Z5203,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2225,Z6816,Z2225,Z2225⟩,⟨Z3251,(R (R Z7308 u82 82) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R Z666 u69 69),Z4486,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1581 32),Z5746,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3488,Z7414,Z3488,Z3488⟩⟩,⟨⟨Z967,Z4741,Z967,Z967⟩,⟨(R Z1843 u52 52),(R Z6238 u82 82),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2796,(R Z7070 u85 85),Z2796,Z2796⟩,⟨Z3706,(R Z7532 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z289,Z4038,(R Z7702 u89 89),Z289⟩,⟨Z1307,Z5058,Z1307,Z1307⟩,⟨Z2079,Z6732,Z2079,Z2079⟩,⟨(R u116 Z3080 116),(R (R Z7212 u74 74) u82 82),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4294,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1475,Z5236,Z1475,Z1475⟩,⟨(R u48 Z2243 48),Z6844,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7330,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4550,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1633 32),Z6029,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3534,(R Z7440 u89 89),Z3534,Z3534⟩⟩,⟨⟨(R u116 Z1035 116),Z4775,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1864 116),(R (R Z6353 u82 82) u85 85),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z7094 u82 82),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩,⟨Z3761,(R Z7568 u85 85),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3858,Z7603,(R u65 Z68 65)⟩,⟨Z1155,Z4876,Z1155,Z1155⟩,⟨(R u118 Z1966 118),Z6410,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2946,(R Z7125 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z335,Z4118,Z7763,Z335⟩,⟨Z1371,Z5105,Z1371,Z1371⟩,⟨Z2156,Z6766,Z2156,Z2156⟩,⟨Z3141,(R (R Z7241 u74 74) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z590,Z4374,Z590,Z590⟩,⟨(R u32 Z1522 32),Z5305,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,Z6897,Z2292,Z2292⟩,⟨Z3412,Z7360,Z3412,Z3412⟩⟩,⟨⟨Z767,Z4650,Z767,Z767⟩,⟨Z1723,Z6085,Z1723,Z1723⟩,⟨(R u112 Z2481 112),Z7006,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3619,(R Z7491 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z184,Z3875,(R (R Z7641 u85 85) u89 89),Z184⟩,⟨Z1199,Z4920,Z1199,Z1199⟩,⟨(R u101 Z2018 101),(R Z6525 u89 89),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R Z2998 u114 114),Z7169,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z383,Z4182,Z383,Z383⟩,⟨(R Z1409 u89 89),Z5176,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2204,(R (R Z6795 u82 82) u89 89),Z2204,Z2204⟩,⟨(R Z3207 u110 110),(R Z7287 u74 74),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z634,Z4438,Z634,Z634⟩,⟨(R u96 Z1560 96),Z5606,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u101 Z2339 101),Z6929,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3439,(R Z7398 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4714,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6178 u74 74) u82 82),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7053,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3674,(R (R Z7513 u82 82) u89 89),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3990,(R Z7683 u85 85),(R u5 Z249 5)⟩,⟨(R u96 Z1236 96),Z4972,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z6713,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,(R Z7193 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z472,Z4246,Z472,Z472⟩,⟨(R u96 Z1444 96),Z5212,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,(R Z6820 u85 85),Z2231,Z2231⟩,⟨Z3255,(R Z7313 u82 82),Z3255,Z3255⟩⟩,⟨⟨Z676,Z4502,Z676,Z676⟩,⟨(R u96 Z1601 96),Z5958,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),(R Z6955 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3503,Z7422,Z3503,Z3503⟩⟩,⟨⟨Z989,Z4752,Z989,Z989⟩,⟨(R u116 Z1847 116),Z6254,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7078,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3716,(R Z7538 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4054,(R Z7715 u89 89),(R Z295 u69 69)⟩,⟨Z1313,Z5063,Z1313,Z1313⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6736 u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3092 116),(R (R Z7216 u74 74) u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z544,Z4310,Z544,Z544⟩,⟨Z1483,Z5241,Z1483,Z1483⟩,⟨(R u48 Z2253 48),Z6852,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3328,(R Z7334 u85 85),Z3328,Z3328⟩⟩,⟨⟨Z724,Z4574,Z724,Z724⟩,⟨(R u32 Z1639 32),Z6038,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2434 112),(R Z6979 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3559,Z7444,Z3559,Z3559⟩⟩,⟨⟨(R u5 Z1050 5),Z4782,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z6361 u82 82),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7100,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,⟨Z3820,(R Z7576 u85 85),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3862,Z7616,Z159⟩,⟨Z1164,Z4905,Z1164,Z1164⟩,⟨(R Z2001 u37 37),(R (R Z6450 u85 85) u89 89),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R u50 Z2964 50),Z7134,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4134,Z7768,(R (R Z348 u67 67) u69 69)⟩,⟨Z1377,Z5139,Z1377,Z1377⟩,⟨Z2165,Z6770,Z2165,Z2165⟩,⟨(R Z3156 u117 117),(R Z7248 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z612 u74 74),Z4390,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1532 32),Z5368,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,(R Z6902 u74 74),Z2311,Z2311⟩,⟨Z3420,Z7367,Z3420,Z3420⟩⟩,⟨⟨Z772,Z4666,Z772,Z772⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6114 u82 82),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2519 113),Z7034,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3642,(R Z7498 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3879,(R Z7648 u85 85),(R Z188 u67 67)⟩,⟨(R u32 Z1206 32),Z4924,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2022,Z6542,Z2022,Z2022⟩,⟨Z3009,(R (R Z7177 u74 74) u89 89),Z3009,Z3009⟩⟩,⟨⟨Z391,Z4198,Z391,Z391⟩,⟨Z1413,Z5185,Z1413,Z1413⟩,⟨Z2209,(R Z6803 u82 82),Z2209,Z2209⟩,⟨Z3232,Z7294,Z3232,Z3232⟩⟩,⟨⟨Z648,Z4454,Z648,Z648⟩,⟨(R u32 Z1573 32),Z5687,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),(R Z6935 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3455,(R Z7402 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u50 Z901 50),Z4730,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6194 u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u118 Z2780 118),(R Z7057 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3682,(R (R Z7520 u82 82) u89 89),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z262,Z4006,(R Z7688 u89 89),Z262⟩,⟨(R u96 Z1244 96),Z4996,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z6718,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3050 u115 115),(R Z7201 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4262,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5217,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2235,(R Z6829 u89 89),Z2235,Z2235⟩,⟨Z3260,(R Z7319 u82 82),Z3260,Z3260⟩⟩,⟨⟨Z680,Z4518,Z680,Z680⟩,⟨(R u96 Z1605 96),(R Z5981 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),(R Z6959 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3509,(R Z7427 u85 85),Z3509,Z3509⟩⟩,⟨⟨(R Z1014 u52 52),Z4763,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1853,(R Z6293 u82 82),Z1853,Z1853⟩,⟨Z2823,(R (R Z7083 u82 82) u85 85),Z2823,Z2823⟩,⟨Z3735,(R Z7551 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z300,Z4070,(R Z7730 u89 89),Z300⟩,⟨Z1317,Z5067,Z1317,Z1317⟩,⟨Z2116,Z6744,Z2116,Z2116⟩,⟨Z3101,(R Z7224 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z554,Z4326,Z554,Z554⟩,⟨Z1488,Z5259,Z1488,Z1488⟩,⟨(R u48 Z2260 48),Z6881,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3339,(R Z7341 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z740,Z4594,Z740,Z740⟩,⟨(R u96 Z1645 96),(R Z6046 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2453,(R Z6983 u89 89),Z2453,Z2453⟩,⟨Z3566,Z7452,Z3566,Z3566⟩⟩,⟨⟨Z1096,Z4800,Z1096,Z1096⟩,⟨(R (R Z1945 u37 37) u54 54),(R Z6366 u82 82),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u116 Z2873 116),(R (R Z7107 u85 85) u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3825,(R Z7581 u89 89),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3867,Z7630,(R (R Z163 u2 2) u3 3)⟩,⟨Z1191,Z4910,Z1191,Z1191⟩,⟨(R u101 Z2007 101),(R Z6458 u85 85),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2984,Z7141,Z2984,Z2984⟩⟩,⟨⟨Z354,Z4150,Z7794,Z354⟩,⟨Z1394,Z5145,Z1394,Z1394⟩,⟨(R (R Z2184 u74 74) u110 110),Z6778,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R Z3180 u54 54),(R Z7255 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z617 u74 74),Z4406,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1546 96),Z5436,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2319 u37 37),(R (R Z6906 u74 74) u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3427,Z7380,Z3427,Z3427⟩⟩,⟨⟨Z777,Z4682,Z777,Z777⟩,⟨(R Z1760 u97 97),(R Z6122 u85 85),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7039 u74 74) u82 82),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3649,(R (R Z7502 u82 82) u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3883,(R Z7653 u85 85),(R Z192 u67 67)⟩,⟨(R u32 Z1215 32),Z4930,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z6561,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7184 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z403,Z4214,Z403,Z403⟩,⟨(R u32 Z1420 32),Z5198,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,Z6808,Z2218,Z2218⟩,⟨Z3236,Z7303,Z3236,Z3236⟩⟩,⟨⟨Z656,Z4470,Z656,Z656⟩,⟨(R u32 Z1577 32),Z5733,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),Z6944,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3463,(R Z7409 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4736,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1825,(R Z6206 u74 74),Z1825,Z1825⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7064,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3699,(R Z7527 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z284,Z4022,(R Z7695 u89 89),Z284⟩,⟨(R (R Z1275 u9 9) u17 17),Z5016,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2071 112),Z6724,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3074 u52 52),(R (R Z7205 u74 74) u82 82),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z519,Z4278,Z519,Z519⟩,⟨(R u96 Z1458 96),Z5225,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2239,(R Z6837 u89 89),Z2239,Z2239⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7323,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z694,Z4534,Z694,Z694⟩,⟨Z1624,Z6002,Z1624,Z1624⟩,⟨(R u48 Z2410 48),Z6964,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3515,(R Z7433 u85 85),Z3515,Z3515⟩⟩,⟨⟨Z1023,Z4770,Z1023,Z1023⟩,⟨(R u116 Z1858 116),(R Z6303 u85 85),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7088 u82 82),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3756,(R Z7564 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z309,Z4086,Z7737,Z309⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5071,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2133 u97 97),(R Z6751 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3115,(R (R Z7228 u74 74) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R Z562 u67 67),Z4342,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1508,Z5265,Z1508,Z1508⟩,⟨(R u112 Z2274 112),Z6885,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3357,(R Z7346 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z748,Z4610,Z748,Z748⟩,⟨(R u96 Z1650 96),(R Z6054 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R Z6990 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3595,Z7471,Z3595,Z3595⟩⟩,⟨⟨(R Z1121 u54 54),Z4828,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u101 Z1951 101),(R Z6386 u82 82),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u116 Z2885 116),(R Z7114 u85 85),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3829,Z7588,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3854,Z7596,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z1149,Z4862,Z1149,Z1149⟩,⟨(R u118 (R u101 Z1960 101) 118),(R Z6401 u85 85),(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u113 Z2933 113),(R Z7119 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z320,Z4106,Z7751,Z320⟩,⟨Z1362,Z5091,Z1362,Z1362⟩,⟨Z2144,(R Z6761 u74 74),Z2144,Z2144⟩,⟨Z3134,(R (R Z7237 u74 74) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z568,Z4362,Z568,Z568⟩,⟨Z1519,Z5292,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z6891,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3394,Z7355,Z3394,Z3394⟩⟩,⟨⟨Z764,Z4638,Z764,Z764⟩,⟨(R u96 Z1656 96),Z6066,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z6999,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3616,Z7486,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z180,Z3872,(R (R Z7636 u85 85) u89 89),Z180⟩,⟨(R Z1196 u85 85),Z4917,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2015 101),(R Z6489 u85 85),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R Z2994 u114 114),Z7156,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z379,Z4170,Z7832,Z379⟩,⟨Z1406,Z5160,Z1406,Z1406⟩,⟨Z2198,Z6792,Z2198,Z2198⟩,⟨Z3191,(R Z7274 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z628,Z4426,Z628,Z628⟩,⟨(R u96 Z1557 96),Z5514,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u101 Z2336 101),(R Z6918 u82 82),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3434,Z7395,Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4702,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z6142,Z1770,Z1770⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7049 u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3658,(R (R Z7510 u82 82) u85 85),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3978,(R Z7670 u85 85),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u96 Z1229 96),Z4936,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z6646,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3035,(R (R Z7190 u74 74) u85 85),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z450 65),Z4234,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1431 32),Z5206,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z6817,Z2227,Z2227⟩,⟨Z3252,(R (R Z7309 u82 82) u89 89),Z3252,Z3252⟩⟩,⟨⟨(R Z668 u69 69),Z4490,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1582 32),Z5800,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),(R Z6949 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3495,Z7419,Z3495,Z3495⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4746,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1844 u52 52),(R Z6245 u85 85),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2797,(R Z7071 u89 89),Z2797,Z2797⟩,⟨Z3708,(R Z7535 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z291,Z4042,(R Z7703 u89 89),Z291⟩,⟨Z1309,Z5059,Z1309,Z1309⟩,⟨Z2083,Z6733,Z2083,Z2083⟩,⟨Z3081,(R (R Z7213 u74 74) u82 82),Z3081,Z3081⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4298,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1476,Z5237,Z1476,Z1476⟩,⟨(R u48 Z2247 48),Z6845,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7331,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4558,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1634 32),Z6030,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2431 112),(R Z6972 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3553,(R Z7441 u89 89),Z3553,Z3553⟩⟩,⟨⟨(R Z1036 u82 82),Z4777,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1866,(R (R Z6354 u82 82) u85 85),Z1866,Z1866⟩,⟨(R (R Z2862 u52 52) u54 54),(R Z7096 u89 89),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩,⟨Z3762,(R Z7569 u85 85),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3859,Z7604,(R (R Z87 u74 74) u82 82)⟩,⟨Z1159,Z4883,Z1159,Z1159⟩,⟨(R u118 Z1969 118),Z6414,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2958,Z7128,Z2958,Z2958⟩⟩,⟨⟨Z336,Z4122,Z7764,Z336⟩,⟨Z1374,Z5116,Z1374,Z1374⟩,⟨Z2159,(R Z6767 u85 85),Z2159,Z2159⟩,⟨Z3147,(R (R Z7244 u74 74) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z591,Z4378,Z591,Z591⟩,⟨(R u32 Z1523 32),Z5306,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,⟨Z3413,Z7361,Z3413,Z3413⟩⟩,⟨⟨Z768,Z4654,Z768,Z768⟩,⟨(R u50 Z1724 50),Z6098,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2483 112),Z7018,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3620,(R Z7492 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z185,Z3876,(R (R Z7642 u85 85) u89 89),Z185⟩,⟨(R Z1200 u85 85),Z4921,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2019 101),Z6533,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2999,(R (R Z7174 u74 74) u82 82),Z2999,Z2999⟩⟩,⟨⟨Z385,Z4186,Z385,Z385⟩,⟨(R Z1410 u89 89),Z5178,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2205,(R Z6796 u82 82),Z2205,Z2205⟩,⟨Z3211,(R Z7290 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u5 Z638 5),Z4442,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1561 96),Z5636,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2340,Z6930,Z2340,Z2340⟩,⟨Z3451,(R (R Z7399 u82 82) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6180 u74 74) u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u118 Z2774 118),(R Z7054 u82 82),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3675,(R (R Z7515 u82 82) u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3994,(R Z7684 u85 85),(R u5 Z251 5)⟩,⟨(R u96 Z1238 96),Z4979,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R Z6714 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u115 115),(R Z7195 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z475,Z4250,Z475,Z475⟩,⟨(R u96 Z1445 96),Z5213,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,(R Z6826 u85 85),Z2232,Z2232⟩,⟨Z3256,(R Z7316 u82 82),Z3256,Z3256⟩⟩,⟨⟨Z677,Z4506,Z677,Z677⟩,⟨(R u96 Z1602 96),Z5966,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R Z6956 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3505,(R (R Z7423 u85 85) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z990,Z4754,Z990,Z990⟩,⟨Z1848,Z6285,Z1848,Z1848⟩,⟨(R (R Z2813 u51 51) u53 53),Z7080,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3719,(R Z7548 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4058,(R Z7716 u89 89),(R Z296 u69 69)⟩,⟨Z1314,Z5064,Z1314,Z1314⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6737 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3093 116),(R Z7217 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z545,Z4314,Z545,Z545⟩,⟨Z1484,Z5242,Z1484,Z1484⟩,⟨(R u48 Z2254 48),Z6866,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3333,(R Z7336 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z735,Z4578,Z735,Z735⟩,⟨(R u32 Z1642 32),Z6039,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R Z6980 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3560,Z7446,Z3560,Z3560⟩⟩,⟨⟨(R u5 Z1056 5),Z4784,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z6362 u82 82),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2869 118),Z7103,(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3821,(R Z7577 u85 85),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3863,Z7617,Z160⟩,⟨Z1167,Z4906,Z1167,Z1167⟩,⟨Z2002,(R Z6453 u85 85),Z2002,Z2002⟩,⟨Z2965,Z7135,Z2965,Z2965⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4138,Z7780,(R (R Z349 u67 67) u69 69)⟩,⟨Z1378,Z5141,Z1378,Z1378⟩,⟨Z2170,Z6775,Z2170,Z2170⟩,⟨(R Z3157 u117 117),(R Z7250 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z613 u74 74),Z4394,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1533 32),Z5375,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,(R (R Z6903 u74 74) u82 82),Z2314,Z2314⟩,⟨Z3422,Z7368,Z3422,Z3422⟩⟩,⟨⟨Z773,Z4670,Z773,Z773⟩,⟨Z1749,(R Z6115 u82 82),Z1749,Z1749⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),Z7035,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3644,(R Z7499 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3880,(R Z7649 u85 85),(R Z189 u67 67)⟩,⟨(R u32 Z1209 32),Z4926,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2023,Z6554,Z2023,Z2023⟩,⟨Z3018,(R Z7178 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z392,Z4202,Z392,Z392⟩,⟨(R u32 Z1414 32),Z5186,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2212,(R Z6804 u82 82),Z2212,Z2212⟩,⟨Z3233,(R Z7295 u85 85),Z3233,Z3233⟩⟩,⟨⟨Z650,Z4458,Z650,Z650⟩,⟨(R u32 Z1574 32),Z5712,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z6936,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3456,(R Z7404 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4733,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1818,(R Z6195 u74 74),Z1818,Z1818⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z7058,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3683,(R (R Z7521 u82 82) u89 89),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z263,Z4010,(R Z7690 u89 89),Z263⟩,⟨(R u96 Z1245 96),Z5007,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R Z6720 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3051 u115 115),(R (R Z7202 u74 74) u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4266,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5220,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2236,(R Z6830 u89 89),Z2236,Z2236⟩,⟨Z3261,(R Z7320 u85 85),Z3261,Z3261⟩⟩,⟨⟨Z681,Z4522,Z681,Z681⟩,⟨(R u96 Z1606 96),(R Z5987 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R Z6960 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3510,(R Z7430 u85 85),Z3510,Z3510⟩⟩,⟨⟨(R Z1015 u52 52),Z4765,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1854 116),(R Z6294 u82 82),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2833,(R (R Z7084 u82 82) u89 89),Z2833,Z2833⟩,⟨Z3737,(R Z7561 u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u5 Z302 5),Z4074,(R Z7731 u89 89),(R u5 Z302 5)⟩,⟨Z1327,Z5068,Z1327,Z1327⟩,⟨Z2128,Z6745,Z2128,Z2128⟩,⟨Z3105,(R Z7225 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z557,Z4330,Z557,Z557⟩,⟨Z1489,Z5261,Z1489,Z1489⟩,⟨(R u48 Z2261 48),Z6882,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3351,(R Z7342 u85 85),Z3351,Z3351⟩⟩,⟨⟨Z745,Z4598,Z745,Z745⟩,⟨(R u96 Z1646 96),(R Z6048 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R Z6985 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3572,Z7458,Z3572,Z3572⟩⟩,⟨⟨Z1100,Z4806,Z1100,Z1100⟩,⟨(R Z1946 u37 37),(R Z6373 u82 82),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7108 u85 85),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,⟨Z3826,(R Z7584 u89 89),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3868,Z7631,(R (R Z164 u2 2) u3 3)⟩,⟨Z1192,Z4911,Z1192,Z1192⟩,⟨Z2009,(R Z6465 u85 85),Z2009,Z2009⟩,⟨Z2985,Z7142,Z2985,Z2985⟩⟩,⟨⟨Z366,Z4154,Z7795,Z366⟩,⟨Z1395,Z5146,Z1395,Z1395⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6779 u82 82),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3181,(R Z7256 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z618,Z4410,Z618,Z618⟩,⟨(R u96 Z1547 96),Z5441,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u101 Z2332 101),(R Z6907 u74 74),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3428,Z7381,Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4686,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6129,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u116 Z2671 116),(R (R Z7041 u74 74) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3651,(R (R Z7503 u82 82) u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3884,(R Z7657 u85 85),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1216 32),Z4931,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),Z6574,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7185 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z404,Z4218,Z404,Z404⟩,⟨(R u32 Z1424 32),Z5200,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2219,Z6809,Z2219,Z2219⟩,⟨Z3248,Z7305,Z3248,Z3248⟩⟩,⟨⟨Z657,Z4474,Z657,Z657⟩,⟨(R u32 Z1578 32),Z5743,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z6945,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3464,(R Z7410 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4737,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1827,(R Z6221 u74 74),Z1827,Z1827⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7066,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3701,(R Z7528 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z286,Z4026,(R Z7696 u89 89),Z286⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5045,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z6727,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,(R (R Z7206 u74 74) u82 82),Z3075,Z3075⟩⟩,⟨⟨Z522,Z4282,Z522,Z522⟩,⟨Z1463,Z5226,Z1463,Z1463⟩,⟨Z2240,(R Z6838 u89 89),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7325,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z695,Z4538,Z695,Z695⟩,⟨(R u32 Z1627 32),Z6014,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2411 48),Z6968,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3519,(R Z7434 u89 89),Z3519,Z3519⟩⟩,⟨⟨(R u116 Z1024 116),Z4771,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1859,Z6310,Z1859,Z1859⟩,⟨(R Z2838 u115 115),(R Z7091 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3758,(R Z7565 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z310,Z4090,Z7738,Z310⟩,⟨(R (R Z1355 u82 82) u89 89),Z5072,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2134 u97 97),(R (R Z6752 u74 74) u85 85),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3121,(R (R Z7229 u74 74) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R Z563 u67 67),Z4346,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5266,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z6886,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3375,(R Z7349 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z749,Z4618,Z749,Z749⟩,⟨(R u96 Z1651 96),(R Z6058 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2464 48),(R Z6991 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3596,Z7472,Z3596,Z3596⟩⟩,⟨⟨(R u118 Z1137 118),Z4831,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 (R u101 Z1953 101) 118),(R Z6389 u82 82),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u113 Z2921 113),(R Z7115 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3830,Z7590,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43018 ok43018)
