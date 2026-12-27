import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s15484 : Store4 := (node (node (node (node (node (lf 57349) (lf 12416639145) (lf 69826572574767) (lf 981874339434151964)) (node (lf 43432789811215) (lf 14027432139) (lf 17114833115) (lf 900819991971561526)) (node (lf 1261056275853262856) (lf 8929206034056095482002) (lf 3522857) (lf 9002650693891923230728)) (node (lf 12684992653) (lf 8389369933) (lf 3449251) (lf 8781397859094644441110))) (node (node (lf 1122437) (lf 12819292335) (lf 202317723467824) (lf 963877533244899358)) (node (lf 10035389073414974177288) (lf 100949364644900102929465358) (lf 210015244632158) (lf 1117002669690388552)) (node (lf 1302559) (lf 103367511432038939215052822) (lf 3547567) (lf 9003083039456151584776)) (node (lf 3288719377) (lf 6376054863) (lf 734172510832263184) (lf 115459861659686))) (node (node (lf 40133852274697) (lf 1663171) (lf 139104933028021) (lf 1080956280485314600)) (node (lf 188435) (lf 8781650092566125297806) (lf 3449251) (lf 1117005968225271886)) (node (lf 810740302977712260) (lf 5973401625) (lf 3293523) (lf 108861181181966)) (node (lf 16174686377) (lf 778333) (lf 1144003925214478352) (lf 130853024677926))) (node (node (lf 13624270987) (lf 13490512009) (lf 140204310192311) (lf 927837191689322542)) (node (lf 30238650343447) (lf 14027448465) (lf 3522841) (lf 1117024659922944112)) (node (lf 11342766245) (lf 51133398278219) (lf 3539297) (lf 7748524301755060109326)) (node (lf 135802505322647) (lf 16712081577) (lf 1116982327987077144) (lf 9002920943954426413126)))) (node (node (node (lf 1204357) (lf 12416622745) (lf 1648386740299874350) (lf 1135014318951071772)) (node (lf 81605370723245044522893318) (lf 13758980237) (lf 17047634138) (lf 963870386754863158)) (node (lf 10268893321) (lf 16443449557) (lf 3326251) (lf 7305586267904576503816)) (node (lf 3154436111) (lf 14832853197) (lf 3391869) (lf 115458787917846))) (node (node (lf 1351813) (lf 17114325167) (lf 1974481) (lf 1134996726899245086)) (node (lf 79724190736521) (lf 114912858300559) (lf 17114783935) (lf 927853684363739212)) (node (lf 1288081172555022350) (lf 119311441649815) (lf 3424585) (lf 111060070252556)) (node (lf 7583703085) (lf 6375989279) (lf 783715955024183312) (lf 1720402))) (node (node (lf 110512261243017) (lf 1468220762355195910) (lf 1135041812513849524) (lf 819749701120606252)) (node (lf 14161207443) (lf 5436465229) (lf 3211535) (lf 963886881576763476)) (node (lf 1324083581899038726) (lf 8120901657) (lf 3359063) (lf 8781388847497343172622)) (node (lf 1482805) (lf 1827037) (lf 774708756306296856) (lf 9076743931454231822374))) (node (node (lf 42333143965709) (lf 1663051) (lf 2039929) (lf 981880387217866798)) (node (lf 30238650327047) (lf 16174948553) (lf 3359007) (lf 1144050655733727352)) (node (lf 11879653513) (lf 14832853195) (lf 3342703) (lf 9076707889463073259534)) (node (lf 1107989974220062870) (lf 16107765928) (lf 774708756574732316) (lf 1107989974220062870)))) (node (node (node (lf 1597579) (lf 16711622809) (lf 139654084813006) (lf 783715955963707422)) (node (lf 113811198713999) (lf 1695823) (lf 208915598835804) (lf 1135007172595253302)) (node (lf 14563877001) (lf 65426915254295) (lf 3326259) (lf 9076473698983914684424)) (node (lf 131403519221903) (lf 14832803997) (lf 3359103) (lf 9076689879462610255894))) (node (node (lf 1543626759) (lf 1564861) (lf 2023667) (lf 810740302842593320)) (node (lf 114910844559503) (lf 122609439695047) (lf 1148553160883421374) (lf 1117004868713644108)) (node (lf 122058542669974) (lf 135804116066455) (lf 3293515) (lf 82472901722126)) (node (lf 11879702701) (lf 17114587355) (lf 918823943845543952) (lf 135253218738246))) (node (node (lf 900812294652502148) (lf 117661167575234) (lf 66528440148023) (lf 981879287706239020)) (node (lf 14295474329) (lf 5436448841) (lf 3440913) (lf 1144030864524427348)) (node (lf 95668787273890) (lf 14564384921) (lf 3539291) (lf 8781397854696597929998)) (node (lf 16443154597) (lf 1810641) (lf 810737553325326360) (lf 135253218738246))) (node (node (lf 112710479126669) (lf 120410416455883) (lf 16712130805) (lf 1144009973803499566)) (node (lf 118209782161559) (lf 1728595) (lf 3522847) (lf 6420178589958019465240)) (node (lf 163830319906826) (lf 999920078253867210) (lf 3482023) (lf 1228822)) (node (lf 3825655833) (lf 16174915757) (lf 900827138327379996) (lf 3825655833)))) (node (node (node (lf 872488965) (lf 16980091061) (lf 1974385) (lf 918823944785068062)) (node (lf 927837190414786698) (lf 61028197556239) (lf 2072765) (lf 954873083104755784)) (node (lf 156136825397260) (lf 65427317907479) (lf 3440961) (lf 9002758780282980319240)) (node (lf 1071953480082833550) (lf 1826911) (lf 3473791) (lf 9076897045045469675542))) (node (node (lf 4764917767) (lf 1548465) (lf 68727597867093) (lf 927833893154439208)) (node (lf 936845489248256140) (lf 131406606491791) (lf 3293443) (lf 963883580894396494)) (node (lf 1368227) (lf 1777753) (lf 3457357) (lf 8781325797102559870990)) (node (lf 11879686313) (lf 14967038111) (lf 981874338628845584) (lf 7453232293481722200100))) (node (node (lf 5033287691) (lf 14027399367) (lf 1684412239320891446) (lf 810743601377476654)) (node (lf 954848893111255172) (lf 7583965201) (lf 3408153) (lf 1144031964036055126)) (node (lf 31338833174565) (lf 16711885001) (lf 3440993) (lf 115458251046926)) (node (lf 3691307031) (lf 1597603) (lf 954852741401444376) (lf 130855977467986))) (node (node (lf 7527046280383705464964) (lf 1679437) (lf 16712114361) (lf 963869287243235380)) (node (lf 963870386017198226) (lf 1522266157846519826) (lf 3309863) (lf 78074452492296)) (node (lf 11879686309) (lf 8389369947) (lf 3342711) (lf 9076536757075279380502)) (node (lf 8120639541) (lf 16107798700) (lf 954852741669879836) (lf 8120639541))))) (node (node (node (node (lf 90117) (lf 12416639129) (lf 62129856700463) (lf 1080953531236483100)) (node (lf 43433863553039) (lf 114912724082829) (lf 139654890143962) (lf 918834390481076278)) (node (lf 1261056277933662230) (lf 12544308438262711230546) (lf 3195179) (lf 6051207670890045292552)) (node (lf 846773498580074636) (lf 6241755165) (lf 3473785) (lf 9076545764274534137878))) (node (node (lf 11074084997) (lf 12819292319) (lf 1974511) (lf 981874339568369694)) (node (lf 10035389090457605750796) (lf 100949364644900102929432590) (lf 1720444884563640414) (lf 1135017068199903304)) (node (lf 1288081172555022350) (lf 135804250415315) (lf 3211591) (lf 78074720927756)) (node (lf 7583703087) (lf 8523604055) (lf 734173610343907344) (lf 135251071254566))) (node (node (lf 40134926016521) (lf 1728707) (lf 136905641074869) (lf 1116985077504344104)) (node (lf 5570224147) (lf 8781650092566125265038) (lf 3482023) (lf 1135020366734786638)) (node (lf 810742502000967812) (lf 5973385289) (lf 3342675) (lf 111060204470286)) (node (lf 16174686353) (lf 778321) (lf 734172511369134104) (lf 7748524314949199642662))) (node (node (lf 111060205011083) (lf 14027399305) (lf 1144050661371822294) (lf 927848737299611694)) (node (lf 47830836387863) (lf 14027432137) (lf 3375389) (lf 1135039058432458864)) (node (lf 11879653541) (lf 1558297154291458130) (lf 3211631) (lf 8781541969884674048014)) (node (lf 855785096552431766) (lf 16711753897) (lf 1134996726496591896) (lf 9076707920249398837318)))) (node (node (node (lf 1335429) (lf 16711622837) (lf 140203907735759) (lf 1144003926019784732)) (node (lf 113809185431691) (lf 14027432077) (lf 208915598835804) (lf 981884785264377910)) (node (lf 14563877015) (lf 16443482325) (lf 3195187) (lf 7453160220494521352200)) (node (lf 7449468967) (lf 14832853149) (lf 3416479) (lf 135249997512726))) (node (node (lf 1006706695) (lf 17114325151) (lf 16174948529) (lf 1135014319085289502)) (node (lf 97316511015053) (lf 131405666967751) (lf 17114718431) (lf 963882483530252364)) (node (lf 122606218043535) (lf 135804250415255) (lf 3457353) (lf 135249326424076)) (node (lf 3288670225) (lf 8523603999) (lf 810737552788455440) (lf 1949806))) (node (node (lf 756688309946753156) (lf 1468220762757849094) (lf 2023543) (lf 918828892922937388)) (node (lf 12147957907) (lf 5436465225) (lf 3244303) (lf 1080980469741125716)) (node (lf 1324087979945549830) (lf 14564384981) (lf 3408215) (lf 91268994875406)) (node (lf 7852171301) (lf 1827033) (lf 878296495538143256) (lf 111063962566726))) (node (node (lf 42334217707533) (lf 50033081294923) (lf 13872496543863466033208) (lf 1080959579020197934)) (node (lf 47832447049751) (lf 14027399313) (lf 3440927) (lf 5829855753602429288464)) (node (lf 12416524425) (lf 14967070931) (lf 3375473) (lf 9003083042754686468110)) (node (lf 1515577) (lf 16644636840) (lf 783715955829489692) (lf 1515577)))) (node (node (node (lf 1335443) (lf 9150418326558640242840) (lf 139654084812974) (lf 810737553727979550)) (node (lf 113811198828687) (lf 44535523106831) (lf 2072821) (lf 1135014320695902262)) (node (lf 972878684850667656) (lf 65426781003847) (lf 3350935) (lf 1114120)) (node (lf 131404458745999) (lf 14832738461) (lf 3383707) (lf 9076707893861119770646))) (node (node (lf 2617368583) (lf 1564857) (lf 16577880275) (lf 819747502097350696)) (node (lf 114908697043081) (lf 131405532717255) (lf 3195139) (lf 1135019267223158860)) (node (lf 122058542669966) (lf 9076798002144061571270) (lf 3342667) (lf 7305586271203111387150)) (node (lf 11879702697) (lf 14967070879) (lf 927831143100301328) (lf 130855440597066))) (node (node (lf 1006739467) (lf 117661570228418) (lf 69826975031351) (lf 1080958479508570156)) (node (lf 14295670937) (lf 7583965261) (lf 3457297) (lf 1080981569252753494)) (node (lf 100066833784994) (lf 14564368585) (lf 3318163) (lf 9002758783581515202574)) (node (lf 1098981675520925860) (lf 1777873) (lf 819744752580083736) (lf 115462277578826))) (node (node (lf 112711552868493) (lf 927853687049044106) (lf 16712130777) (lf 819754099167117364)) (node (lf 118209782210711) (lf 50033618231379) (lf 3211559) (lf 7600770210677578252312)) (node (lf 1417261) (lf 1810525) (lf 3506545) (lf 130851950936086)) (node (lf 8120639543) (lf 16980222125) (lf 918823944650850332) (lf 8120639543)))) (node (node (node (lf 2483101701) (lf 12684992669) (lf 202317723713616) (lf 927831144039825438)) (node (lf 927837191354310794) (lf 52232104501263) (lf 16980549853) (lf 963880282359513160)) (node (lf 14832345229) (lf 65426780905495) (lf 3473729) (lf 9076545756577952743432)) (node (lf 1071961176664227982) (lf 6376087639) (lf 3506559) (lf 1343524))) (node (node (lf 4765048839) (lf 1515697) (lf 8121131093) (lf 954855490918711336)) (node (lf 936845489248256136) (lf 8781650092566125297862) (lf 3318163) (lf 963883583041880142)) (node (lf 29140078370853) (lf 5973401685) (lf 3359055) (lf 90169483231246)) (node (lf 11879686289) (lf 17114587343) (lf 1080953530431176720) (lf 9076545771971115532324))) (node (node (lf 614411) (lf 114912455614601) (lf 140204444672215) (lf 819750800632234030)) (node (lf 954862087250788484) (lf 14027448525) (lf 3424537) (lf 1080983768276009050)) (node (lf 22542605918217) (lf 14564270233) (lf 3473761) (lf 130851414065166)) (node (lf 7986405415) (lf 16241934498) (lf 963859940656201752) (lf 135254024044626))) (node (node (lf 7527046286980775231620) (lf 51132458688525) (lf 16711884985) (lf 1080962877555081268)) (node (lf 963870386419859607) (lf 120410953392339) (lf 3326247) (lf 6051171642093026263048)) (node (lf 11879686285) (lf 6241820749) (lf 3375481) (lf 91269531746326)) (node (lf 3825541145) (lf 16913105068) (lf 954870333855924252) (lf 3825541145))))) (node (node (node (node (lf 155653) (lf 16711622839) (lf 69826438094895) (lf 1116982328255512604)) (node (lf 43433863667727) (lf 14832738507) (lf 17047716082) (lf 927841589735833654)) (node (lf 10330573028832560988168) (lf 1531287651155116117) (lf 3244331) (lf 6124994647185017716744)) (node (lf 1433647) (lf 8389369885) (lf 3506553) (lf 108861718052886))) (node (node (lf 1155205) (lf 17114325175) (lf 16175194321) (lf 1080953531370700830)) (node (lf 10035389090457605750792) (lf 114912858300615) (lf 17114783983) (lf 1135017070347386952)) (node (lf 157236471259158) (lf 119311441748119) (lf 3293511) (lf 7305550241306580729868)) (node (lf 3288703017) (lf 6376054815) (lf 756694357259911184) (lf 1622086))) (node (node (lf 40134926082057) (lf 47834058006599) (lf 1135043461982863572) (lf 1144006675268616232)) (node (lf 679955) (lf 8781650092016033906830) (lf 3514795) (lf 1144027565989544014)) (node (lf 1368103) (lf 8120901717) (lf 3391829) (lf 130851414065166)) (node (lf 450613) (lf 761945) (lf 734173610880778264) (lf 9076689888258703278118))) (node (node (lf 1155085) (lf 14564270217) (lf 1117028513516011702) (lf 954858789453594670)) (node (lf 47832447000599) (lf 16174948557) (lf 3391773) (lf 1144046257687216240)) (node (lf 12416524453) (lf 1558297154291458122) (lf 3244399) (lf 9076689875064563744782)) (node (lf 1107989974287311014) (lf 16644964552) (lf 734173611149213724) (lf 9076743951245441122378)))) (node (node (node (lf 1204363) (lf 12416524441) (lf 140203907735727) (lf 756694358199435294)) (node (lf 96217938927759) (lf 14832738445) (lf 208915598835804) (lf 1080963977066709046)) (node (lf 119307280507017) (lf 1098999269854716114) (lf 3277107) (lf 8781325793804024987656)) (node (lf 7449468943) (lf 14832804045) (lf 3473789) (lf 7453376400973216923670))) (node (node (lf 1543577607) (lf 1144019320927797406) (lf 16577896691) (lf 1144003926154002462)) (node (lf 114908697059469) (lf 114912858267791) (lf 17114718399) (lf 981896879892283468)) (node (lf 122608365592727) (lf 135804116164759) (lf 3539273) (lf 82472901722126)) (node (lf 7583703081) (lf 14967070935) (lf 819744752043212816) (lf 1998964))) (node (node (lf 900803498022609028) (lf 118211393167559) (lf 69827109511255) (lf 927836092177694764)) (node (lf 12147990675) (lf 7583965263) (lf 3375377) (lf 1117009266760155220)) (node (lf 1324087980348203014) (lf 14564384969) (lf 3424599) (lf 7305658328797149446158)) (node (lf 12416622757) (lf 1827025) (lf 783715955561054232) (lf 115462009143366))) (node (node (lf 95117487743115) (lf 1486230763086635018) (lf 1693419988264353848) (lf 1116988376039227438)) (node (lf 100615985504407) (lf 16174948497) (lf 3473695) (lf 6420151563962208682000)) (node (lf 6789194545579406164104) (lf 14967070923) (lf 3441009) (lf 9076870019049658892302)) (node (lf 3825655861) (lf 16980517069) (lf 819744752848519196) (lf 3825655861)))) (node (node (node (lf 873787397950750852) (lf 12685058221) (lf 131957436039342) (lf 819744752982736926)) (node (lf 783713206245908618) (lf 61028197556295) (lf 16980549853) (lf 1144014371850010678)) (node (lf 1286173) (lf 47834326425623) (lf 3375425) (lf 6125057697579801018376)) (node (lf 855780697969049742) (lf 16980353181) (lf 3408255) (lf 9076743922658138800150))) (node (node (lf 4764852231) (lf 1564849) (lf 1990867) (lf 900812295390167080)) (node (lf 114910844559497) (lf 113813078204559) (lf 3227907) (lf 1144026466477916236)) (node (lf 999903581552427150) (lf 8191327264458147414166) (lf 3391821) (lf 7453160223793056235534)) (node (lf 11879702673) (lf 14967038159) (lf 954852740864573456) (lf 135254024044626))) (node (node (lf 106507) (lf 1646665) (lf 1684415537923154006) (lf 1116987276527599660)) (node (lf 14295670941) (lf 7583965257) (lf 3490065) (lf 1117010366271782998)) (node (lf 100067236438178) (lf 16711885013) (lf 3375457) (lf 108861181181966)) (node (lf 1499191) (lf 122060556402896) (lf 900809545872900120) (lf 130855440597066))) (node (node (lf 6346382602072256233604) (lf 981896882577490058) (lf 16712130745) (lf 900818892459933748)) (node (lf 819742003801809042) (lf 1522263958689046546) (lf 3227943) (lf 7600842268271616311320)) (node (lf 3288703013) (lf 6241869909) (lf 3539313) (lf 135249997512726)) (node (lf 3825639465) (lf 16913400012) (lf 927831143905607708) (lf 3825639465)))) (node (node (node (lf 2483134469) (lf 16980091053) (lf 202317723713584) (lf 954852741804097566)) (node (lf 1187857) (lf 61028197523471) (lf 2089087) (lf 981894680869027912)) (node (lf 14832607389) (lf 103366625961301253300994070) (lf 3506497) (lf 111059801817096)) (node (lf 1450033) (lf 6376087631) (lf 3539327) (lf 1359910))) (node (node (lf 1122313) (lf 104466222612656) (lf 66528305913909) (lf 963862690173468712)) (node (lf 936845489248239752) (lf 8191291231262545068174) (lf 3326211) (lf 981897979403911246)) (node (lf 99517413531813) (lf 5973401673) (lf 3457359) (lf 91268994875406)) (node (lf 16174686381) (lf 14966972575) (lf 1116982327450206224) (lf 130852890460196))) (node (node (lf 9597722763) (lf 14564270279) (lf 140204444672183) (lf 900815593925050414)) (node (lf 954862087519223940) (lf 14027448521) (lf 3473689) (lf 1117012565295038554)) (node (lf 10920724719606218145800) (lf 16711884953) (lf 3490145) (lf 134149948997646)) (node (lf 7986405399) (lf 958501) (lf 981874339165716504) (lf 134156391448686))) (node (node (lf 1171471) (lf 12249052440094493458444) (lf 1121531563521802424) (lf 1116991674574110772)) (node (lf 963870386419851410) (lf 8929188018558074372242) (lf 3424553) (lf 6124958618387998687240)) (node (lf 12684992677) (lf 8389369941) (lf 3408249) (lf 7305658333195195957270)) (node (lf 8120639513) (lf 1957999) (lf 963859940924637212) (lf 8120639513))))) (node (node (node (node (lf 1161938600137375748) (lf 12416622761) (lf 1648379043718479918) (lf 1134996726765027356)) (node (lf 81605370723237347941498886) (lf 121509793849485) (lf 16913416410) (lf 954863187500105782)) (node (lf 1261056277933662216) (lf 14564368595) (lf 3309867) (lf 82472499068936)) (node (lf 3288719399) (lf 14832853205) (lf 3219847) (lf 111060741341206))) (node (node (lf 11074117765) (lf 12819226783) (lf 16175194321) (lf 1116982328389730334)) (node (lf 10035389090457605734408) (lf 131405666967755) (lf 17114783967) (lf 1144024267454660680)) (node (lf 157236471259150) (lf 135804250415303) (lf 3342663) (lf 1146892)) (node (lf 3288702993) (lf 8523604047) (lf 774708755769425936) (lf 1654858))) (node (node (lf 92919001391241) (lf 1468216364308684806) (lf 1135043461982863540) (lf 783720904101576748)) (node (lf 1237139) (lf 1712209) (lf 3547567) (lf 963886879429279828)) (node (lf 30239724216359) (lf 5973286937) (lf 3424597) (lf 6125057700878335901710)) (node (lf 168228903354386) (lf 1585318752055656528) (lf 756694357796782104) (lf 9002920926362240368678))) (node (node (lf 24740957921293) (lf 972891882211819656) (lf 1144050111280234678) (lf 963865988708352046)) (node (lf 30238650327059) (lf 14027432081) (lf 3490077) (lf 1135043456478969976)) (node (lf 11342749833) (lf 14832853203) (lf 3285391) (lf 8781559984283183562766)) (node (lf 1107986675685179542) (lf 16644964520) (lf 756694358065217564) (lf 1107986675685179542)))) (node (node (node (lf 1335435) (lf 16711622825) (lf 140203773255855) (lf 774708756708950046)) (node (lf 113810124972175) (lf 990906280989769868) (lf 25502392412) (lf 1116992774085738550)) (node (lf 119309428007063) (lf 1761367) (lf 3309875) (lf 9002686722688942260232)) (node (lf 61026049777679) (lf 16980353237) (lf 3506557) (lf 7748524306153106620438))) (node (node (lf 2617319431) (lf 21475295280) (lf 2007283) (lf 783718705078321192)) (node (lf 114908697059465) (lf 131405666967695) (lf 17114587327) (lf 1080976071694614604)) (node (lf 122056462221454) (lf 135804653068439) (lf 3195211) (lf 6124994650483552600078)) (node (lf 7583703057) (lf 14967070927) (lf 900809545336029200) (lf 2015350))) (node (node (lf 900812294115631236) (lf 113263121064130) (lf 69827109511223) (lf 963864889196724268)) (node (lf 12147990681) (lf 5436465169) (lf 3408145) (lf 1135023665269669972)) (node (lf 100617059377319) (lf 16711885015) (lf 3391835) (lf 7453232281387094294542)) (node (lf 12685058213) (lf 1810649) (lf 878297595049787416) (lf 130855172161606))) (node (node (lf 95118293082253) (lf 1486237360290619402) (lf 1693419988130136120) (lf 1135002774548742190)) (node (lf 118208171548823) (lf 8855378520966094717072) (lf 3490079) (lf 7600743184681767469072)) (node (lf 385069) (lf 14698569931) (lf 3457393) (lf 91269531746326)) (node (lf 3825655849) (lf 16980517037) (lf 900809546141335580) (lf 3825655849)))) (node (node (node (lf 1089541) (lf 12685058205) (lf 139654017433774) (lf 900809546275553310)) (node (lf 927828394321764490) (lf 43435743043599) (lf 16980549821) (lf 927851485340483656)) (node (lf 19059671069) (lf 65426781003799) (lf 3408193) (lf 8781388844198808289288)) (node (lf 1071961176731410598) (lf 9298154428528259072156) (lf 3441023) (lf 9076870023447705403414))) (node (node (lf 2617434119) (lf 1548473) (lf 2007157) (lf 918826693899681832)) (node (lf 936828446616682632) (lf 131405532717199) (lf 3252619) (lf 954876381639639118)) (node (lf 1351843) (lf 9076798002144061472918) (lf 3440973) (lf 7748308128972945932302)) (node (lf 16174686383) (lf 17114587351) (lf 963859940119330832) (lf 135255903092846))) (node (node (lf 122891) (lf 12101460473106039095304) (lf 1684415537923153974) (lf 1144008874291871788)) (node (lf 810733705035399300) (lf 5436416017) (lf 3375385) (lf 1135024764781297750)) (node (lf 1384489) (lf 14564368537) (lf 3408225) (lf 111060204470286)) (node (lf 3825655847) (lf 1990819) (lf 927831143637172248) (lf 135253487173706))) (node (node (lf 7526974222789667537028) (lf 981897982089117834) (lf 16712114393) (lf 927840490224205876)) (node (lf 963857191877664914) (lf 1522266157712302098) (lf 3260711) (lf 5534662808028219293704)) (node (lf 3020201997) (lf 6241869901) (lf 3252619) (lf 8781388851895389683734)) (node (lf 3825639449) (lf 16913399980) (lf 927848736091652124) (lf 3825639449)))) (node (node (node (lf 9463472261) (lf 16980091037) (lf 1657386792661942320) (lf 963859941058854942)) (node (lf 9346855575561) (lf 100948774286038799349235726) (lf 210015244697694) (lf 1080973872671359048)) (node (lf 120958896808076) (lf 103367511432038939215151126) (lf 3522881) (lf 135249057988616)) (node (lf 3288719401) (lf 6376087583) (lf 734170311808974864) (lf 108862791794726))) (node (node (lf 22541666230281) (lf 1630403) (lf 139104933028053) (lf 981877088682983464)) (node (lf 1204243) (lf 8781587041621250719886) (lf 3350935) (lf 1080977171206242382)) (node (lf 774711505958748292) (lf 8120901719) (lf 3195219) (lf 1163278)) (node (lf 11879653521) (lf 17114587295) (lf 1134996725959720976) (lf 7453376408669798318116))) (node (node (lf 13624254603) (lf 119310502125705) (lf 136905775308983) (lf 918829992434565166)) (node (lf 1237015) (lf 16174948559) (lf 3490073) (lf 1135026963804553306)) (node (lf 10920724719606218129416) (lf 1794139) (lf 3514795) (lf 135249460641806)) (node (lf 65424633159703) (lf 16712081609) (lf 1080953530968047640) (lf 135255903092846))) (node (node (lf 25840603766799) (lf 1495245659191222284) (lf 17114833139) (lf 1144013272338382900)) (node (lf 1253401) (lf 8929206032956583854226) (lf 3457321) (lf 78074452492296)) (node (lf 11611185293) (lf 6241820701) (lf 3424633) (lf 7748380190965030502422)) (node (lf 12416639157) (lf 69826572574799) (lf 963877533110681628) (lf 12416639157))))))
set_option maxRecDepth 524288 in
private def p15484 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc4c43a481783fa0d2440b487f90fe08ba2afc3ab094111be2af846e89bf08bc26f8102919315542a6831e8ab70e242ad457d80ae15f2463c18d080d213e05c884f01752316129889b049d001e01d80069187094416e8252918308740d88182917f10c424448bd84ea0b6c13b48bb885e124c24348b9875e09d245bc4a50821138e08b812509d2138a419c4db106522d6013817f028522061c383ad110122ce130824e9163012c02882eb109522be028804b115b0d3417583d4915706bc16c841e857708fc120840b05be0aea454c07f0251229e0fe846a914b0efc09a417d86a60d2c128417982fa05e411e48a3844a0edc450c4610961227e03082b504e5216617583e882a7054c11081ff10b1227611583bf0265103e114840e91370eb444d440f8776103a1b7c36f0869226e1a688429133088c07983b90269225e02b8006912b0ee40974893876a0f52448c4a508c510ce0ec80c10972052a0f4c45f03d10326064832d08660bf23fcc1370ff1223e0e180bc911b0d341ad80f89117108c4448229082122262118414910f108c1fc488586be0a4413b482187562082441c5910941220617d8370815302a4026487f89ce045a43ec41f1076029243dc057010d21e602084d090ef04941e3c4c7078d21d60ed852c90a7055c4294873831e00cc0a4487180420052437c67107fe19aa436c4c50a3916262c4883b10711fce3f9850684db016c136486b80be0a24139486980aa05c2207c40f0961219e08f821701b52196113813290c709541f448618442217e10181e490ab0eec15d4517818a2152246c48d098a145a42ec13707b515c60b9857090b707444154859842a06c411e4583826e160a42bc80102e121560ed81c690a70724415415182c20542428c16704c20fa2424c487090a0894424484f803e01420f4c20508f9079e0f4823303cd0e7e1db848886c70e7c1b1436b87d20f94107847c86cf0d9c1b583d4886b10d4180484d843e121a412c18d02e12036277822e900f0624019814c8fdf1fbc0b8453d8a7a155a379c34f08f91bc6084858b804201422c0c50502e115f60c481708ae3055c09f450f8976143c0e3456186ba036a2afc57d098a1232124c0390491156e2178495090d115624e84548ab31bc437944f186f613c2289c207100d13be2af84ee800f144c00345118a26144229ec5710a7914e62b885388a9b16042a645478b02151a294c5810a51153e2c5854e8a6b162c29a43c78ac20f1a2abc55b078d15562ac83c68a3b155c1e3451b8aaa0f1a117c51d045d12f628d822e800f12f400344b38966001a0a0c137028114861a982668a3f081c4124519840e2032139c24104e50bf612182fc84a308fc128424f847e093a17fc24305fd0c06121830084ef090413b41518272054213ac24104e9054e09c8152827f04dc09f4143826e050a28ac15d045e146427ec58109f90b1628a822e857f08bc290851e83370b141e682be8333066411a819a8b0f031417a4577886a0f6a04fc09f010d0226044814c896b12d40034565829a12e600384b909f114b601d852c881315dc2b284088ac7161c2b1452d8ffa0532270c52d09c1212e0dd80b890930ec42584847876e0cca422c2ed038602ea421c2e307120f52420c34d076a20fe16e83d48aa30f7c1f0804e89e30b4413f44d3878e134c0944363824a0d8c2a884f0828300a40a0483d80d204661c181188a5b1484296483b8ae613562af84d4907306bc16c80a289230e142488118906f07f41a481030b0a11ba273c55f09cd20d611f83da898f131c27845538aa61082260c4c10a8e0c0a27fc57109fd136e2c084da9067146411744d1820e029c26d858109a116162c284df8abe137a418c1a3084120be03080148b2703c408944d389d21552261c4c309a5154626385508a1b15ac274c59309d113de27b850d038d20b608480c701f101b60368014905704dc0a0482981aa11122c1c1d10052050a2b7c4c30add14ae2c185710a55163e29485810ad9140626385008b1306bc16c8420898b162c2c4449189ce13142c784908ff7016413644fb89f61fec124482787760f52412c1b9027a05b2129c23f04a5099e1718266902b0f1c40a830490430f1c410849e90470f1c25188218b22155237ac38b0de9053e110814e902f08bc40b8518829f06cc0a78194903b20741b847e7847608cc3f346f181060204378481f885e0f6a37ac3af07a91bce379807f0de9145e28b822e903b10d417e481b826e04e40b648198862118a40bc46d0aff13042bf48158aae15162c585448abb13142ae83c690270f2c15e45918b2616420aac16d02720552408c1b9042a04f40c1480f88620f6a406c13d101708540e94809840e035a403c215037208f2291c52305f1022604484f5099715dc2654805894a119a25bc4cb096e13d40a444e58b161392401c41f0aa708bc2b785710a3515262c985488a7715ac292c5930a7514262a98524897f12fc28448018a0e12ee00384b9897612e23ffc4bf09f51ff627d824b0ff712fc29344c98b0e13223fcc02900291fde17c824b0a47148c2c3853e8a83154c2a045678076052a285c0c7002913ce2858587006e13cc0a5450d8ace14323fac7eb02911fce13785318aa614c23f8c5870a4514162bb85048fdf05343f6c5030fd7161c27947e9807605323f3c1390329) (q (ReplayFast.packedGroup 6 0x4c06c820903a608e411880cd079e0f241bc83890ca20a2c0f785b900ce1c9a0f7c3d106e604e405e8109008e078c31f868b034a07bc43f4379819a09341fd430585fe0934066860107120fea17fc24d07ae0d7c243424d870e004c005813704320e5424a88f103a50336066849b0499033610a83870026002c09b880b047608240668182849b08541c3830506be09341cb838c849b08541e783c9026e09341458182849b0e1c2aa830507e20de40dc81b103760f5c009835f05fe10dc1b984910d9e1b8c2df866f05b2130436b83e90dc60f3c1e488cb0b120ccc041824d0d850de61f88393060a0d7c21b8215079e0f2409b828b1256060c0d88378860b14dc182839307121802182c21507ae0e1c22284370aaa0dcc1c6811b0bf217cc1fa83df060a17ba29bc3d7070e111421b855506e615dc36f86cf07121acc1fa83df0d460c161a184f1060a151c29b438d826e0e322bbc4910aab08540328137030606f411d81d30936156c1fa44c187360bcc19d84c10aa90de630086070b4217ac30182d906f216342b78830871b0fd40de8182870f0e1c1c783d7090d0ca60d780a48023004400783da8617031c08480f6858310c447d425b848615da036c23f003e04dc3f48167019601b4038c261009d00861de808f05c2248444e813310ca08c41198235044602ec05c882d0042017c46982c080430b8405d80b9018e008411f87f904b5008617080b9018e02ec084802101be0af4120807110e21fe448e80d901b6212c37a81d3069e10dc19485c902de20dc32a425b82120084063825b0236035c06c830b03a50ca62e688370cd901c61c6827500e2036212dc10900420ca41ea825b123623b23fec7fd11c50da616e82e9116d0a9e153836907a923362d681470b511fa601188cc813f027c25a44fb8fd200ec27d44b7896e021a4a0c3f107d124fe21188b6927b10c442e493b8afa1fb440347f38fe605c23a7c16d07d11d360c488e285630304158456186aa1582224c74f0ea20a543a6413d827a112249cc34b071e0f5249bc22301f204ba49ac0f90261153e135837706cb14742a7836484af091412b4933848a0a8a498c4fd0ada1082497c42307d1172e02f80148b93172c2e480148b9f04e40f145c98b9205bc2e645cb8b9605bc2e7492d8436060a495c1bb0305212e037884a924b01c449248e785ce0fe20e1c2ed0385148e01988e70066148a494c05f10e1164e10185928293062c0a448b1892622ec24283b1070e0dc2449c021021222c227bc143027e07240ab84f68723035c06d8391023d0e361c68892924f0e5408f49258726047a491c1f5058924861de808f025d070e0e180b8923f08840db823c91270d2c449491d870e0d2c1d683d492370b84127491985ba0b7c1f249178026002c06d439782360e5a48ac2e505c60f92086c10d021e244e1f5891187ca070440d490f8446079213bc8bd104e09da442c20704160faa265c21903a5027e265809e8a4f149c2a18884921b09042bb48ef803e23ba46cc2cd11b1242e120880e9213124c24149018566094a279c1d909e5218e1208139103d0ac601b82b0905f0ed423347f1848220ba15ac0610569101e20382468acf124c1fd407b83b6201a006c42307c90026004800d00f5091e01d87f10fd6091c43188e28a7f10bc480451783be201a17ac31305ea14fc2a187eb0a22159c28b48b583b2071c2b3c1c9038a20ac0ab856688e304ac04b442d885a11c4222428989260fd203dc28902fe01ec45a486382ae218a279c8b511b607240ab84f3038d241e10081e4920b08ac25844078832101a481c17307f124062498448912f00cc44b48ff8a920c8247bc05b04dd239e27c814a8ae307640ee87c88acb214c28b44c7894604a425dc4c70b39054e0c584bb09f2141c0a941618316054e0b885710291032e0b38141019623da0a8c15102c220ac0a9813e8a5700dc0ec85648563076428741a783de069a146c46d0a56095a145c28b05190a0e158836d06d20a0a42bc031031a215a158c277056209d244fc22103290ad644f82b5049e239c12948fd86e2122222cc57908b123ee25284888a47014c25d44f789ee052a125c3150a46092201cc3150072092a47cc2270261092618a8248854b0c4c125428d851a0f52141c05f05060f54152827285630ac414148f78012098402848f583a6085c06c48f381860c5401c87f691e3082406c40cd8236036203dc0cd00f523be14580b300f10a1e131804e85070a0c14348ed84b60132449c277117a224a3a1c227082d1d063a18745052a1d02475c1b5017506060c0817b047923161598277118a09ca1c6c387071a09d2474c02501b50a9e02f82a7050609ca442c24b110a0be2143c28707a9239e44d827691cb06dc0ca4433806e10ca468c1af11a123660d188d890e3031c43840a9803e02a246bc34911ad229e1a488a6900b10c4402489188622242471c03b029123861c2848e85770eec15d48a5845622920f4c34f03d1223e176888e8a5b0a740c7852c91bf08d411d81e284fb0dec13e48d185b2028c41d88d091bb06c40ca48db804e05fc09f44bd8346107a0f6c1ed09792366201841e91af07f423641a7834e0afa46ac4db0209154e0d782d90aa50de61bc848a91a7108c20948d1835e107a467c05f051209d2466c167027d232e23883e690eb) (ReplayFast.packedGroup 6 0x26c32e83b902560ecc0a3869b0602131236fc139047608cc359c423032d19d609c800f047608cc1df809b0c6310340cb460387ae004c09c81370d1a09ec12980f90da6039430084530c061b921cbc03d03da028c033820b040a084411d85d1072e01142d5867501760d641ea863107be19ea318c3990cee17443398013027208ec1198419035a0b3413d80f90cf203943188659082a051c20187808c6301f409c8197011a0ff4309841f0a1b1434094427b8272003c11d8233076e0ee42088197013507b6051820b042207b413d85d1072e01142d582eb0ce907b610786b303da0bb41f441ed8422082c107863103da1acc1028673014604e411d82330d9e17e40cb46b38422082c107863103da081433982c701460bac17485ab0cf606ac35986cf8b5619dc09c800f0cb202640a380830df91ace09c823b04661f9c0cb807d07fa21f2318c00b00960bac02845f9884e0fa228ac5cd007e16a213dc211041e028c10281c504f50e46041844884f7174c2a3803f05d616b20f6c3cd014611e409c813704660a8413d8475096214540a381ec84f709ec1e983cd08f2004c0078205042208cc23a8427077a0dac3f382eb126a025a13dc5f9072207b609c823b046609ec33881ed032d0e46009820b0422002c1e983cd08f2081411b823308b612c421383bd06d61f9c175807d072201940e2868d0b1216b22fcc137027211e415083cd014608cc0c281470a2a116c1de84b08a2b081413d8694877b109c20a42a18e32072c38a427b88f204dc0518139040a07ac11d823303da065c29b827b0cc21a140cf81470a2909ee20283ff085219aa0f6c4270821028e23c8067001604e409b820f04160814108823b046618c413d84750d660ef431c82a1079a028c0f688af032e12c43178645080a14de2fc87168543083c1de847508f21acc13d82110b8e082c31882050c66019c009813703d608ec1ea839905420f7c36780f90c7a14dc1a08601020a114c26b864509d20efc092860c8d9f190431c85c70c66004c09c8137076e0ee4322841101ea18341ff80e10f02076c30042a18732171c319800b00a218d415083470772041c306857d09ae038442784e900fa04a21dec6b30416083c3188479040a084435183bc8d6709ec105820f0c6211e4005820504220d3c1ac805105411a8e16e863f85be0fa22fcc1cb0e4115f62d2800b009618e42e386330026003c07a860d012e03842afc0810ded0a862e38013026e03e429b870303961c3a13dc475041e08442e3855f0bf218e41e6847b041618c4102863308f204e411d823303da065c258862f0c8a101413d83e90c6a0bb42be427b8c5e18e409c800f05d6169404c80830ea2076c3b641ed8c660ff4213864106d60bac2d281af115615bc0f640a38c720f3416385c70c66004c09b823301f218f429b83a106821804229864509620ff421384150c820dac3f382eb05c601f42d28637035e22ac2b585730a4a13542ae82a104f6028a2afc47b0416083c31882110b8e0814319847900ce0f5c0098139026e0f541de84750abe094c07c863d0a6e180422986450c070ec418081db0989157e23d847908ea083c1088205041618c41de863900ce0f541cc85c70c66004c09c823b04660ee41db80f50c1a1914070855f0c6a0f7c320841107fe1e5c0ed87808abf183401e8139001e095402083e90b4a211403e809b0252065c27783fd0b36157a1dec06707aa0f5c413882f0b8e18cc0338013026e0f5441383bd076a191407a85330c7a114c300c77903961e622fcc2e105ba17be2d280410c6917260ee81d90e3516fe34b82eb0b65168602185d48afb01042d24577807e01142d74483876e120a2aac62f0276191a2a3c633008a1a0229bc63301ca18f2299c5330d12038430f453381c6039430a44c58efa1e0c189877e8983171c0a385cc897f192403785ec897704e448344a3824a12ec24f42c5835a0b1224dc3a507561b6221ec43d03f211aa24ac4950796019c1e68827075e04b224ac3d7002604e4043826f04a612541d9812b0602079c24d81d90d121ec418a87b48937021c24a812b0ee912561378087001e026c1e78775027209bc007808701360f3c0f38097036a01f41cc81d90c2a049c277859b093e1a5411484ab032d04b61eb8488810f0f5c0d3808704a61ec2043c3d7002604e424d819907fa09bc096875f052e021c35c83010f6a0e7e18a878a84df0f5c0d3c3ad073d04b609c8199092a0efc09688e50821021e14b818500760e6402d813906be0ec41d9826f0d8a0f3c29785330946079c26487eb097e1674342808711c6069c2be449b898206240c5849a8983198414b829509371db4255841687a30f5c00983d0860f0f5c009830705f91256009813901ee0f3c07e841708df080c11281e488730d3c00643fb89020fd21e8c353069a0bf2155c06704a2093c1da82ab07a90f3e009813901ee218407e43c982ee00744008868872f010401f867507c618c21cac0130016044406c439386b6083448843878372206a08ec6c1048a1a8208dc9370265019e1c380670026002c06e811b023a0e4c1ca838d07f50de60dc83f6860b0b4c21042ff898a2382164c2c904d60a82126c1390362065a066c01300160372033c0670ab60de2033c24d019a019c1c983fa83df10e42374067860a0bfc09b83870016))) (q (ReplayFast.packedGroup 6 0x45629f8675042a04f40de842f092611140c0818300ca0f7c214842307e211dc2168243047e10dc243848510920ec415d8847120a0b641b9838b087e045431086ab0d921aec1d482d0822b10fc19e848b09221a4c08a862a8303074429f413d885e124c33a824107ea060409e88db07d20b8c2fd418189260fd4217844508ee090433a853f0416099c2fb83e904c617c40c085fb8ab60a3a2f8c42f092611141fa853f0cea11dc10a82350be2060a2fbc67509260fd4217844508ee144c29f426787ea099c1f485138a2620442f8c28b095e1212133c23f04cd122e2fd86090bfe17c42fb837d09160e84165886c8d47108c25846758ace124c1fb82e5085e111433a86a28d67062433141df862e077c34445598ab21bbc37580850dd91a9635283d4810f04e43e480870fc91a9603383da8d4722ec1c482d88ceb124c21788bb0ce70ec42424649894a1dca2c2c8d70692009e2c281028013017c01381370012005231fc05710e61fb4412414982921fb42a3414b83b6052a301c09711f20262300c3130fed17be2cb854d064103ee09980fa8afb09140408764887f17c424886a4871f10fc1c7830c8883086422043598cfe19dc30983ab0cb103fe07f85ef0af90b46168837b06b117261bd83430aae14e427845c19106248a220c20b0882074a1b6c27306da028a21cc34d08710cd61e683d3066915de1db85768b430b941ea4577885e24222bac2dd05d6025a048c2e10121105e45b8417036e227a0e7c1cf047915b61e988128507017c141455f875e0b6c1ea4555848224a2048c09111d5151e0c588688a7707fc0f2823103a514de014885a8a1b05cc49d450184c6013227fc8f501b513f611c823b03a5139e43380d889a302bc04b44c784a6230c413415f8456057a167c3a3059d13062748124897f0704100823c88f721740c14479894a104a23ac2d704f504ae165812a87570eac0428405098d10f6106816c87ff2364042850c85470b3420188d90a760a8a1dfc3f511820fe2008c0111189041e455883b020d0b4e20082d310450ece1c2886d11c10d661a18814868f087c492432988e60f5216cc47707a90b3e226849e854310fc23e40bd846e02f213dc07f04230684052410581c207c4082420f868a10f2102c2cf01020ea426941ed84220d7408941ab81da057e1df813082bb0d74108847c82770b4c20f412b874224ca091c3490ab9046622d86f2822b0e9407584e2820f0b6419440e38736038c09140e585ae07dc43c40bd8472086410e816d0052050a05dc4230821014602d87ee808701441e5847900860f5c1da8013075e0c04108820b0255028e1ac883e80e718fc1ea40518086019c107847b0d460f52025c5770b42167a021c04303da028c03380130016083c1058205042207ac11d847b08ea0f5402580e5017601cc1ef8051017a04642e986730d020d1c06b8107022a137425f84ff027606940af41198356076c388407383da012c10882050416083c23c80a3008611ec05d806707aa0f5c009800b03d608dc11d823300e610441db83b280e704e40cb839700e6051c33581ad059a0464498815e8233051c32c8013001604dc2aa818300de035a039c1370ce61a3432d81ad11b215cc2ba84e70a02057c09d8649030601cc03284bf02321a0a05dc043014611e40058139026e083c1058205042207ac11d8233017619cc34282a100a20f7c34681ad059a057427e856d083e23641fe81970cb502ee02581ed00ce11ec1ea8475008611e4009800b041e082c1028211046e08ec05d805107be0ffc13d80b901ae249403783f888e3198435f84010d890ece1d883b287ff0ffc1b3812b80ce004c005812a87ff019c1eb801300160ece180812b861a036a072c01301ea0ee407c40bb802604e405d85c90e0a04ac07a404b83da019c23d83d508ea010c0518479001604e40078137041e082c10282110096039415086730d9e17243f384710e0903960f6806708f60f541eb800f01ca0ecc04b41ab82721722072c0a3040a1f9c466820501461f9c1cb8211041e0114005804b03da019c23d83d5008611e409b820b03d608dc11d82cf01ca0f7c0d586730cb6020c38081cb0df506ae0d581370d9e051c32e8347020e134426e806509fe060c2aa815e81cb0e5c20a80e50cd6051c34643978d0a051c33040e5826e0394339865b080614da072c013026e1b3c0a3853707fe19c41db83bf01f214cc2af8610808b13042e9404383da028c033820f040a084423d83d5008a03942e985d70b3e010c2ea83df0bbe151c3f384c1072d151e09c800f047608cc04c8097032e0efc208439782721f9c20a85150806020c3a840e583da019c23d83d5008a0e5c0518479002604e41028211007e15dc2d685b308ea0f7c2dd80e5076e0ee413d84110b8203d42d187e707fe038428a81470f01039601f85ad07ae004c09c800f026e094c07c85b701ca180422985c107620efc1808097098a1f9c0a3851488330efc2a34045847607b401e80bb008a0f5c20c83b3877e0eca20cc4190272003c11d82330136065c2558410808b08ec0f6803d017604e40078211046601142ef86750a8e1acc04d454787ae0ece1d98488808b11d411d81ed007a02ec1cb80a308f2083c1028211008a180c1ef85470dbe0394070869b0772185a36fc24f07ae004c09c800f0dbe) (q (ReplayFast.packedGroup 6 0xd7426383d5058e07640e286790882034c06784870dae0bf436385fd06be0df43d0879f022e1fdc12584e507520b3428e41cb815e025205ac0b5001604e40078199036615d402741ad826e0f5c0ae80bd014612a42e784650d12071433c84410dae129409c876f03ae06b42fe8649070a062c3338197033a21fa0d6c137042e074c11e80d5086e0674363837d0919057609c81e70d12057409c81e70d1207640ee87a2833f0f5c09b82171052074a0aec76f025b076c3ba40bd814608cc11d81eb00861b5405e85db025a19e40ff82070a6618f40ae8139033e06b433386310da505761a484de825b02f42ed80430daa08ec11980a3027204b40f382010896129431e81970cce067c40b412d838a1a2205ec20304121a240e286788147028c096815d017a04e40f3868903ba071e0ed877a817b02f40ae86d90936028c1eb80df079e199c242816f024a193c27783ef0b361b4c20084a082bb04b4051813902ba079c0d2818707ae04dc24284410926010c009800b0ac211f20aec3d7090a124c09c80a3002603f407b820303ca08d41e780df025a02f424d813702ba14ec0e3830b02da0754226866d0396190a0eac6710c8a072e0cf84c11245071e33f844d0cf9069622684510d29061e37484530d1d042e009810b01ed053e24a8792825b028c3d740bd8c3e18b40518139025a079c30a8453017a18743ba85330b8a034c0e28612825b02f430e862d0c3e0e8c05183d70026037c1e780fd01ee18440ea820306ae121424482a106be189c226833f059e165c2ce857f0a9a0c7c09c8137018a0bdc2a18511038e07e423581cb057e061c3dd40bd874e004c30f833b0c5a028c09c80bd0c4e113416785970afe136c1078613025a03dc2e281e70a6607f4081412d843204dc104849303a502f609b84410c2602f40e28614817b004c051813903ce03dc249815c8147112c40c814f0146187c31683a3017a187419d812d093e166c23983af00ce157c1ea8619058e0dec2ae40bd814618b430f83a3029e0e9c40c83d7089602f4244418181a203da05ec355026e11043098067075e157c1ea861905be0b8424f86250b4616542ce81af09ca0afc41e81f70bca03442e240a3829e206402183d708ce019c00980bd0442173c07b835d025a0ebc05183d505be010c1f4830b0366206a05ec14f10320e9c02183d708ce019c0098139030208c42e7848901ee0ebc1ae80a307aa0b7c1f48109017906060c08819074e053c105849b0086112c03383d70026003c09b8489075e028c128847307aa157c16382df05c202540cd826906de0e3c0d283f90372060c1c38065007a085424f85950b3214d4261856f048609f4332827b0b69090e35788310cbd085635386b50b921b420d2c49b0c8a18f431786350c76190431b833d06f60b4a0c0c14f001e069440c820b0302025403382e108e60f541d788be8417108c23c41a5829e20641eb806704a2028c1d78488830320641d3814f0302055c033800f0336069413a836d07d106960a783d704e212220c0c2df07be09441f68214829f04dc40c83a708820f5c233844b029e08d411081810c3e18b430d86130c220e8c24f84050b3215bc0d2860d033e17020d2c3e111b218920c0c0430936060440d803d07c60f841b981a5093e165c2cc859b0a5215bc277820b0cc21a5c35f82d50979082e12186670cba0cf41658256834b126c36c86c50ce21a9c37280850415060624d813708820604362867f0c8a19c40cf8085124613a40934181893e166c2c884ef0302090c32c862f05b206b40d2866b07de191a121c085024d060633b86390cc2067c491414f874e04dc40c844100860f5c233844b0272173c06f824304a6126c0a782c5093e166c2c884ef025201f420b819903020d6410f823d033a0b641d589230c710b66491862e858b19fc3058645043e07d416283ef123e0b62162c6c5027222dc37282c509d204a403e8085033219c20a7c253074e2064021814f0c16087c11e81b903660b6632b816f0ce1053e24d83d708ce010c2e780df0896127c2cc859b0ade13bc094807d029e060410f823d097e06740df8373083a16ec04086be84a704dc40c83a70882010c225861f0c5a179430983a3043e127c11e859104a618340dc81b30c1e05bc3084253833a248a121c3d708ce206402185cf0486112c06f83c307460b64129838b093e1654272830b022e0e0c1bf86190a421872121c44b074e0f5c23388190086173c06f82d90c5a090c3624321878a138a121c3d708ce206402185cf01be1b641d2812509da15bc40c8043093208f40ce83df04861b9216cc2d90db218b436286a7074a091419e81250642153427542d985b20f0c1e0838b0c2d0f0e1c5861e87830cf41c5861b048a17bc24f43a787ae121216cc3c107860e8c1d382d90d3510b630f861b0c2e108619e8245059623fc28d438b8936128a1b9c47110de101420186e485b31ae430d86c5067a2082168c3dd0fb90b361a1833d0d8d0aee15783d4842b003c16188b9033504562178493088a045410a8493085e099c23b84290d490a8e1148484842b124c1fa842f088a11dc2ad853f0cea08541f482e3051f0f54133c673090d090e1668420842b11dc24983f5085e144a105c24505450486090830f0a6603ac2e941818c1617ac1d585f4827b0e241b883cd051d) (ReplayFast.packedGroup 6 0x173c10081168193038c04388c3017a028c1eb80130272037c07e80f7044a080c0f284a508ba032424382251232245400788bd058e002c0ea809b01a60bb417483ef00f2049431186bd0d3a16e43568651048a02040358724824b003c04d8125036a06040a740d3824a003c45e82c7038e0bac069833f0dba19b436086b10dc209ac20187b281a7034c007809b029e186430d86250b461844135840301061d9a0e3c00f013604940c080d3029e06d630c86170c360ddc210414f829e1aa41bb8876829f053c2a7865e83030cfc19e86a0829f02143a040d38c461af436d83ff0cd10326051801301fa04e411280f70406079422e84a501be038c04380bd090203240698181029e0f4c1e682c710860b6c17282e703aa04940da81c70c3a0df421641c783ba071c36581cb0d7d077634c86970b5e0df410241c7838e199433081cb86fa10820e3c3ff0d6e16cc1be807f09a506d631486c30dc60ffc3374181879a019c0078371123209ca0aec2dd07c9053e19f833b0d9904961d283a10c35034e1e9806707ae034c223830c8193028c240801301fa04e411280f70406079422e84a501be038c04380bd05e20dbc0648125029e05742f28607074a0b1c18f85490a360e0448a85f282bb004c0c0414f867e0344302412581be230c0a783a5024a13ac2a68321063d053e16386270c520cfc1c288c90742186c16d82df05c2066c30c86250b4601f4074c0690b11038e05180130272112c07180fd08de03da071c44b010e0b1c05e80a307ae004c09c81e701c60bc421a82fd090203a40908319062203440ee8691076617b2074c44b0272071c074412985b60b7c1fa40e98272079c007861501d21a1420782e10cb616b404a807f0e5903a630a813901d21cb404281b481d318541d2800f00fa15d4094868109d60cf4122854d0639038e225813903ce021c46180bd0146003c09b80e903b618540a780e30626057434281cb012e026c17382ed015a0efa0e5c1390e6606240dac0810cb616b411481ad836a06520aec13903ce003c20782e10cb602540c4873281c704e407481e7001e1e3c0718681048a1a1420782e10cb602540c4873681c71854007857505d60b740718736829f021c46180bd03be0c6c3e640e38b5a0204342408781c6057404380cf86ba044406740e9898a06b43e283150f91021e0ae8251002603a407e80bd0146019c1eb8139001e0f5441384a7076212bc255830104ee075404d814f098a021c0d6c31706361f0a043c139035a021a0a7c00f00ce028c41383d5095e12ac0ea809b076209dc00983d70602129c0ae825101d203f405e81cb029e125404383150fc5072e0518067104e03a40ed86150d0a003c03380a3104e0f5425784ab03aa026c1d8801307ae0c040ae825101d203f405e81db0d02196c1048245010a077c3b0415d81c6004c07480fd017a028c0338139001e0d6c0ae84c707aa209c25383b1095e12ac13b81d50136072c30a86850cb60214224820903de077c18d876083df12543b441cb8272083c0ec81dd0ae206b618a87c481c7028c03380e304a2097426340e381c6028c07481cb017a048400980fd03de0fac1058215067e06b210ac20b01c607bc1f280a301d2072c05e8121002603f409c8215098a1df408e836f0816215210ac1db0f220474207840b0cda062c3cb41ad82ae04e422881f30f061e44236803b0af613a42c285c50baa0e941228129035a015c0c484b68417004c1058435060e0d9a105c0e90ba6038c34781fd017a0d0430a83a503de1a041f583e50382028c0e58121002603f409c8137098a08241e5820b0d0a103c20584b1058608cc03e8155025200f446a84ea841709143c2420980ce0f54413820883df038c05180e9039602f4090801301fa019c0ae820b09020ec41ea833906a6083c2e9868f0d0e1a440fe837d03dd083e09c812d0989082e05e80e9024204e405181cb002603f40ae84c501c6019c007820f04ee0d4c105821504960bcc12186dc84971b34121c4510f15082e105868a841f04e42628067001e04dc3c581db0d16083c413840f0776215420582bd06a609941f38095122e081c0df8154842b076c3ca420f82721314033820907aa0d4c105c68705e61e22104c6850c2a003c25784ab03aa196c04d808503d7062c39c41d58272003c0f540e3814603a40e580bd0242004c07e849d00ce0f5c09c800f08d2075426383d5104e0e641d884af09560c0413b84c5029e076c30a84570d0a1a2c2bc85d30ffe038c34083df0d1a0ffc32d81eb832e06640da809681c7076c165833d048a1e3c3c6880706c20f1c07141d58086004c005813706aa11dc27f41cb80ce0f5c253832908c906b609488a90102173420785d682bb004c21a83d106cd048609085330b8903a60518067002604e40748043040207fc10180f703ce129c1ea801300160fac085c35301b503a6051822500ce004c09c81e303ca03dc253845d07aa0d6c08640cf87260faa05ec0a300ce004c09c80bd01fa03dc112820303ca129c067810b07a9033e0518013017a03f409c822501ee080c0f2845d019e045c074881a822f0fac17483e681d308e425f81b901cf24541fc40e1801e072a067c30b017902d609c80b5032d02f630f80a300ce0f5c0098139026e02f40ae84a70952173c3448465035a03a407380e10bb6)))) (q (q (ReplayFast.packedGroup 6 0x134075c38707d1038e01f806901c2088c1fc824d079a003c04c8132812704e404940e18272104c20882af044e0b740ca81b307d1021e034808702ba1042043c069007e0f5c231808701a602d43ef815d01c20dca049c0930331038604283e681a704e4111885e816b03840c386d4810f02d41eb806908c600fc009800b07ce034c07c8501079a04e409b83e505ba10440428087026a08cc11a816c81c3069436c844f0d11034e11184ba810b04e41138084817b07f42c24087801e057404c406980d2021c22e8429122a045c1f2826304020e1c1fc40b585d60f92043c013010e120405a83d7060204dc03484650882002c05e80dc816b00fc05a889c81a307142d640c98d1a071433d40bd87a60e3a05ac069007e021c1eb8465008608ac10f823d124e05ec058800f07a60f34005828b00f1029e068881c814b06e41f440878852021c17183f4810f04a4214808705ce0fd2046c139026e06fc023816c810f00fc007822b00d21294214808d013222941e680fb0212021a051c0a7035e0684335408d849a0fda043c3d700d211940218429007e08ac043823d06f20fa2043c0430472206c1f4406b827206dc0cb4069807e0f344828427007e08ac1e68905011a010c11d813900d201f405e4069811a010c03486e1010e08dc11d83cd007e24141fe83d907ae01ac32a847b00ca2342035c08d008601a43708087007e0f3448283fd00d62454358406b80d62342034c08d010e028c2b984d5016a032403e80d3079a00fc482804b055e09e411b823b07fa0b1c03480e100ca20e435f80a50742020a070c279026e0efa069c237047604dc369883900ca01ac0c1864e80d304dc19f8349068a1b4c2ed86c710720194034806b01a2060c2f440c9807e08ac1e68905011a010c11d8139017b06540ae8414816b021c046803f079a241411b823b07fa0f641eb80b5017a192c357847b00ca234403e889c817b010c48a40b5811a010c48a89028147021c01f83cd120a0ff405188ab0da5028e043803f079a2414046833f01460ff44558043122a1aba051c087011a00fc1e68905046e08ec1fe80a304f222ac052c3fb0db5028e13c82c707360ddc2ab853912060ddc16383d907ae22ac329847b00ca09fa043c08d007e08ac1e68905010e08dc11d83fd07a60b1c1ec83d70b6e16ec05185a708f60a2c1fa85b1090216e41cd8377014a15cc20d40a5808616f416381230b3e083408b40a38b760ff4163817303520fe420f82db05c615ac20a85b30b5e14943f3807d0255021e1768086811b0f3401f89050456004c09c81e5084e01140af889d126a012411e849707ea04e409b82e307d204240b64045884e0f4c23e836b07ce011416e81b30829021e1708087011a1052043c13905c206b420a408385920ddc29e404b855e003c04c82ed08290126157800f032202c404c4045884e04e409b83e707ca098c0b6403f8272028c05e808707a6230c07180c901a6010c01f81e708fa1e2c09081ed007a013c13183e9008e05a40248229081e0112024c0f7014a12b41de823d05b6125c1fa40458272003c09b81b302da13440ca403f81a6010c0648087118602f405181390952129422e8049009600fc0228083010b06cc0cb408385b6003c07b819b07f622f2022c13903aa03dc022861b0cc21afc0d180830b6601fc0f5872e81071a1409b809d037e16fc0aa833d007a011c2eb810503e220ca022c1d501ee0b1c09b804501020bac0df8155007a011c04180850cb619742e6833d04ae138408240838c2a184431285c50346100c0f888028103020430880830b45011609c800f0e661cbc39c8245052a062c39a865d05c609ca01fc0871186032406980a30952129422e80490096002c01f8045050d020604280810b51011606480d3010e230c05184a508ba0124254804b10b100fe0f688590272003c1f4857505ba0b8c0cc8273016a03ac02280e1007e14542d984030b75038609c87050e1203843854045827201142ac872e81d704e409b87810eee056c38640b58272066430685a50c8218e4317840301021ce2025c139001e0b7c17282ed05d20754139804f03da0f8405a804b0e0a1c24385870d01c30a541cb40b581fe171a027c2ed00161542024c0a301a6117425284a90192021c46180bd024207b401e80b501c2013c024804707c2029607586110c2e168c31280a50c36100c12280830ec502960d082c7001e0b6c0cd8619117a12043148381091e1634261856f014a063409d40eb858e003c1d280eb0cb61a3434085ad067a01fc23a84cd098614942ab80fd0d0a0b6c0cd8683117a0e04240869081fb100c095404f81c200f4163800b029e03f408980eb0cb61a34083804f0d020b8419e868504ae163c46c410785d60b742d6868500fe100c08341138272003c30a8611028e0fa417582dd05c6168c30d8273072103f600582ed05d2013a069c0c9010e028c1eb80d301fa049406480e3010e230c1e980bd0272079c0908117041a044c01e8049008e060407586810b5a0f9416f857d0d0906060c086150c4e185c0f983e5058e0b7c30d81b5848a0a3207ec0c9010e0f34051800f01f9053e31980eb0c1903f62ba80f7045203f420683e4824b032407187750192021c05183d701a712a406940fd87ae04e4258819711be119207bc00f012a0b8404d40d388ca) (q (ReplayFast.packedGroup 6 0x14d427840778b56162433d403f877208ac01f845b066d012e1eb815f0909012601383b900ce0f5c09b804b00ee085c0698043069e11041ea84850456023c44e80490479034e034800b009a029403b403f8772019c1ea82ab007e24141988134814b22144894077809601dc10f802700ce0f5c009892711d202941158489092601d2052c027077201dc009804b043e249c4748939069601a403383d7026204cc05280750516036424482ef061a0abc1968904814b124c03bc0690016013401383b900ce0f5c09c8137122e0d2c1ea8077088e010c242822b113a023c024816d0bf101de013806707ae121c03ac34b01a9012e034800b001e012c03b807507e202940694083808603aa025c02700ce0f5c009800b0096139c1a58083090e035617d830c8107002c09b80a700d2013404180d481b3003c16f842500d60262025c0a700d2002c0268083026e012c06ac44107d5012e01383b9014e01a4005804d01060f5c0078485090e08ac44e83e90096111448e888105be0b94139404b80ce0d3c04783d5081a012a069c00b009a033e09c813707ca010c3a740bd85be0f541a783ea816b002c02689128127009c0338493022a159c1fb834b0b41020e0338013001604e409b8207122205b427e844309cd01a6034800b0126009c077801301ae02d4041806707ae213408f40b58106024c013806901de003c033884107720d341ea82e304e6004c00580a71102219a053c0130016035a041c093004e01a4077800f00ce21041dc834d07aa0b8c13983d70026020c47488810911020e005800f004e0ee4033834d07aa0b8c03c817b05d20fd403b821b00ca029c049806901de0b1c42080410456120411e8213026601f404c808507fa02d405e88d10dc2177c35f80830d5d02f62de859f0b6616c4041c349073a020a05ac5b911a21b6a055c1a3035e16a2053c069001e019c013884107720d341ea82e304e60ba402180270772019c1eb82890de6046419688fc8127009c1dc8067069a0f54171809305d204dc22083f48127009c1dc8067069a0f5417182e905120fe428c811680d3009c1dc8067069a0f5417182e9108201a411a813501fa0fe2047c45b096101a601383b900ce0d341ea806904b20cda046c895004d01a601383b900ce0d341ea8841001e0da40348099025d01a609c8227032d010601383b900ce04e400780f31132088c46f81e7008221041a683d506d20bac0cb80988083009c079813903ce088c0f1820108be0faa01fc2ad049d009e0338139007e01a404680a707aa009c1ae8041044611cc0f24027804e01a403380a707aa023401f889101c2024c06780418082009c053803f00ce0f5c009811b01f2023a049c041004e01a403380a707aa00fc1eb801306b6223408d808f82be023c15b88fc811f057c3a18130808301a403380a7060e0f52013c06900ce029c1ea8307007e0234053806900ce0f5405a80d30896037c19c83d700260364115889d01c611940d580ed004e0d4c1848041017a02ac3504041807e03641eb808d014e01a403383d5016a034c00980e301da009c1a9889d0896037c19c848706e209a405e807d0daa1a8406a810309ae137429284c301ca024c047866d0b7a0b5c020821081cb1a84360811d05960e8414f40d583ee07ec33e864301aa244401e80fa8157004c00581370156132c06b40ab80ce087c06a823d023e19f40ce80ab00ca03942de4027807e08ac1eb808d014e01a403383d5016a034c00980e308ca06ac22580df0672002c09b84ff086e111424080270dba1b341ba86d507360bcc07f402783fa009c45340ed807e08ac1eb808d014e01a403383d5016a034c00980e308ca06ac22580df0672002c09b85db01da0d4c27f85d9086e111424085dd07360bcc1ba80ff863e0c0c2a2854a81db08ac0d585e10bb6227403383d50672002c2ea83eb122201340b480ed004208f40fc85d7093217441d0819f0bc610841c285c281db1754005803d009a023c2eb82cb0369038e115835d08ba24d206cc03f011a029c034806707aa02d407680d38026038407140b5807e01a403380a707aa0f5c0af84850262088c24480ff002604041b7835f01b202d414884670eea1ec447987b4816b057c009800b026e034c05a83550882036a06cc15f07ae04c41118467044e04bc03383d5001e180c139834707da0dcc3db80130016034c05a835501b1040601f815f07ae029c244806900ce0f54183837081ff0f5c01f815f014e1224097806900ce0f541ec801302fa0ad440e40fd801e06ec0d8809881f7040405e84d90dce0bfc30240ed88e62062043c013010d038e07c888d06ba0432070c139121d034e225835d01a602d2053c419007d0236046823300d200fc033841907aa043c098408d808600fc1198013083224d410083eb007e08cc0098419126a07fc034806707aa002c085408780160362034c429079a00fc0098139026e021c021806905d60fa404681bf02da02bc08d4069807e01a4043804307a60f5c009800b026e038c14080a701c20fdc220849308fa119c11185cf01da035a070c3d707e61212053c2e305b601a41e6803f00ce0f641eb8013001e038404c811b014e1222070c03f00d2038404283e881c701a4043804307a60f5c0718467051211f2071c087008600fc00582230b9e03b41fc80e305ba) (ReplayFast.packedGroup 6 0x21041f440658086004c0058139026e019421e880902d90196023803d03820fe2021c04700ce009c01f8841007a0194021806b12220f841fc406b80ce08dc08f404380ca011c01f803d004e019c009800b026e010c034c2df07f1010e1da83d506960d440214065804e00fc1da8067108201941a7807280cb019c013803f10820faa023c027007e0ed403388410026002c09b82db07aa0d2c1a884ff110a036a01fc03d0042009c03383d70026002c09c800f026e00fc0cc81d5012e08cc11480490912011c1ea891d00970d4427f404785da239a020c18b0eb500fe00780210136009c0338013001604dc024803f008201dc1768845115a0f541a5834f06a20fac021c16b09fd01060078021013600f402380410c8e1844330865b075204e409b873d0e76049c0eb81751019010609c818b0e7900fe0078021013600f409b8041008600fc025864d02de1982025c04b0ca605bc335404b8806191c308866d0cb606a41d481f3045e13bc0934043801e008404d8027026e010c08c8373007d01060248021004e019c03b88ad0082012c0218119045a0fa40df823c8097019c0138049004201dc45683e48083019c0138049004201dc45683d70462012c10c80410909012e11b8067004e01240108077115a0f5c1f28119090a122403a821f019901261378026808f04dc01f403d804e019c1eb803d008e0d3417581a707a9011e024803d009602cc005806f004e019c009813700ca0fa41f28047069e0f54041844101ad0196024803d009602cc037802700ce0fbc041804f87aa0d2c1ca404b80ca012c1c3804f0466010c006806a8097012401e80650122012c056802700ce0fa41f583ef069e020c1ea404b8272012c0cc4065807a0194024803d0042009c033800f01ee026c1da83d506960d44037808680cb211403f404f810a0e1a01ec0270026002c01e834b069e0d441a6804d009d012e1eb813911ba0a8c25683ef082100f602481730042009c187806707ae04e4007804b07de00f40348065030a2374114888b09260a4442083b509120aac1f4835f054e055c03e8081013202841ee87e0810304e405083dd0f8d01f609c813700fa02643a387b900ae1fca03ec13701421efa032c02700ce105420984791082209c1b582db051100f60108139001e04dc0478081007a06140c6809503161d1a01ec02700960fbc033808d10820f9409b83e9092607a40218387007a0ed41ea82db058e11040248065027201f2040c08f004e012c1f78067011a21041f2813707d2124c0f4804300920e1c01e83b507aa0b6c163844100ca008409c83dd014e01f6051819900fa0202051c66b0b52197c05583051076028a053c139001e06140c6809503161d4a050c05b0fe5023e0258493011d026601d87fc811f04dc16887bc811b008409c800f012e066403b804b07de02341b98744811b012c1f7802700ce0edc1ea808d07e60bba046c00f00ce009c02583b707aa008409c8097033201dc1f7804900ca098c171808f04662284046408f804e0e1c1f382890231023613181390086045c28f80818192162406885aa80d3025c15c82ba8097019c04183d50852020c024828b07e90126010806707ae04e4007804907e20fcc04180690102012c1ea8129012e105415188dc8103012c0404083804e0f5c1d6848280d3012c02483f300d2250409b804907e60fc401383d70372099c242818304620102040c04907e6019c1eb82e7051d01fe04183e480d3009c03383d705c6226c24183d4809701241f88069004d012609b802700ce0f5c02483ef037a0e34496823104ce121c242807f00960bb444783d5123a0e5203fc40d0499012e1eb8485090e099c010802700ce003c04a804b04e604a420583d505860c9c258404b804e019c1b886a300ce0c8c21483d4809304dc0108027001e0fd41df804b012a01241da83b7082a0dcc3ad80778102186c2d9807f0cc10126013806700920f54034c34f069a0f92024c13705120f5c1ec83f5043a11ec27e81b9033a00841df800f0096025403382c707a6047c024806900ee023c2d485bb0b560634046408f811e01fc32c866b03ea154a047c021004e184c05381c50b261852046c1f5100501de09c81370e7a1be40ad873a80d318342d2862f0c6e19042f3807f01d101260058286807f1dac1ee87488043008401f802700920234034800f0016019c1dc807705ce09cc0098895110203bc273408d80420124034803f004e0ee403383d70026003c09b808d07aa0bac17382ed04e6225444e888101de12141f2844111d10236013834d069e008402480690772019c1eb800f112a2274192848506e209cc1f683e48043008401f407787aa0d4403b408580860f9203bc0b9016e06fc457406980920f5c44e8488809f029406d404b826e087449540498096002c01383b900920d4403388af0696004c09b816b022a13fa025c03f004e01241a68351069e0d2c00983e5111e02944744049807e009c1dc806707aa0bac17680b1015e033a020c08f07c900fe01f80270772019c024835107aa03bc034800f07ca045c16f8427010a0264046403f804e0ee4033804906a20f5416380ef00d201041eb80130016003c09b81ed007a013c01f804b08822254098807d0c0608c424482db0552220406e892700ca01dc06880a10b12133c34f86cb0d5e))) (q (q (ReplayFast.packedGroup 6 0x1ffc288805d00421e2a00dc7ab00fa00ec014818b0f4e01d414a805b0a0614bc47b816106be13d403d88be800f001c120804b00361d5402b8036803709040258029003600ec3ae87590ebe004e0ed80130626017421d84588037090402587a90f5e076c189852d0f55001e0a28199033601dc003801b0eaa016c01bc7cd00fe1f4200dc04b0eaa062433182990f9d001e03b819b0036001c0a280410eb61d6401e875e800f00a40c48037052e016c01d80870fb21f6c02c800703b614c4022806511ed021e0c48297010721d43d7401b828a066402580870332010400d875a80ef066c3e5807700961d5c0c487d50fa61f5c14e887480ef05140cc87570312198c14e87d480e322241dd88d28033015400c804c8067015c019404984d201c201cc1650091007e18a80c50a12150401c82490b0e007c17c40438f36010c431807680a705e41fc402b8056014c0414087852e1aca041c019013d01ee24e8408806700cc25c807a80ff0314000403783b200da000c03300f6000425c40718046010a036c0330a46214c2874007800e00cc298805880bb14443ff8565029501460178706806f030401b84f702e6014200bc05d0e25001639180190dfd000600b80050002076c28684f680cf1c7c00c872a80bb0064393405989f2141c0b0404f847e24f2026c43302ae20ac0e482b0809307340a04047839e050a011c0cb047e008c0368014808b00cc044403d852a21d201ac05d009100c6189839e803f0a4c14d834300cd00760c2887480370a5433140038006010a005c29700b2108c0c482470a0614bc0b8807104d9001e14c87fa800701fc3d4879b018a001c001803b0482012c43588cf011a1eba001c087000e017c00580010006001400b801b0e7e020c3b8801d062a022c28b803c803b1e9400e8283031e044412f804d0b1602740ab80450522093a005c0070482002c01880bf0e7e007c389815b0e9a13e4284886b052200d40234031800e002c01d804f0e7e12cc0c480310f5621ac2118291048d00c614e8030807b01f43d7400b807a02fc005403d803a21ac148873f0063062c0198057112e00c4259856902b21324463855310f500763d280110f55001e3cd8727007a018400e808f007605dc02a80c5096a001c28285270a8e0c4c3d587af056e24fa047c03d010f0ad43d2403d818a00f4393404780961eba01ec03d008e1cfa01ec0870e7e1e9439387710022007406187ab02ee00f2043c0870e7e1e943938713002205dc0ad863f0f55021e39f87a50e4e00cc00881770f5605240ab8086811b0a441af860081171ffc2934047831200ec0234025805e00cc37f400b804a002a043c2610de101260128084807f062c01f400d85220954006401b80361c4a005c00b00910216005850a8107002c2aa408180161fc203fc00b121901f6005890a802b002c00a407583160a5403a4079801610c441a40758ac6101a021c0750f36010c03bc3dd0f59010e178842f008501d6005825b0f5101c613c8173110d01b60118167116601b442880710116070a039c00b07b501be0148150801b003405d846908a9007e005801e806b00d4152406b8016207a034c00b04b5019e1ba8364809f015c39f4011856602ec211804f002211fc1fa8281050a093c12e83d4809f013c480406586ee0d8a025c00b101d007e00f80498482172a018c05703121fd4259402d806200dc016403180621cbc01786f6806300cc018802b0e0900b6018802d0df9010602480410e9501260c4818d0f81011e02a83c8808b00cc25b40439162045201fc0c10a5500f602b88568013090400440278712157a010c0c11169004e06282f4801f0304279400b8016009c00783ad0aed003e01e80930017002c0238027087200fa005c043007e008401380670026002c1db84ad094a011411d820d040e003a022c027007e12941db8013001604dc022834b00950116033804507a9003e00783d50696036a023c04900ce011c1ea400f87a612ec03380130272003c022820d01ea0194155833680cb21041a688ad07aa025c17481950829010e01f802700ce010c4208065076e02ea032c067004e010c1a683d5001e2104174803f06d200842ba84150fce0112027c3b5076e1042023c03f007a109420882db07f1010e497803f808600fc1008047004e07a403383eb069a01241ea4047808600fc100802703d2045a021c027007e228c0f4803d00ce04e4021823511be0794197832b07aa10ac0734043807e00f4013806707ae004c0058137008e08f402484850912013c021806500d6093c16d806880d7226c17483f880870f4c021803d004e019c009800b001e04dc17d84ff01ba047c477859280cb0f4c19a81e10665013e1ea89390095011e01f802703d2019c1eb8139001e08c42e781e5065e03c4195832d07aa12241b8804705ce0b8c05a404784e6210417080b48087009c1eb8139026e07fc29d81d308c20864242403f807a009c03380130016003c09b803f10820ed4023804300f20b841ea834b06a2013c47484ff09fa081c427404f8086019c013803f10820ed4005803d001e011c03c82e107aa0d44054834f014a00fc005803d001e011c02180790026009c1da806705c20f541a8834b11d1010e0218067004e00fc02383b5007a0194034804e80cb009c01f8065076a019c42080bd00ce) (ReplayFast.packedGroup 4 0x76c3d7400180b60002002c00904d2001c11f80c70052018c00a400180ce00040024009800e0024062800d00220ad403e8019001e015c3984019801e004e3c580010e610046006800f0f0d0036014800d056a01f400880c50046004c02b80550e45004e0a28041005a004c0ed84f7029a05cc2c084f480271e2c033803f0fbd003601480230f0e1ca400c871c8013001c00480c7005208fc00a805f0f4d002600380c70052031402780230f4e1ebc00b808100661cfa003c0070a6e160c0e8842f092605fc22383e100d60a24120813d1175001e3d280070f520024005c0390052006c2568179027e050c0b181ce801300e4005824104d201f403984230012007c20980bb05220074062875f0e56062400681d90f1600ac009871e803f12b423f817907ed00363af80570e56031401d802909ee201c03684f900ce007c0b388930f15002e01d80390052009c01081850016076c189805d10ea13ec2bc800c80171f5c005875e804f031401d8039094a108c01080bb052215b4160835f004e1fdc029830f04422012010c42311a601c444484ad057a0b6c029401b91a600e40148193032205e402340138fd2059c44940078f4a001c00d87a9007600a401080310fba004c3ef403183161e9c14a80828043031401d80290482018404280310a4e)) (q (ReplayFast.packedGroup 2 0x124062823f005200040028035009e003c028800c800b0004004805b000e00a40048049001600140178712800b0124062801702a61eaa000c007001201240628029004a0014000804f001b05fc007812d09ed000602d8049018a00a40278001009a004a002c007001200140248025018a00a403c817f09ee) (ReplayFast.packedGroup 0 0x100de010a000c79d000601a43d480070012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15484 : (runProg 6 (evenMask 217) (s15484,get4 s15484 0) p15484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  intro h21 h25 h29 h34 h50 h67 h74 h77 h85 h89 h98 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u29 (R u25 (R u21 Z1471 21) 25) 29)
  have u31 := (R u29 (R u25 (R u21 Z1477 21) 25) 29)
  have u13 := (R u29 (R u25 (R u21 Z1483 21) 25) 29)
  have u61 := (R u29 (R u25 (R u21 Z1484 21) 25) 29)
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
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6309 u13 13) u34 34) u77 77) u98 98)
  have u80 := (R (R (R (R Z6310 u13 13) u34 34) u77 77) u98 98)
  have u64 := (R (R (R (R Z6311 u13 13) u34 34) u77 77) u98 98)
  have u128 := (R (R (R (R Z6312 u13 13) u34 34) u77 77) u98 98)
  have u125 := (R (R (R (R (R Z7452 u13 13) u34 34) u61 61) u77 77) u98 98)
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have good : Claims4 f s15484 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1444 96),Z2796,Z4170⟩,⟨Z309,(R u118 Z1953 118),(R u125 Z3134 125),Z4474⟩,⟨(R (R Z587 u10 10) u16 16),Z2135,Z3515,Z6745⟩,⟨(R u118 Z1141 118),(R u48 Z2362 48),Z3861,Z7328⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u96 Z1603 96),(R (R (R Z2866 u52 52) u54 54) u64 64),Z4232⟩,⟨(R Z375 u16 16),Z2001,(R (R (R Z3235 u31 31) u61 61) u64 64),Z4578⟩,⟨Z724,Z2214,Z3620,Z6878⟩,⟨(R u32 Z1209 32),(R u48 Z2406 48),Z3978,(R (R Z7416 u13 13) u77 77)⟩⟩,⟨⟨Z159,(R u113 (R u65 Z1704 65) 113),Z2985,Z4298⟩,⟨(R u25 (R u1 Z420 1) 25),Z2027,Z3333,Z4638⟩,⟨(R Z933 u114 114),(R u48 Z2249 48),Z3704,(R (R Z7073 u13 13) u77 77)⟩,⟨(R u96 Z1245 96),(R u48 Z2456 48),Z4046,(R (R Z7593 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z233 65),(R u116 Z1854 116),Z3044,Z4390⟩,⟨Z518,(R u112 Z2065 112),Z3439,Z4710⟩,⟨(R u116 Z1019 116),Z2300,Z3764,Z7138⟩,⟨Z1405,(R u116 Z2672 116),Z4110,Z7773⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1451 96),(R (R Z2813 u51 51) u53 53),Z4184⟩,⟨Z326,(R u118 Z1960 118),(R u125 (R (R Z3157 u93 93) u117 117) 125),Z4490⟩,⟨(R u74 Z593 74),(R u74 Z2178 74),Z3525,Z6770⟩,⟨(R u21 Z1160 21),(R u112 Z2376 112),Z3874,(R (R Z7355 u34 34) u98 98)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u96 Z1607 96),(R u118 (R u116 Z2878 116) 118),Z4246⟩,⟨Z380,Z2007,(R u125 Z3250 125),Z4590⟩,⟨(R (R Z749 u16 16) u31 31),Z2224,Z3654,(R (R Z6993 u34 34) u98 98)⟩,⟨(R u32 Z1216 32),(R u48 Z2410 48),Z3994,(R (R (R (R Z7446 u13 13) u34 34) u77 77) u98 98)⟩⟩,⟨⟨Z187,(R (R Z1789 u33 33) u51 51),(R Z2997 u114 114),Z4322⟩,⟨(R u65 Z447 65),(R u48 Z2032 48),Z3384,Z4652⟩,⟨(R (R Z959 u17 17) u51 51),(R u48 Z2261 48),Z3716,Z7091⟩,⟨Z1307,(R u112 Z2472 112),Z4062,Z7616⟩⟩,⟨⟨Z262,Z1871,Z3052,Z4402⟩,⟨Z529,(R u112 Z2073 112),Z3460,Z4726⟩,⟨(R u116 Z1034 116),(R u125 Z2329 125),Z3825,Z7150⟩,⟨(R Z1412 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4130,(R Z1412 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1458 96),(R (R Z2834 u115 115) u117 117),Z4198⟩,⟨Z336,Z1977,(R (R (R Z3184 u30 30) u54 54) u64 64),Z4506⟩,⟨(R u74 Z606 74),Z2199,Z3561,Z6777⟩,⟨Z1184,(R u112 Z2387 112),Z3880,Z7368⟩⟩,⟨⟨(R u1 Z99 1),(R u96 Z1643 96),(R u125 (R u113 Z2930 113) 125),Z4262⟩,⟨Z389,Z2014,(R Z3262 u128 128),Z4610⟩,⟨(R (R Z773 u77 77) u80 80),Z2235,Z3668,(R (R Z7058 u34 34) u98 98)⟩,⟨(R u96 Z1229 96),(R u112 Z2430 112),Z4014,(R (R Z7459 u13 13) u77 77)⟩⟩,⟨⟨(R Z191 u67 67),(R (R Z1815 u67 67) u115 115),Z3009,Z4350⟩,⟨(R u74 Z498 74),(R u48 Z2041 48),Z3394,Z4670⟩,⟨(R (R Z985 u67 67) u115 115),(R u112 Z2275 112),Z3741,Z7103⟩,⟨(R u74 Z1353 74),(R u112 Z2478 112),Z4070,(R (R Z7739 u34 34) u98 98)⟩⟩,⟨⟨Z288,Z1899,(R u116 Z3080 116),Z4418⟩,⟨Z548,Z2083,Z3467,Z4923⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z2343 u77 77),Z3830,(R (R (R (R Z7297 u13 13) u34 34) u77 77) u98 98)⟩,⟨(R u32 Z1419 32),(R u118 Z2776 118),Z4152,(R u32 Z1419 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1558 96),Z2840,Z4218⟩,⟨(R Z349 u67 67),Z1993,(R u125 (R u118 Z3193 118) 125),Z4562⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z2208,Z3616,Z6815⟩,⟨(R Z1197 u85 85),Z2401,Z3884,Z7395⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1649 96),Z2958,Z4282⟩,⟨(R Z403 u80 80),Z2023,Z3325,Z4626⟩,⟨(R u113 (R u65 Z872 65) 113),Z2242,Z3675,Z7064⟩,⟨(R u96 Z1238 96),(R u112 Z2434 112),Z4030,Z7493⟩⟩,⟨⟨(R u1 Z207 1),(R u116 Z1850 116),(R (R Z3023 u51 51) u57 57),Z4370⟩,⟨(R u74 Z507 74),(R u48 Z2050 48),Z3433,Z4690⟩,⟨Z991,(R u112 Z2285 112),Z3760,(R (R Z7130 u34 34) u98 98)⟩,⟨(R u25 Z1374 25),(R u113 Z2520 113),Z4094,(R (R Z7750 u34 34) u98 98)⟩⟩,⟨⟨Z296,Z1924,(R u116 Z3093 116),Z4446⟩,⟨(R Z562 u67 67),(R (R Z2109 u33 33) u57 57),Z3505,(R (R Z6733 u13 13) u77 77)⟩,⟨(R u118 Z1134 118),(R u48 Z2351 48),Z3857,Z7318⟩,⟨(R u32 Z1426 32),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4162,(R u32 Z1426 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u96 Z1445 96),Z2797,Z4174⟩,⟨Z310,Z1954,(R u125 (R Z3152 u117 117) 125),Z4478⟩,⟨(R (R Z588 u10 10) u16 16),(R Z2159 u10 10),Z3519,Z6765⟩,⟨(R Z1142 u85 85),(R u48 Z2363 48),Z3862,Z7330⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1604 96),(R u118 (R u116 Z2867 116) 118),Z4234⟩,⟨(R Z377 u16 16),Z2002,(R (R Z3236 u31 31) u64 64),Z4582⟩,⟨(R (R Z746 u13 13) u16 16),Z2218,Z3644,(R (R Z6891 u34 34) u98 98)⟩,⟨(R u32 Z1210 32),(R u48 Z2407 48),Z3982,(R (R Z7421 u13 13) u77 77)⟩⟩,⟨⟨Z160,(R u113 (R u65 Z1705 65) 113),Z2988,Z4302⟩,⟨(R u1 Z421 1),Z2028,Z3335,Z4642⟩,⟨(R Z934 u114 114),(R u48 Z2253 48),Z3706,(R (R Z7074 u13 13) u77 77)⟩,⟨(R u96 Z1247 96),(R u48 Z2458 48),Z4050,Z7598⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R u116 Z1863 116),(R Z3046 u115 115),Z4392⟩,⟨Z519,(R u112 Z2067 112),Z3451,Z4714⟩,⟨(R u116 Z1028 116),(R (R Z2318 u13 13) u61 61),Z3820,Z7141⟩,⟨(R Z1407 u89 89),(R u116 Z2674 116),Z4114,Z7774⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1452 96),Z2821,Z4186⟩,⟨Z330,(R u118 Z1966 118),(R (R (R Z3179 u54 54) u61 61) u64 64),Z4494⟩,⟨(R u74 Z595 74),(R u74 Z2181 74),Z3555,Z6771⟩,⟨(R u21 Z1161 21),(R u112 Z2378 112),Z3875,(R (R Z7360 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z89 1),(R u96 Z1608 96),(R u118 Z2882 118),Z4248⟩,⟨Z382,Z2009,(R u125 Z3251 125),Z4600⟩,⟨Z768,Z2225,Z3656,(R (R Z6999 u34 34) u98 98)⟩,⟨(R u32 Z1218 32),(R u48 Z2411 48),Z3998,(R (R (R (R Z7449 u13 13) u34 34) u77 77) u98 98)⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1791 u33 33) u51 51),Z2999,Z4334⟩,⟨(R u74 Z488 74),(R u48 Z2035 48),Z3385,Z4658⟩,⟨(R (R Z960 u17 17) u51 51),(R u112 Z2269 112),Z3718,(R (R Z7097 u34 34) u98 98)⟩,⟨(R u25 Z1316 25),(R u112 Z2473 112),Z4064,(R (R Z7733 u34 34) u98 98)⟩⟩,⟨⟨Z263,Z1873,(R Z3075 u64 64),Z4406⟩,⟨Z531,(R u112 Z2074 112),Z3463,Z4734⟩,⟨(R u116 Z1035 116),(R u125 Z2333 125),Z3826,Z7167⟩,⟨Z1413,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4134,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1463,(R (R Z2835 u115 115) u117 117),Z4202⟩,⟨Z346,Z1984,(R u125 (R u118 Z3189 118) 125),Z4508⟩,⟨(R Z616 u80 80),Z2203,Z3613,(R (R (R (R Z6783 u13 13) u34 34) u77 77) u98 98)⟩,⟨Z1194,(R u112 Z2389 112),Z3881,Z7375⟩⟩,⟨⟨(R u1 Z100 1),(R u96 Z1644 96),(R u113 Z2933 113),Z4266⟩,⟨Z392,Z2015,Z3319,Z4614⟩,⟨(R (R Z774 u77 77) u80 80),Z2236,Z3670,Z7059⟩,⟨(R u96 Z1232 96),(R u112 Z2431 112),Z4018,(R (R Z7464 u13 13) u77 77)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1817 u67 67) u115 115),Z3018,Z4354⟩,⟨(R u74 Z501 74),(R u48 Z2044 48),Z3395,Z4678⟩,⟨(R (R Z986 u67 67) u115 115),(R u112 Z2279 112),Z3756,Z7104⟩,⟨(R Z1355 u89 89),(R u112 Z2481 112),Z4074,(R (R Z7741 u34 34) u98 98)⟩⟩,⟨⟨Z289,(R Z1920 u117 117),(R u116 Z3086 116),Z4422⟩,⟨Z557,Z2084,Z3500,Z4929⟩,⟨Z1095,Z2348,Z3831,(R (R Z7303 u13 13) u77 77)⟩,⟨(R u32 Z1420 32),(R u118 Z2780 118),Z4154,(R u32 Z1420 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1559 96),(R (R (R Z2861 u52 52) u54 54) u64 64),Z4222⟩,⟨(R Z352 u67 67),Z1995,(R u118 Z3201 118),Z4566⟩,⟨(R u74 Z715 74),Z2209,Z3617,Z6816⟩,⟨(R Z1200 u85 85),(R u48 Z2402 48),Z3885,(R (R (R (R Z7401 u13 13) u34 34) u77 77) u98 98)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1652 96),(R u50 Z2960 50),Z4286⟩,⟨(R Z404 u80 80),Z2024,Z3326,Z4628⟩,⟨Z894,(R u48 Z2243 48),Z3680,(R (R Z7068 u13 13) u77 77)⟩,⟨(R u96 Z1241 96),(R u112 Z2435 112),Z4034,Z7499⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z1851,Z3031,Z4374⟩,⟨(R u74 Z509 74),(R u112 Z2058 112),Z3434,Z4694⟩,⟨Z992,(R u112 Z2286 112),Z3761,(R (R Z7133 u34 34) u98 98)⟩,⟨(R u25 Z1375 25),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),Z4098,(R (R Z7752 u34 34) u98 98)⟩⟩,⟨⟨Z298,Z1933,(R u116 Z3098 116),Z4454⟩,⟨(R Z563 u67 67),Z2110,Z3506,Z6734⟩,⟨(R u118 Z1137 118),(R u48 Z2359 48),Z3858,(R (R Z7322 u34 34) u98 98)⟩,⟨(R u32 Z1430 32),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4164,(R u32 Z1430 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1446 96),Z2807,Z4178⟩,⟨Z320,(R u118 Z1958 118),(R u125 (R (R Z3153 u93 93) u117 117) 125),Z4482⟩,⟨(R Z590 u16 16),(R (R Z2162 u10 10) u34 34),Z3521,Z6766⟩,⟨Z1148,(R u48 Z2364 48),Z3863,(R (R Z7353 u34 34) u98 98)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u96 Z1605 96),(R u118 Z2869 118),Z4238⟩,⟨(R Z378 u16 16),Z2004,(R u125 Z3248 125),Z4584⟩,⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z2219,Z3649,Z6892⟩,⟨(R u32 Z1212 32),(R u48 Z2408 48),Z3986,(R (R (R (R Z7444 u13 13) u34 34) u77 77) u98 98)⟩⟩,⟨⟨Z161,Z1770,(R Z2993 u114 114),Z4310⟩,⟨(R u25 (R u1 Z426 1) 25),Z2029,Z3337,Z4646⟩,⟨Z936,(R u48 Z2254 48),Z3708,(R (R Z7078 u13 13) u77 77)⟩,⟨(R u29 (R u25 Z1255 25) 29),(R u48 Z2461 48),Z4054,Z7603⟩⟩,⟨⟨Z247,(R u116 Z1864 116),(R Z3049 u115 115),Z4394⟩,⟨Z522,(R u112 Z2070 112),Z3452,Z4718⟩,⟨(R u116 Z1030 116),(R (R Z2319 u13 13) u61 61),Z3821,Z7143⟩,⟨(R Z1408 u89 89),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4122,Z7801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1456 96),Z2822,Z4190⟩,⟨Z334,(R u118 Z1970 118),(R (R (R Z3181 u30 30) u61 61) u64 64),Z4498⟩,⟨Z600,(R Z2183 u98 98),Z3559,Z6775⟩,⟨(R u21 Z1164 21),(R u112 Z2385 112),Z3877,Z7362⟩⟩,⟨⟨(R u1 Z90 1),(R Z1624 u93 93),(R u113 Z2921 113),Z4250⟩,⟨Z383,Z2010,(R u125 Z3252 125),Z4602⟩,⟨Z769,Z2231,Z3660,(R (R Z7053 u13 13) u77 77)⟩,⟨(R u32 Z1219 32),(R u112 Z2428 112),Z4002,(R (R (R (R Z7450 u13 13) u34 34) u77 77) u98 98)⟩⟩,⟨⟨(R Z189 u67 67),Z1796,Z3005,Z4338⟩,⟨(R u74 Z491 74),(R u48 Z2038 48),Z3392,Z4662⟩,⟨(R (R Z962 u17 17) u51 51),(R u112 Z2273 112),Z3719,Z7098⟩,⟨(R u74 Z1347 74),(R u112 Z2474 112),Z4066,(R (R Z7734 u34 34) u98 98)⟩⟩,⟨⟨Z276,(R (R Z1894 u33 33) u53 53),(R (R Z3077 u52 52) u64 64),Z4410⟩,⟨Z544,(R u112 Z2076 112),Z3464,Z4737⟩,⟨Z1036,(R u125 Z2335 125),Z3828,Z7168⟩,⟨(R u32 Z1414 32),(R u118 Z2774 118),Z4142,(R u32 Z1414 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R u96 Z1556 96),(R (R Z2836 u115 115) u117 117),Z4206⟩,⟨(R Z347 u67 67),Z1989,(R u125 Z3190 125),Z4510⟩,⟨Z671,Z2204,Z3614,Z6793⟩,⟨(R Z1195 u85 85),(R u112 Z2390 112),Z3882,Z7381⟩⟩,⟨⟨(R u1 Z101 1),(R u96 Z1645 96),(R u125 (R u113 Z2936 113) 125),Z4274⟩,⟨Z398,Z2016,Z3321,Z4618⟩,⟨(R Z775 u80 80),Z2237,Z3672,Z7060⟩,⟨(R u96 Z1235 96),(R u112 Z2432 112),Z4022,(R (R Z7472 u13 13) u77 77)⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),Z1818,(R (R Z3020 u51 51) u57 57),Z4358⟩,⟨(R u74 Z504 74),(R u48 Z2047 48),Z3397,Z4682⟩,⟨(R (R Z988 u67 67) u115 115),(R u112 Z2280 112),Z3758,(R (R Z7128 u34 34) u98 98)⟩,⟨Z1360,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4082,(R (R Z7744 u34 34) u98 98)⟩⟩,⟨⟨Z294,(R Z1922 u117 117),(R u116 Z3087 116),Z4430⟩,⟨(R Z559 u67 67),(R (R Z2107 u33 33) u57 57),Z3501,Z4971⟩,⟨(R u21 Z1096 21),(R u48 Z2349 48),Z3832,(R (R Z7305 u13 13) u77 77)⟩,⟨(R u32 Z1424 32),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4158,(R u32 Z1424 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1560 96),(R (R (R Z2862 u52 52) u54 54) u64 64),Z4226⟩,⟨Z353,Z1996,Z3211,Z4570⟩,⟨(R u74 Z716 74),Z2211,Z3618,(R (R Z6840 u34 34) u98 98)⟩,⟨Z1201,(R u48 Z2403 48),Z3886,(R (R (R (R Z7413 u13 13) u34 34) u77 77) u98 98)⟩⟩,⟨⟨Z141,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2962,Z4290⟩,⟨(R Z405 u80 80),Z2025,Z3327,Z4630⟩,⟨Z920,(R u48 Z2247 48),Z3684,(R (R Z7069 u13 13) u77 77)⟩,⟨(R u96 Z1242 96),(R u112 Z2436 112),Z4038,(R (R Z7527 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z221 65),(R u116 Z1852 116),Z3032,Z4382⟩,⟨(R u74 Z510 74),(R u112 Z2061 112),Z3436,Z4698⟩,⟨(R Z1014 u52 52),(R u112 Z2287 112),Z3762,(R (R Z7134 u34 34) u98 98)⟩,⟨(R u25 Z1376 25),(R u50 (R u49 Z2531 49) 50),Z4102,(R (R Z7763 u34 34) u98 98)⟩⟩,⟨⟨Z300,(R Z1948 u54 54),(R Z3101 u128 128),Z4458⟩,⟨(R Z564 u67 67),Z2133,Z3510,Z6735⟩,⟨(R u118 Z1139 118),(R u48 Z2360 48),Z3859,Z7323⟩,⟨(R u32 Z1432 32),Z2787,Z4166,(R u32 Z1432 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u96 Z1450 96),(R (R Z2810 u51 51) u53 53),Z4182⟩,⟨Z323,Z1959,(R u125 (R (R Z3156 u93 93) u117 117) 125),Z4486⟩,⟨(R (R Z591 u10 10) u16 16),(R u74 Z2166 74),Z3524,(R (R Z6769 u34 34) u98 98)⟩,⟨(R u21 Z1149 21),(R u112 Z2375 112),Z3868,(R (R Z7354 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1606 96),(R u116 Z2872 116),Z4242⟩,⟨(R Z379 u16 16),Z2006,(R u125 Z3249 125),Z4586⟩,⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z2223,Z3651,(R (R (R (R Z6936 u13 13) u34 34) u77 77) u98 98)⟩,⟨(R u32 Z1215 32),(R u48 Z2409 48),Z3990,(R (R (R (R Z7445 u13 13) u34 34) u77 77) u98 98)⟩⟩,⟨⟨Z184,(R (R Z1788 u33 33) u51 51),(R Z2994 u114 114),Z4314⟩,⟨(R u74 (R u65 Z434 65) 74),Z2030,Z3339,Z4650⟩,⟨Z941,(R u48 Z2260 48),Z3710,Z7082⟩,⟨(R (R u25 (R Z1278 u17 17) 25) u57 57),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4058,Z7609⟩⟩,⟨⟨Z261,(R Z1866 u98 98),(R Z3051 u115 115),Z4398⟩,⟨Z524,(R u112 Z2071 112),Z3456,Z4722⟩,⟨(R u116 Z1031 116),(R u125 Z2327 125),Z3823,Z7148⟩,⟨(R Z1410 u89 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4126,(R Z1410 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1457 96),Z2833,Z4194⟩,⟨Z335,(R Z1972 u98 98),(R (R (R (R Z3182 u30 30) u54 54) u61 61) u64 64),Z4502⟩,⟨Z601,Z2189,Z3560,Z6776⟩,⟨Z1167,(R u112 Z2386 112),Z3878,Z7363⟩⟩,⟨⟨(R u1 Z91 1),(R (R u32 (R (R (R Z1642 u16 16) u30 30) u31 31) 32) u64 64),(R u125 (R u113 Z2924 113) 125),Z4258⟩,⟨Z386,Z2013,(R u125 Z3253 125),Z4606⟩,⟨(R (R Z772 u77 77) u80 80),Z2234,Z3663,Z7055⟩,⟨(R u32 Z1221 32),(R u112 Z2429 112),Z4010,(R (R (R (R Z7451 u13 13) u34 34) u77 77) u98 98)⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1814 u67 67) u115 115),Z3006,Z4346⟩,⟨(R u74 Z497 74),(R u48 Z2039 48),Z3393,Z4666⟩,⟨Z967,(R u112 Z2274 112),Z3735,Z7099⟩,⟨(R u74 Z1350 74),(R u112 Z2477 112),Z4068,(R (R Z7737 u34 34) u98 98)⟩⟩,⟨⟨Z287,(R (R Z1897 u33 33) u53 53),(R (R Z3078 u52 52) u64 64),Z4414⟩,⟨Z545,Z2079,Z3465,Z4743⟩,⟨(R u29 (R u21 Z1044 21) 29),(R u125 Z2338 125),Z3829,(R (R Z7294 u13 13) u77 77)⟩,⟨(R u32 Z1418 32),(R u118 Z2775 118),Z4150,(R u32 Z1418 32)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1557 96),(R (R Z2839 u115 115) u117 117),Z4214⟩,⟨(R Z348 u67 67),Z1990,(R u125 Z3191 125),Z4558⟩,⟨(R (R (R (R Z694 u10 10) u13 13) u16 16) u30 30),Z2205,Z3615,Z6802⟩,⟨(R Z1196 u85 85),Z2399,Z3883,Z7393⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1648 96),Z2946,Z4278⟩,⟨(R Z401 u80 80),Z2019,Z3322,Z4622⟩,⟨(R u113 (R u65 Z866 65) 113),Z2240,Z3674,Z7061⟩,⟨(R u96 Z1236 96),(R u112 Z2433 112),Z4026,(R (R Z7484 u13 13) u77 77)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),(R Z1843 u52 52),(R (R Z3021 u51 51) u57 57),Z4366⟩,⟨(R u74 Z506 74),(R u48 Z2048 48),Z3432,Z4686⟩,⟨Z989,(R u112 Z2281 112),Z3759,(R (R Z7129 u34 34) u98 98)⟩,⟨(R u25 Z1362 25),(R u113 Z2519 113),Z4090,(R (R Z7746 u34 34) u98 98)⟩⟩,⟨⟨Z295,(R Z1923 u117 117),(R u116 Z3092 116),Z4438⟩,⟨(R Z560 u67 67),(R (R Z2108 u33 33) u57 57),Z3503,Z6732⟩,⟨(R u21 Z1101 21),(R u48 Z2350 48),Z3854,Z7316⟩,⟨(R u32 Z1425 32),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4160,(R u32 Z1425 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1561 96),(R (R Z2865 u52 52) u64 64),Z4230⟩,⟨Z354,Z1999,(R (R (R Z3234 u31 31) u61 61) u64 64),Z4574⟩,⟨(R (R Z721 u77 77) u80 80),Z2212,Z3619,(R (R Z6846 u34 34) u98 98)⟩,⟨(R u32 Z1206 32),(R u48 Z2405 48),Z3974,(R (R Z7414 u13 13) u77 77)⟩⟩,⟨⟨Z158,(R u113 (R u65 Z1701 65) 113),Z2984,Z4294⟩,⟨Z406,Z2026,Z3328,Z4634⟩,⟨(R Z932 u114 114),(R u48 Z2248 48),Z3699,(R (R (R (R Z7072 u13 13) u34 34) u77 77) u98 98)⟩,⟨(R u96 Z1244 96),(R u112 Z2437 112),Z4042,Z7531⟩⟩,⟨⟨(R u65 Z227 65),Z1853,Z3035,Z4386⟩,⟨Z512,(R u112 Z2064 112),Z3437,Z4702⟩,⟨(R Z1015 u52 52),Z2295,Z3763,(R (R Z7135 u34 34) u98 98)⟩,⟨Z1380,(R u116 Z2671 116),Z4106,(R (R Z7764 u34 34) u98 98)⟩⟩,⟨⟨Z308,(R (R Z1950 u34 34) u54 54),(R u125 Z3132 125),Z4466⟩,⟨Z565,Z2134,Z3512,(R (R Z6738 u34 34) u98 98)⟩,⟨(R u118 Z1140 118),(R u48 Z2361 48),Z3860,Z7325⟩,⟨(R u96 Z1440 96),Z2795,Z4168,(R u96 Z1440 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15484 ok15484)
