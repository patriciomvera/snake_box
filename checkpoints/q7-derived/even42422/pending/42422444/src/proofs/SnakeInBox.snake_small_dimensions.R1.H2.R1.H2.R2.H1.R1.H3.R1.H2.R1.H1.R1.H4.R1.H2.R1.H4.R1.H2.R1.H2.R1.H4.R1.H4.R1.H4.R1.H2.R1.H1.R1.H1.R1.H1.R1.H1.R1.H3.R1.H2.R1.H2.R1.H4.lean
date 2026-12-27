import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s32685 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3219847) (lf 2113546) (lf 2113546)) (node (lf 1342130966160048138) (lf 9371873833230728282170) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 128107668906181) (lf 7231763262812585050120) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023543) (lf 882796790993436692) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582788) (lf 9371648634557661675544) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 102816485367955) (lf 1044923633363648520) (lf 102816485367955) (lf 102816485367955)) (node (lf 1744981) (lf 891787500258377736) (lf 1744981) (lf 1744981)) (node (lf 2105599) (lf 9076599807470062682134) (lf 2105599) (lf 2105599))) (node (node (lf 118208171532435) (lf 7895963155152276619294) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639529) (lf 108862456250388) (lf 8120639529) (lf 8120639529)) (node (lf 1827035) (lf 8560036924712169029644) (lf 1827035) (lf 1827035)) (node (lf 3309861) (lf 7231925408891845099558) (lf 3309861) (lf 3309861))) (node (node (lf 29140078370853) (lf 7600869301964008489006) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788214909369626001440) (lf 141299190431794) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1630375) (lf 7231862345302922264590) (lf 1630375) (lf 1630375)) (node (lf 3457357) (lf 9003056050843736145988) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1188989885655154697) (lf 8043465042451602014224) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 96768634421388) (lf 9372062992111659581512) (lf 96768634421388) (lf 96768634421388)) (node (lf 59928551661581) (lf 74774172827656) (lf 59928551661581) (lf 59928551661581)) (node (lf 113643749955258445950943320) (lf 891820483057057812) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 113811198828687) (lf 9371720692151699734552) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568025198314593337380) (lf 882794047046451212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154915848388) (lf 5534662810227242549260) (lf 134154915848388) (lf 134154915848388)) (node (lf 3416479) (lf 9224416954439885979670) (lf 3416479) (lf 3416479))) (node (node (lf 972865490711134344) (lf 8043735266125826129950) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001394393267) (lf 1157533965952270358) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353237) (lf 882782500026875916) (lf 16980353237) (lf 16980353237)) (node (lf 3260715) (lf 891803992932794406) (lf 3260715) (lf 3260715))) (node (node (lf 161631296618535) (lf 7896107279136445759534) (lf 161631296618535) (lf 161631296618535)) (node (lf 9445588753034933305504) (lf 1126007669787672644) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255299691) (lf 9002812826777043746830) (lf 8255299691) (lf 8255299691)) (node (lf 3375457) (lf 9224416980828165046342) (lf 3375457) (lf 3375457)))) (node (node (node (lf 900812294652559497) (lf 8043492064049366286352) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 855780697969049742) (lf 9150666042126304673878) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197523471) (lf 7231862342004387381256) (lf 61028197523471) (lf 61028197523471)) (node (lf 13946306041455445884986) (lf 134148204101652) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 97316511015053) (lf 9371909843336049639448) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508531) (lf 1157507577135939598) (lf 65424767508531) (lf 65424767508531)) (node (lf 122609976533143) (lf 882782497342128140) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375377) (lf 9076545771971115532324) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 7379517376979811090472) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 891802896977936420) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 1098955282677858316) (lf 17114587355) (lf 17114587355)) (node (lf 3359031) (lf 1125991174495911974) (lf 3359031) (lf 3359031))) (node (node (lf 57728185999397) (lf 9372026949020989390894) (lf 57728185999397) (lf 57728185999397)) (node (lf 1468220762757857351) (lf 1157560359734657128) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69826572574799) (lf 1044913186258354190) (lf 69826572574799) (lf 69826572574799)) (node (lf 3178861) (lf 137447141654636) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9887797121271134789642) (lf 7527172381168909221904) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879702697) (lf 725157614459142152) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 9224119709167897591816) (lf 7583965201) (lf 7583965201)) (node (lf 1153060609204125884) (lf 9224110709665224228886) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1243039680132513813) (lf 7379508363183486566428) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 100617327796375) (lf 1157559254183215118) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 9002686724887965515788) (lf 14564384969) (lf 14564384969)) (node (lf 3490073) (lf 891802893555384356) (lf 3490073) (lf 3490073))) (node (node (lf 10671546511) (lf 9150666016837537234984) (lf 10671546511) (lf 10671546511)) (node (lf 12819325111) (lf 891803994342080550) (lf 12819325111) (lf 12819325111)) (node (lf 1826977) (lf 78072707710990) (lf 1826977) (lf 1826977)) (node (lf 3260741) (lf 9224263847445717893170) (lf 3260741) (lf 3260741))) (node (node (lf 8560118009301034123428) (lf 9371864823832450269238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 5534653800828964536328) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153054011328954544) (lf 1044917583901540372) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3277173)))) (node (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 3288702989) (lf 9372026955618059157562) (lf 3288702989) (lf 3288702989)) (node (lf 7969930299079227113608) (lf 639585921259388936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826975031351) (lf 91266847391764) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 25840603766799) (lf 7379409281792660979736) (lf 25840603766799) (lf 25840603766799)) (node (lf 100067639189650) (lf 141296371875848) (lf 100067639189650) (lf 100067639189650)) (node (lf 7852433477) (lf 1044909887723470856) (lf 7852433477) (lf 7852433477)) (node (lf 3162371) (lf 882787997585014806) (lf 3162371) (lf 3162371))) (node (node (lf 963870386017198226) (lf 8043555122140730982430) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639129) (lf 17247862804) (lf 12416639129) (lf 12416639129)) (node (lf 8389369947) (lf 9076545758776975998988) (lf 8389369947) (lf 8389369947)) (node (lf 3227943) (lf 801732000519438374) (lf 3227943) (lf 3227943))) (node (node (lf 160532187676709) (lf 7896026214343152943150) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564833) (lf 1157562555134066738) (lf 1564833) (lf 1564833)) (node (lf 66528037642281) (lf 738668411596603406) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162451) (lf 1098986069003436100) (lf 3162451) (lf 3162451)))) (node (node (node (lf 110510650499205) (lf 5829873768000938803216) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 9372026965513663807564) (lf 1433647) (lf 1433647)) (node (lf 14027432133) (lf 6051207670890045292552) (lf 14027432133) (lf 14027432133)) (node (lf 113643749955257345633878072) (lf 1107993268392067092) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113261375897743) (lf 7379508360984463310872) (lf 113261375897743) (lf 113261375897743)) (node (lf 103915996995749) (lf 891789700690919436) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973401671) (lf 7231763265011608305676) (lf 5973401671) (lf 5973401671)) (node (lf 3547567) (lf 1125982378402873366) (lf 3547567) (lf 3547567))) (node (node (lf 10671595667) (lf 9372026940224896368670) (lf 10671595667) (lf 10671595667)) (node (lf 16845889723) (lf 141297311383574) (lf 16845889723) (lf 16845889723)) (node (lf 16980353181) (lf 9224254819355742208012) (lf 16980353181) (lf 16980353181)) (node (lf 3391789) (lf 9224263840848648126502) (lf 3391789) (lf 3391789))) (node (node (lf 11745435815) (lf 9371864819434403758126) (lf 11745435815) (lf 11745435815)) (node (lf 178126521434181) (lf 141300532609094) (lf 178126521434181) (lf 178126521434181)) (node (lf 68726792478797) (lf 8560172033800502018062) (lf 68726792478797) (lf 68726792478797)) (node (lf 3514795) (lf 1126008766681940038) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 7600833256674315042832) (lf 1155085) (lf 1155085)) (node (lf 855780697969049742) (lf 9372026973210245202010) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972615) (lf 738665113061720072) (lf 14966972615) (lf 14966972615)) (node (lf 140204578660539) (lf 137447141654548) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7674638256168252850312) (lf 6198817663272125448220) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633258023) (lf 1157516373229092878) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270018969750) (lf 76973196083212) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3490065) (lf 8560090981101837107236) (lf 3490065) (lf 3490065))) (node (node (lf 10478164998020239958028) (lf 9371765736944066543656) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091061) (lf 1157552658589745188) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 1107962482066833420) (lf 17114587295) (lf 17114587295)) (node (lf 3277113) (lf 7305793456577180106802) (lf 3277113) (lf 3277113))) (node (node (lf 89464347826477860678565896) (lf 7822320306140008218676) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 179226167328839) (lf 141303619682412) (lf 179226167328839) (lf 179226167328839)) (node (lf 13503584177088541573198) (lf 1107963581578444814) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3244399))) (node (node (node (lf 95118293082253) (lf 7600977371862391160848) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 725162012505718792) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 801715507710803976) (lf 14027448465) (lf 14027448465)) (node (lf 115457138711704186634616894) (lf 8560036930209727168534) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47832447000599) (lf 7527172387765978988572) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 1157562552718147598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 6567779557548658819084) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 1044925280886259748) (lf 3440925) (lf 3440925))) (node (node (lf 14966841503) (lf 7527055302971760164908) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 91266713174049) (lf 12819292335) (lf 12819292335)) (node (lf 1777873) (lf 6051207674188580175886) (lf 1777873) (lf 1777873)) (node (lf 3211591) (lf 1107983372787744818) (lf 3211591) (lf 3211591))) (node (node (lf 8560118009301034107016) (lf 9371900852629469298742) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259970569) (lf 7231754255613330292744) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528305913909) (lf 1107967979624251412) (lf 66528305913909) (lf 66528305913909)) (lf 3252619)))) (node (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 4094009357) (lf 8855365006862502707272) (lf 4094009357) (lf 4094009357)) (node (lf 8560262142083443753096) (lf 675614712372822024) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1684415537855774774) (lf 882803388063301652) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 43432789794827) (lf 9371657641756916432920) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579237) (lf 88520081440780) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 1098953083654602760) (lf 51132995510293) (lf 51132995510293)) (node (lf 3227907) (lf 8560181045397803286550) (lf 3227907) (lf 3227907))) (node (node (lf 31337759301653) (lf 7379508364282998194206) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416524441) (lf 137449758998548) (lf 12416524441) (lf 12416524441)) (node (lf 8389369933) (lf 8560090967907697573900) (lf 8389369933) (lf 8389369933)) (node (lf 3408169) (lf 7305793449980110340134) (lf 3408169) (lf 3408169))) (node (node (lf 810742502202318980) (lf 7600896323561772761134) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548449) (lf 1157552660737228868) (lf 1548449) (lf 1548449)) (node (lf 1621361844068098088) (lf 747675610717143054) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293523) (lf 1107993268392411204) (lf 3293523) (lf 3293523)))) (node (node (node (lf 92919001391241) (lf 8043483056850111528976) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154436111) (lf 9150548944137946316878) (lf 3154436111) (lf 3154436111)) (node (lf 14832738445) (lf 7305586267904576503816) (lf 14832738445) (lf 14832738445)) (node (lf 136905641238745) (lf 108859033698324) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 44531361898509) (lf 8855256894083166552088) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460773) (lf 141296640294924) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376054807) (lf 639588120282644492) (lf 6376054807) (lf 6376054807)) (node (lf 3293449) (lf 9224480004834669281302) (lf 3293449) (lf 3293449))) (node (node (lf 14698127507) (lf 7379481348182792060968) (lf 14698127507) (lf 14698127507)) (node (lf 8389107771) (lf 1107974029086474262) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 9002902897670079692812) (lf 6376087583) (lf 6376087583)) (node (lf 3195187) (lf 9076843010646034153510) (lf 3195187) (lf 3195187))) (node (node (lf 1384489) (lf 9298086850338686091310) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 1107994370789785670) (lf 117111478853765) (lf 117111478853765)) (node (lf 68727060930605) (lf 9076680867865308987406) (lf 68727060930605) (lf 68727060930605)) (node (lf 3228003) (lf 9224480031222948347974) (lf 3228003) (lf 3228003)))) (node (node (node (lf 42333143932939) (lf 7895990169053459496976) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288719377) (lf 9372081032898448162936) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 6567788562548890320904) (lf 5436465225) (lf 5436465225)) (node (lf 139654822838458) (lf 6567779563046216957974) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1466515) (lf 7895918118056491204636) (lf 1466515) (lf 1466515)) (node (lf 93694038668630720082395158) (lf 1157532865903755278) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401673) (lf 6051207673089068548108) (lf 5973401673) (lf 5973401673)) (node (lf 3326229) (lf 8560172045895129923620) (lf 3326229) (lf 3326229))) (node (node (lf 1302559) (lf 7896107275837910876200) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 1107975679092113444) (lf 4228341815) (lf 4228341815)) (node (lf 761937) (lf 9224479999337111142412) (lf 761937) (lf 761937)) (node (lf 3440961) (lf 9002893911361545863218) (lf 3440961) (lf 3440961))) (node (node (lf 101716168335497) (lf 9372080995515052818484) (lf 101716168335497) (lf 101716168335497)) (node (lf 117661570236615) (lf 141303753916526) (lf 117661570236615) (lf 117661570236615)) (node (lf 1974385) (lf 9076897040647423164430) (lf 1974385) (lf 1974385)) (lf 3375473))) (node (node (node (lf 112710479093893) (lf 8855401004873196158992) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 747672313591545864) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 9224173752363426136072) (lf 14027399313) (lf 14027399313)) (node (lf 9445881521099733975230) (lf 9076545764274534137878) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1252047979033116695) (lf 9371909845535072895004) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076653869361651826838) (lf 141298250317844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150562459341049888920) (lf 738667311950757900) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3408159) (lf 90167336337444) (lf 3408159) (lf 3408159))) (node (node (lf 270365) (lf 7600977387255553949740) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 141298385141798) (lf 17114325167) (lf 17114325167)) (node (lf 1712289) (lf 7305586271203111387150) (lf 1712289) (lf 1712289)) (node (lf 3342663) (lf 8560181070686570725444) (lf 3342663) (lf 3342663))) (node (node (lf 7181131821) (lf 9371909859828724056118) (lf 7181131821) (lf 7181131821)) (node (lf 114912455614661) (lf 630578722004631560) (lf 114912455614661) (lf 114912455614661)) (node (lf 1675407238955171892) (lf 882795691481792532) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3375481)))) (node (node (node (node (lf 40133852274697) (lf 6346364587667236257808) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 9150548940839411433544) (lf 97318390243469) (lf 97318390243469)) (node (lf 1786060) (lf 882780298318872584) (lf 1786060) (lf 1786060)) (node (lf 1144050661371592886) (lf 97863917256724) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 9961593105863934074890) (lf 6420241640352802766872) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 64324987412517) (lf 738678858970333196) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 1107960283043577864) (lf 134704738771141) (lf 134704738771141)) (node (lf 3293443) (lf 9224263832052555104278) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252200188107194376) (lf 8855256897381701435422) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8254890043) (lf 1157516373765963798) (lf 8254890043) (lf 8254890043)) (node (lf 14832853197) (lf 9076599801972504543244) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 9002893904764476096550) (lf 3522857) (lf 3522857))) (node (node (lf 98967590576260) (lf 9150422825756193669166) (lf 98967590576260) (lf 98967590576260)) (node (lf 2105529) (lf 1157559257807093828) (lf 2105529) (lf 2105529)) (node (lf 1117024664621220008) (lf 7305712371992677990414) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3359067) (lf 9224480030123436720196) (lf 3359067) (lf 3359067)))) (node (node (node (lf 756688309946753156) (lf 6715326490739862650896) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 61026049777679) (lf 9150548947436481200212) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 9076473698983914684424) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 127550731649044) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072140) (lf 9371846792941266337816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1098981675319574692) (lf 1125988426924900364) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65427317907479) (lf 675616911396077580) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326221) (lf 8560036937906308562980) (lf 3326221) (lf 3326221))) (node (node (lf 119857371906194) (lf 8855220874082240544808) (lf 119857371906194) (lf 119857371906194)) (node (lf 8389107757) (lf 747687708901818404) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 1044912086746726412) (lf 6375989279) (lf 6375989279)) (node (lf 3326259) (lf 1107976775717978150) (lf 3326259) (lf 3326259))) (node (node (lf 26940786663433) (lf 9298122879135705120814) (lf 26940786663433) (lf 26940786663433)) (node (lf 116561655931012) (lf 141302814310504) (lf 116561655931012) (lf 116561655931012)) (node (lf 13429788193594314407980) (lf 891790798927478798) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178857) (lf 1108013059601711208) (lf 3178857) (lf 3178857)))) (node (node (node (lf 42334217707533) (lf 7379517363785671557136) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 17247862817) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 747672312182259720) (lf 7583965261) (lf 7583965261)) (node (lf 114852675792889672658288700) (lf 738672809508896790) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46732801187861) (lf 9371720694350722990108) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 88520216379406) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 7305586270103599759372) (lf 5973385241) (lf 5973385241)) (node (lf 3326231) (lf 9076680879959936892964) (lf 3326231) (lf 3326231))) (node (node (lf 10551960966121102950414) (lf 8855401018067335692328) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 4228309023) (lf 1157522971909570598) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 801718802353127438) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 891810590002561074) (lf 3547567) (lf 3547567))) (node (node (lf 101716168319113) (lf 9371783759039157452854) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 1157562559563251828) (lf 57729796874311) (lf 57729796874311)) (node (lf 111225898279995991730552880) (lf 747680004065902612) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3482023))) (node (node (node (lf 918820095555379332) (lf 6420169582758764707864) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 168229171789875) (lf 882780302412906504) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505596500) (lf 882780301137838088) (lf 185823505596500) (lf 185823505596500)) (node (lf 1056895) (lf 8560090973405255712790) (lf 1056895) (lf 1056895))) (node (node (lf 100615985504407) (lf 6346436652957855711262) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 107756703195156) (lf 3825655833) (lf 3825655833)) (node (lf 1558312547588472923) (lf 9224110704167666089996) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3178789) (lf 1107975676206366756) (lf 3178789) (lf 3178789))) (node (node (lf 1319069) (lf 9372026947921477763116) (lf 1319069) (lf 1319069)) (node (lf 516145) (lf 882803394304573490) (lf 516145) (lf 516145)) (node (lf 1908935) (lf 9076473702282449567758) (lf 1908935) (lf 1908935)) (node (lf 3457353) (lf 9076689904751377694788) (lf 3457353) (lf 3457353))) (node (node (lf 7181033483) (lf 9372062982216054931510) (lf 7181033483) (lf 7181033483)) (node (lf 119310502125705) (lf 639585915219591176) (lf 119310502125705) (lf 119310502125705)) (node (lf 138555110105268) (lf 90167335747604) (lf 138555110105268) (lf 138555110105268)) (lf 3473785))))) (node (node (node (node (node (lf 1204357) (lf 3244411) (lf 1204357) (lf 1204357)) (node (lf 1342130966965354506) (lf 8855401027962940342330) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 119310502109321) (lf 7305550239107557474312) (lf 119310502109321) (lf 119310502109321)) (node (lf 69827109511255) (lf 891803990382395412) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1171471) (lf 6198817661073102192664) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 1157552656710696968) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385285) (lf 891787500392595464) (lf 5973385285) (lf 5973385285)) (node (lf 2105597) (lf 9224173760060007530518) (lf 2105597) (lf 2105597))) (node (node (lf 118209782210711) (lf 8855193846986918133790) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639513) (lf 141300532297748) (lf 8120639513) (lf 8120639513)) (node (lf 2056411) (lf 747674511205515276) (lf 2056411) (lf 2056411)) (node (lf 3326245) (lf 7305712385186817523750) (lf 3326245) (lf 3326245))) (node (node (lf 1315079681447624741) (lf 7822230230848925761582) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564861) (lf 141299190448178) (lf 1564861) (lf 1564861)) (node (lf 135255501095078) (lf 7305649321597894688782) (lf 135255501095078) (lf 135255501095078)) (node (lf 3490125) (lf 9076843027138708570180) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1188989886728962057) (lf 8855121781696298680336) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103365905588364) (lf 9372081006510169096264) (lf 103365905588364) (lf 103365905588364)) (node (lf 12249052440094493409292) (lf 1098953083653881864) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 113643749955258445950943288) (lf 1044942872669356052) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 95668115996815) (lf 7379481339386699038744) (lf 95668115996815) (lf 95668115996815)) (node (lf 93091568025198314593222676) (lf 1157532865769537548) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134155184283844) (lf 6051171644292049518604) (lf 134155184283844) (lf 134155184283844)) (node (lf 3449251) (lf 82470754942998) (lf 3449251) (lf 3449251))) (node (node (lf 972878685320454294) (lf 8043744273325080887326) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16845873339) (lf 1044923634303172630) (lf 16845873339) (lf 16845873339)) (node (lf 14832803997) (lf 882782500161093644) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 891803993067012134) (lf 3309867) (lf 3309867))) (node (node (lf 161631833489447) (lf 8855337970971087274030) (lf 161631833489447) (lf 161631833489447)) (node (lf 1613893) (lf 1126007667640188996) (lf 1613893) (lf 1613893)) (node (lf 909419) (lf 9076599803072016171022) (lf 909419) (lf 909419)) (node (lf 3408225) (lf 108859034009670) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006739467) (lf 6420223621556246741008) (lf 1006739467) (lf 1006739467)) (node (lf 104465417232550) (lf 9372026971011221946454) (lf 104465417232550) (lf 104465417232550)) (node (lf 12322920488879407095822) (lf 7305649318299359805448) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 13946297033705294348346) (lf 135247849947156) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 114908697059465) (lf 9372026936926361485336) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638307680295) (lf 738678859104550926) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621101254) (lf 891789696731086860) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3408145) (lf 9224119724561060380708) (lf 3408145) (lf 3408145))) (node (node (lf 10478020867438799912972) (lf 7896026211044618059816) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 16980091067) (lf 891802894830452772) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 1107962482066817036) (lf 14967038159) (lf 14967038159)) (node (lf 3424567) (lf 9076897053841562697766) (lf 3424567) (lf 3424567))) (node (node (lf 57727112224777) (lf 9372062977818008420398) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468220762757857351) (lf 1157562558757945448) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69826572574767) (lf 9224416950041839468558) (lf 69826572574767) (lf 69826572574767)) (node (lf 3244397) (lf 1126034055449444460) (lf 3244397) (lf 3244397)))) (node (node (node (lf 86321394720901) (lf 7822320286348798918672) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702673) (lf 1157503178686709768) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 7231925392399170682888) (lf 14027448525) (lf 14027448525)) (node (lf 2089087) (lf 6567788570245471715350) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 7379517370382741323804) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 1107974028549603342) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384921) (lf 9076473701182937939980) (lf 14564384921) (lf 14564384921)) (node (lf 3522841) (lf 9002902910864219226148) (lf 3522841) (lf 3522841))) (node (node (lf 14966579351) (lf 9372026945722454507560) (lf 14966579351) (lf 14966579351)) (node (lf 12819325103) (lf 1157533967026012198) (lf 12819325103) (lf 12819325103)) (node (lf 1810649) (lf 1098956382188765198) (lf 1810649) (lf 1810649)) (node (lf 3293509) (lf 1044932977467654194) (lf 3293509) (lf 3293509))) (node (node (lf 8560081976655523119240) (lf 7896134305132256542774) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 6051162634893771505672) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007157) (lf 82470620020756) (lf 2007157) (lf 2007157)) (lf 3309941)))) (node (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 4094009381) (lf 9372062984415078187066) (lf 4094009381) (lf 4094009381)) (node (lf 8560226109437932765320) (lf 9002650693891923230728) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1684415537923154006) (lf 1098969576328445972) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 43432789811215) (lf 7600770210677578252312) (lf 43432789811215) (lf 43432789811215)) (node (lf 102266662445202) (lf 1157559253780561928) (lf 102266662445202) (lf 102266662445202)) (node (lf 5704818709) (lf 9076842994153359736840) (lf 5704818709) (lf 5704818709)) (node (lf 3187075) (lf 882787997719232534) (lf 3187075) (lf 3187075))) (node (node (lf 963870386419859607) (lf 7379481342685233922078) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622839) (lf 17247879188) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 9224119711366920847372) (lf 6241869853) (lf 6241869853)) (node (lf 3260711) (lf 9002812839971183280166) (lf 3260711) (lf 3260711))) (node (node (lf 99517413531813) (lf 8855256906177794457646) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105535) (lf 891820489163980868) (lf 2105535) (lf 2105535)) (node (lf 62129453998121) (lf 9224110705267177717774) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195219) (lf 1107993268392394820) (lf 3195219) (lf 3195219)))) (node (node (node (lf 92919001325701) (lf 6420169578360718196752) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288719399) (lf 9372062994310682837068) (lf 3288719399) (lf 3288719399)) (node (lf 14027432077) (lf 6124994647185017716744) (lf 14027432077) (lf 14027432077)) (node (lf 136905775554793) (lf 1126007667169984532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187857) (lf 7822230218754297856024) (lf 1187857) (lf 1187857)) (node (lf 134702859460787) (lf 1044923633632083980) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973401623) (lf 7305550241306580729868) (lf 5973401623) (lf 5973401623)) (node (lf 3383707) (lf 1107967979624972310) (lf 3383707) (lf 3383707))) (node (node (lf 12550660253) (lf 9372080983420424912926) (lf 12550660253) (lf 12550660253)) (node (lf 16845856947) (lf 88520753266710) (lf 16845856947) (lf 16845856947)) (node (lf 6376087639) (lf 8560181039900245147660) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 1044926380263669798) (lf 3457325) (lf 3457325))) (node (node (lf 12282306727) (lf 7896134300734210031662) (lf 12282306727) (lf 12282306727)) (node (lf 178126521466949) (lf 141300532625478) (lf 178126521466949) (lf 178126521466949)) (node (lf 68726792478765) (lf 882783599538503694) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539297) (lf 1098987168515080262) (lf 3539297) (lf 3539297)))) (node (node (node (lf 15944059559947) (lf 9371720687753653223440) (lf 15944059559947) (lf 15944059559947)) (node (lf 104465350049934) (lf 9372081016405773746266) (lf 104465350049934) (lf 104465350049934)) (node (lf 13893165199) (lf 9002749773083725561864) (lf 13893165199) (lf 13893165199)) (node (lf 139654890217690) (lf 1126034055449444372) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 7674638256168252833928) (lf 6346391615862070296604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424633258007) (lf 801729253887852558) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061472918) (lf 1098955282677137420) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522833) (lf 801730900873592868) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736230924) (lf 7896044225443127574568) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12684992669) (lf 141298250907684) (lf 12684992669) (lf 12684992669)) (node (lf 9371950412022486253726) (lf 1125976880844750860) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3350935) (lf 8560172053591711318066) (lf 3350935) (lf 3350935))) (node (node (lf 101716168335525) (lf 9371864822732938641460) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893181639) (lf 141303753916524) (lf 13893181639) (lf 13893181639)) (node (lf 13503584177088541573166) (lf 1125977980356362254) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3285391))) (node (node (node (lf 112710479126669) (lf 9371864802941729341456) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653521) (lf 738678858701897736) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 801715507845021704) (lf 14027432137) (lf 14027432137)) (node (lf 140204578889919) (lf 747680008763654166) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 47832447049751) (lf 7822320292945868685340) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 88520752545812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 7231862344203410636812) (lf 16711885001) (lf 16711885001)) (node (lf 3473693) (lf 9003056033251550101540) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627843072142) (lf 7822203208151649861676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292319) (lf 91268123033638) (lf 12819292319) (lf 12819292319)) (node (lf 2105561) (lf 6124994650483552600078) (lf 2105561) (lf 2105561)) (node (lf 3227975) (lf 1107983372787761202) (lf 3227975) (lf 3227975))) (node (node (lf 3154485259) (lf 8043744286519220420662) (lf 3154485259) (lf 3154485259)) (node (lf 99135754527523827993837576) (lf 7305541231908302716936) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 68727329169461) (lf 1125982378402168852) (lf 68727329169461) (lf 68727329169461)) (lf 3277175)))) (node (node (node (node (lf 882795696314450053) (lf 3441023) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7315234829) (lf 9371873840927309676616) (lf 7315234829) (lf 7315234829)) (node (lf 14698537165) (lf 738665108095533064) (lf 14698537165) (lf 14698537165)) (node (lf 17114800375) (lf 891810587452260372) (lf 17114800375) (lf 17114800375))) (node (node (lf 43433863536651) (lf 6715371531134182948888) (lf 43433863536651) (lf 43433863536651)) (node (lf 31339638579221) (lf 141296639574028) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045589) (lf 1107960283043561480) (lf 64327672045589) (lf 64327672045589)) (node (lf 3252619) (lf 891795196839772182) (lf 3252619) (lf 3252619))) (node (node (lf 31337759285257) (lf 7379517371482252951582) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 738678859641421846) (lf 16711622809) (lf 16711622809)) (node (lf 6241755165) (lf 801717706734059532) (lf 6241755165) (lf 6241755165)) (node (lf 3424553) (lf 8560172046994641551398) (lf 3424553) (lf 3424553))) (node (node (lf 98967590600869) (lf 7896044228741662457902) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105533) (lf 107762944933956) (lf 2105533) (lf 2105533)) (node (lf 1621357445551554600) (lf 747675610851360782) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342675) (lf 1126007667170328644) (lf 3342675) (lf 3342675)))) (node (node (node (lf 110511187435657) (lf 9371648630159615164432) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468967) (lf 9371909873022863589454) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 8559964864919107715080) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905641107641) (lf 1098987168514752532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 26939175854089) (lf 9371765728147973521432) (lf 26939175854089) (lf 26939175854089)) (node (lf 846777897163571364) (lf 88520082178060) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7986667591) (lf 9002650696090946486284) (lf 7986667591) (lf 7986667591)) (node (lf 3326217) (lf 6567788577942053109796) (lf 3326217) (lf 3326217))) (node (node (lf 14698143891) (lf 7600842277067709333544) (lf 14698143891) (lf 14698143891)) (node (lf 4094074909) (lf 1157560354231730198) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 9076689873965052117004) (lf 8523604055) (lf 8523604055)) (node (lf 3227955) (lf 9224416963235979001894) (lf 3227955) (lf 3227955))) (node (node (lf 31338833174565) (lf 9371873826633658515502) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 1157560357452955718) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129722466349) (lf 9224254820455253835790) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260771) (lf 127550731681896) (lf 3260771) (lf 3260771)))) (node (node (node (lf 42334217674763) (lf 9371729694952907980816) (lf 42334217674763) (lf 42334217674763)) (node (lf 7583703087) (lf 141296371245064) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 7231871349203642138632) (lf 7583965263) (lf 7583965263)) (node (lf 2072701) (lf 7231862349700968775702) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 8043492070646436053020) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 1157533965415399438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 6124994649384040972300) (lf 8120901719) (lf 8120901719)) (node (lf 3211543) (lf 882795694166409252) (lf 3211543) (lf 3211543))) (node (node (lf 34636696838159) (lf 9371846801737359360040) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341807) (lf 1157560355171254308) (lf 4228341807) (lf 4228341807)) (node (lf 1056861) (lf 675618010907705358) (lf 1056861) (lf 1056861)) (node (lf 3473729) (lf 9076680887656518287410) (lf 3473729) (lf 3473729))) (node (node (lf 128104447402121) (lf 7600896327959819272246) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 137449758998638) (lf 1646665) (lf 1646665)) (node (lf 62129856946281) (lf 9224470993237368012814) (lf 62129856946281) (lf 62129856946281)) (lf 3408241))) (node (node (node (lf 112711552835717) (lf 9372026932528314974224) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439284441139) (lf 801729253485199368) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 7305793433487435923464) (lf 16174948497) (lf 16174948497)) (node (lf 1153061709118423230) (lf 9224119716864478986262) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 87421443301523) (lf 9372026939125384740892) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 91270269943828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 738667312084975628) (lf 1794139) (lf 1794139)) (node (lf 3440927) (lf 1107975676206350372) (lf 3440927) (lf 3440927))) (node (node (lf 270361) (lf 9371864818334892130348) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 1157559255793827878) (lf 17114325151) (lf 17114325151)) (node (lf 9445732885817342951584) (lf 8559964868217642598414) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375433) (lf 891820485607211076) (lf 3375433) (lf 3375433))) (node (node (lf 7181017099) (lf 9371927874227233570870) (lf 7181017099) (lf 7181017099)) (node (lf 119310502125765) (lf 9002641686692668473352) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104933028021) (lf 891802890870751252) (lf 139104933028021) (lf 139104933028021)) (lf 3408249)))) (node (node (node (node (lf 40134926016521) (lf 6420151563962208682000) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 9298122893429356281928) (lf 103915460010125) (lf 103915460010125)) (node (lf 1786062) (lf 891787497707831304) (lf 1786062) (lf 1786062)) (node (lf 2039929) (lf 1098976173398310932) (lf 2039929) (lf 2039929))) (node (node (lf 9961593105864873598986) (lf 6862963498122637312024) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 64324987412501) (lf 1157515273583230988) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 1125974681821495304) (lf 134705007206597) (lf 134705007206597)) (node (lf 3318163) (lf 1044917584170647574) (lf 3318163) (lf 3318163))) (node (node (lf 119307280507017) (lf 7896107270340352737310) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341811) (lf 801729254424723478) (lf 4228341811) (lf 4228341811)) (node (lf 16980353243) (lf 9224173754562449391628) (lf 16980353243) (lf 16980353243)) (node (lf 3162411) (lf 9076680881059448520742) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 9297996778346138517550) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 1107993268392067105) (lf 1450145) (lf 1450145)) (node (lf 7449976939) (lf 8560090969007209201678) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 1044943972449714246) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900803498022609028) (lf 7379409277394614468624) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61027123585039) (lf 9371909876321398472788) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028331806791) (lf 9224047651573859532808) (lf 61028331806791) (lf 61028331806791)) (node (lf 69827377979483) (lf 1108013059601661972) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 82209907429036952849072136) (lf 9371864807339775852568) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098981675520925860) (lf 88520215658510) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426780905495) (lf 738667307118788620) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211535) (lf 747687705345048612) (lf 3211535) (lf 3211535))) (node (node (lf 119859250970780) (lf 9150368779262130241576) (lf 119859250970780) (lf 119859250970780)) (node (lf 8389107741) (lf 747687706754334756) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 9076842996352382992396) (lf 8523603999) (lf 8523603999)) (node (lf 3375413) (lf 1125991174495895590) (lf 3375413) (lf 3375413))) (node (node (lf 31338833174537) (lf 9371909855430677545006) (lf 31338833174537) (lf 31338833174537)) (node (lf 116561924366468) (lf 141302814326888) (lf 116561924366468) (lf 116561924366468)) (node (lf 13429734148749316948012) (lf 9076689875064563744782) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3211625) (lf 1126027458379628648) (lf 3211625) (lf 3211625)))) (node (node (node (lf 42334217805837) (lf 7896026197850478526480) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703081) (lf 17247879201) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 747672312316477448) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792886373586534460) (lf 738672809643114518) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1243022086335823893) (lf 7379481341585722294300) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 135802102669491) (lf 88520216395790) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901705) (lf 8559964867118130970636) (lf 8120901705) (lf 8120901705)) (node (lf 3408153) (lf 9224254832549881741348) (lf 3408153) (lf 3408153))) (node (node (lf 10551960982613844549654) (lf 9150548923247225389096) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8523341879) (lf 882796797234806822) (lf 8523341879) (lf 8523341879)) (node (lf 1827033) (lf 882783596853755918) (lf 1827033) (lf 1827033)) (node (lf 3178821) (lf 891810590136778802) (lf 3178821) (lf 3178821))) (node (node (lf 128105521160357) (lf 8855337975369133785142) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 1157562559697469558) (lf 44535120453641) (lf 44535120453641)) (node (lf 111225898279994892218925104) (lf 801723200399654932) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3506545))) (node (node (node (lf 918828891648401540) (lf 7379400274593406222360) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 168229171806259) (lf 1157532865501102088) (lf 168229171806259) (lf 168229171806259)) (node (lf 22683500628) (lf 9076680864566774104072) (lf 22683500628) (lf 22683500628)) (node (lf 1056893) (lf 801723204292198422) (lf 1056893) (lf 1056893))) (node (node (lf 118208171548823) (lf 6420223629252828135454) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639543) (lf 107762944606228) (lf 8120639543) (lf 8120639543)) (node (lf 16846135515) (lf 6567788564747913576460) (lf 16846135515) (lf 16846135515)) (node (lf 3195173) (lf 1125990074984284196) (lf 3195173) (lf 3195173))) (node (node (lf 1319065) (lf 9372062976718496792620) (lf 1319065) (lf 1319065)) (node (lf 1056831) (lf 891810593559330866) (lf 1056831) (lf 1056831)) (node (lf 1908903) (lf 9224047654872394416142) (lf 1908903) (lf 1908903)) (node (lf 3490121) (lf 9224263857341322543172) (lf 3490121) (lf 3490121))) (node (node (lf 7181131787) (lf 9372080996614564446262) (lf 7181131787) (lf 7181131787)) (node (lf 128106595147913) (lf 5534662808028219293704) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355885252788) (lf 1107975676205760532) (lf 136355885252788) (lf 136355885252788)) (lf 3506553))))) (node (node (node (node (node (lf 1196164) (lf 3342715) (lf 1196164) (lf 1196164)) (node (lf 1342130966965370890) (lf 9150548933142830039098) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 128106595131529) (lf 8559928836122088685576) (lf 128106595131529) (lf 128106595131529)) (node (lf 69827109511223) (lf 1044926379994693652) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 17043571204107) (lf 6346391613663047041048) (lf 17043571204107) (lf 17043571204107)) (node (lf 837769598330101906) (lf 141296371859464) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 6241820741) (lf 9224263824355973709832) (lf 6241820741) (lf 6241820741)) (node (lf 2105593) (lf 7305793441184017317910) (lf 2105593) (lf 2105593))) (node (node (lf 819742003801809042) (lf 9371702681051725103134) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 94300641405253634983526424) (lf 127554154201108) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6241869909) (lf 747674511339733004) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 8560090982201348735014) (lf 3162407) (lf 3162407))) (node (node (lf 160531650773029) (lf 6863008546213539004462) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564857) (lf 1157559256599134258) (lf 1564857) (lf 1564857)) (node (lf 1908841) (lf 8560027918612425900046) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 9224416979728653418564) (lf 3359055) (lf 3359055)))) (node (node (node (lf 84122371432581) (lf 9297843639466133225488) (lf 84122371432581) (lf 84122371432581)) (node (lf 103365704188044) (lf 9371900864724097204300) (lf 103365704188044) (lf 103365704188044)) (node (lf 12249124504285802504204) (lf 1107960283042840584) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 113643749955258445950812216) (lf 107759387836436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113260302041231) (lf 7600842268271616311320) (lf 113260302041231) (lf 113260302041231)) (node (lf 101716973740197) (lf 891789696731193356) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716100) (lf 6124958620587021942796) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3482023) (lf 1098960780235997206) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161576584) (lf 8855401012569777553438) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325107) (lf 1157552657650221078) (lf 12819325107) (lf 12819325107)) (node (lf 16980353229) (lf 9002893890470824935436) (lf 16980353229) (lf 16980353229)) (node (lf 3326251) (lf 9002902911963730853926) (lf 3326251) (lf 3326251))) (node (node (lf 161631833538599) (lf 9150485876150976970798) (lf 161631833538599) (lf 161631833538599)) (node (lf 46734412161093) (lf 1157552660871446598) (lf 46734412161093) (lf 46734412161093)) (node (lf 1007723) (lf 9224173755661961019406) (lf 1007723) (lf 1007723)) (node (lf 3440993) (lf 1098987168515063878) (lf 3440993) (lf 3440993)))) (node (node (node (lf 106507) (lf 7379454313390888255504) (lf 106507) (lf 106507)) (node (lf 96768768655502) (lf 9372062999808240975958) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027448519) (lf 8560027915313891016712) (lf 14027448519) (lf 14027448519)) (node (lf 13946306040904549089338) (lf 137447141638164) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 7674566190327676371080) (lf 9372062965723380514840) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65425170161715) (lf 1157515273717448718) (lf 65425170161715) (lf 65425170161715)) (node (lf 999917878962077846) (lf 1044912086343385100) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3440913) (lf 7231925407792333471780) (lf 3440913) (lf 3440913))) (node (node (lf 10478164982626875768844) (lf 8855256902879259574312) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12685058221) (lf 1157533966891794468) (lf 12685058221) (lf 12685058221)) (node (lf 17114587343) (lf 1125976880844734476) (lf 17114587343) (lf 17114587343)) (node (lf 3506487) (lf 9224471006431507546150) (lf 3506487) (lf 3506487))) (node (node (lf 57728185999369) (lf 9372080992216517935150) (lf 57728185999369) (lf 57728185999369)) (node (lf 179225630408775) (lf 10805428332) (lf 179225630408775) (lf 179225630408775)) (node (lf 62129856700463) (lf 78072708431886) (lf 62129856700463) (lf 62129856700463)) (node (lf 3309933) (lf 1126035154961088622) (lf 3309933) (lf 3309933)))) (node (node (node (lf 95117487743109) (lf 7896107262643771342864) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686383) (lf 88519813005320) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 7305712368694143107080) (lf 14027448521) (lf 14027448521)) (node (lf 69827243729007) (lf 7231871356900223533078) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 30238650343447) (lf 7896026204447548293148) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 1157560353694859278) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 9224047653772882788364) (lf 14564368585) (lf 14564368585)) (node (lf 3375389) (lf 9076689887159191650340) (lf 3375389) (lf 3375389))) (node (node (lf 12819095695) (lf 9372062974519473537064) (lf 12819095695) (lf 12819095695)) (node (lf 12819325087) (lf 1044926383820439590) (lf 12819325087) (lf 12819325087)) (node (lf 2105565) (lf 1107963581577723918) (lf 2105565) (lf 2105565)) (node (lf 3342661) (lf 97863917731890) (lf 3342661) (lf 3342661))) (node (node (lf 8560118005452542083208) (lf 9150512902146787754038) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 6124949611188743929864) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727597867093) (lf 82470754238484) (lf 68727597867093) (lf 68727597867093)) (lf 3342709)))) (node (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 3020201997) (lf 9372080998813587701818) (lf 3020201997) (lf 3020201997)) (node (lf 8560262138234951729288) (lf 9076437670186895654920) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1684415537923153974) (lf 1107976775717404692) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 43433863553039) (lf 8043492068447412797464) (lf 43433863553039) (lf 43433863553039)) (node (lf 102266796662930) (lf 1125988426656464904) (lf 102266796662930) (lf 102266796662930)) (node (lf 7852433429) (lf 9224416946743304585224) (lf 7852433429) (lf 7852433429)) (node (lf 3195139) (lf 9076680872263355498518) (lf 3195139) (lf 3195139))) (node (node (lf 963870386419851410) (lf 7895990176750040891422) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416622745) (lf 141303619682324) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 7231925394598193938444) (lf 8389369941) (lf 8389369941)) (node (lf 3309863) (lf 9076599816266155704358) (lf 3309863) (lf 3309863))) (node (node (lf 99517145063557) (lf 9150404811357684154414) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548473) (lf 1157533969039278148) (lf 1548473) (lf 1548473)) (node (lf 66527500509225) (lf 7231871352502177021966) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227987) (lf 1126007667170312260) (lf 3227987) (lf 3227987)))) (node (node (node (lf 110511187370117) (lf 7379400270195359711248) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449485359) (lf 9372081008709192351820) (lf 7449485359) (lf 7449485359)) (node (lf 14832738501) (lf 6567716504954852261896) (lf 14832738501) (lf 14832738501)) (node (lf 136905775554777) (lf 1044943972181000212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9346855575561) (lf 7379517368183718068248) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 1157552656979132428) (lf 134702322573477) (lf 134702322573477)) (node (lf 6376054855) (lf 8559928838321111941132) (lf 6376054855) (lf 6376054855)) (node (lf 3178761) (lf 1125982378402889750) (lf 3178761) (lf 3178761))) (node (node (lf 14698143901) (lf 6420241649148895789096) (lf 14698143901) (lf 14698143901)) (node (lf 1126004373065261234) (lf 141297311399958) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6376087631) (lf 891789699281633292) (lf 6376087631) (lf 6376087631)) (node (lf 3506477) (lf 1044926380397887526) (lf 3506477) (lf 3506477))) (node (node (lf 12282355879) (lf 8855364992568851546158) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 1098987171535028294) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930564993069) (lf 882783599672721422) (lf 59930564993069) (lf 59930564993069)) (node (lf 3162467) (lf 1107994367904038982) (lf 3162467) (lf 3162467)))) (node (node (node (lf 42332338626571) (lf 7379481334988652527632) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288719405) (lf 9372063014101892137072) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 9076536749378697986056) (lf 14966972559) (lf 14966972559)) (node (lf 139654890217658) (lf 1126035154961088532) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1237139) (lf 7379409283991684235292) (lf 1237139) (lf 1237139)) (node (lf 34638307581975) (lf 1157522970298957838) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553853078) (lf 1107962482066096140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178773) (lf 801730901007810596) (lf 3178773) (lf 3178773))) (node (node (lf 14832345229) (lf 9371783751342576058408) (lf 14832345229) (lf 14832345229)) (node (lf 16980091053) (lf 141298250924068) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 9076897039547911536652) (lf 778333) (lf 778333)) (node (lf 3375425) (lf 882803390747803698) (lf 3375425) (lf 3375425))) (node (node (lf 92919941079177) (lf 9298122882434240004148) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430052551) (lf 141304022384748) (lf 14430052551) (lf 14430052551)) (node (lf 13503521126143666798638) (lf 1107963581578461198) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3309935))) (node (node (node (lf 112711552868493) (lf 8043735258429244735504) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 747672307484598280) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 9002812823478508863496) (lf 16174948557) (lf 16174948557)) (node (lf 1153061709118619870) (lf 747680008897871894) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1252047977422454807) (lf 9371864809538799108124) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 9076653869361651925142) (lf 141297310679060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 7305649320498383061004) (lf 14564270233) (lf 14564270233)) (node (lf 3490077) (lf 9076843009546522525732) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 8855256905078282829868) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 141298385125414) (lf 17114325175) (lf 17114325175)) (node (lf 1777825) (lf 6567716508253387145230) (lf 1777825) (lf 1777825)) (node (lf 3260743) (lf 1125997771565678642) (lf 3260743) (lf 3260743))) (node (node (lf 7181033517) (lf 8855401025763917086774) (lf 7181033517) (lf 7181033517)) (node (lf 99135754527527676485877768) (lf 8559919828922833928200) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1675407239156768852) (lf 747687700647411732) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3309943)))) (node (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 8043744296414825070664) (lf 59926403915789) (lf 59926403915789)) (node (lf 14631420108) (lf 747672307484491784) (lf 14631420108) (lf 14631420108)) (node (lf 140204310192311) (lf 1044932977064558612) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 43433863667727) (lf 7379454317788934766616) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661834773) (lf 725162012774154252) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 1125974681821478920) (lf 64327135043605) (lf 64327135043605)) (node (lf 3260675) (lf 891795196973989910) (lf 3260675) (lf 3260675))) (node (node (lf 84628054252200188107210772) (lf 7896026205547059920926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 1157515274254319638) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 801717706868277260) (lf 8389369885) (lf 8389369885)) (node (lf 3457321) (lf 882796793678037030) (lf 3457321) (lf 3457321))) (node (node (lf 94569275629700) (lf 8043618181331607306286) (lf 94569275629700) (lf 94569275629700)) (node (lf 1515697) (lf 141300398391364) (lf 1515697) (lf 1515697)) (node (lf 1621361843598065704) (lf 9076545759876487626766) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391829) (lf 9076897070334237114436) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110512261177481) (lf 6198817656675055681552) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449600047) (lf 9372026966613175435342) (lf 7449600047) (lf 7449600047)) (node (lf 121509793800333) (lf 675614718144200712) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445854497302006923448) (lf 1107994367903711252) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 44531361898505) (lf 7822320290746845429784) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675520925874) (lf 1157559254048997388) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5839052823) (lf 9076437672385918910476) (lf 5839052823) (lf 5839052823)) (node (lf 3244301) (lf 7231871364596804927524) (lf 3244301) (lf 3244301))) (node (node (lf 14698373279) (lf 7895990182247599030312) (lf 14698373279) (lf 14698373279)) (node (lf 8389107765) (lf 1157562553255018518) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 9224263826554996965388) (lf 6376054815) (lf 6376054815)) (node (lf 3277107) (lf 91266847965222) (lf 3277107) (lf 3277107))) (node (node (lf 22542605918217) (lf 8855401021365870575662) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924391109) (lf 1126008769299300422) (lf 116561924391109) (lf 116561924391109)) (node (lf 68726792233005) (lf 8560181040999756775438) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309923) (lf 1108013059601694824) (lf 3309923) (lf 3309923)))) (node (node (node (lf 24740957921293) (lf 7379508356586416799760) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 10805583892) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 7305658325498614562824) (lf 5436465169) (lf 5436465169)) (node (lf 68727732084845) (lf 7305649325995941199894) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46731190542357) (lf 6420223628153316507676) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 1044923633766301710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 6567716507153875517452) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 882795694300626980) (lf 3277079) (lf 3277079))) (node (node (lf 52228882882575) (lf 9371864816135868874792) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 1125990074983677985) (lf 4228341791) (lf 4228341791)) (node (lf 729169) (lf 738668406630416398) (lf 729169) (lf 729169)) (node (lf 3506497) (lf 9224254840246463135794) (lf 3506497) (lf 3506497))) (node (node (lf 97318121808009) (lf 7896044233139708969014) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 141304022384750) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946257) (lf 9224480000436622770190) (lf 62129856946257) (lf 62129856946257)) (lf 3441009))) (node (node (node (lf 112711552966797) (lf 9372080975723843518480) (lf 112711552966797) (lf 112711552966797)) (node (lf 1378133375436881971) (lf 882780298318979080) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 6107619413) (lf 8560172030501967134728) (lf 6107619413) (lf 6107619413)) (node (lf 1153061708849987774) (lf 7231925400095752077334) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 100615582834835) (lf 9372062967922403770396) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 141298384551956) (lf 3825655861) (lf 3825655861)) (node (lf 8255152219) (lf 9002749775282748817420) (lf 8255152219) (lf 8255152219)) (node (lf 3490079) (lf 1125990074984267812) (lf 3490079) (lf 3490079))) (node (node (lf 270353) (lf 9371900847131911159852) (lf 270353) (lf 270353)) (node (lf 516157) (lf 1157560355305472038) (lf 516157) (lf 516157)) (node (lf 2900074) (lf 675618016679084046) (lf 2900074) (lf 2900074)) (node (lf 3408201) (lf 891820485741428804) (lf 3408201) (lf 3408201))) (node (node (lf 3959808011) (lf 9150666024534118629430) (lf 3959808011) (lf 3959808011)) (node (lf 128106595147973) (lf 9076428662987640897544) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104664330421) (lf 1044925280483049492) (lf 139104664330421) (lf 139104664330421)) (lf 3424633)))) (node (node (node (node (lf 40134926082057) (lf 7379382255796850196496) (lf 40134926082057) (lf 40134926082057)) (node (lf 846773498580074636) (lf 9371909869724328706120) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 1044909887320129544) (lf 1679437) (lf 1679437)) (node (lf 66528440393833) (lf 1107983372787269652) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 96217938927759) (lf 7895981166252251250712) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864341) (lf 747686058225090572) (lf 64325255864341) (lf 64325255864341)) (node (lf 120960776315076) (lf 9224470989938833129480) (lf 120960776315076) (lf 120960776315076)) (node (lf 3326211) (lf 1044917584304865302) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007063) (lf 7600977379558972555294) (lf 119309428007063) (lf 119309428007063)) (node (lf 67624193450035) (lf 882794047717539862) (lf 67624193450035) (lf 67624193450035)) (node (lf 14832853149) (lf 7305793435686459179020) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 9224254833649393369126) (lf 3195179) (lf 3195179))) (node (node (lf 30239724216359) (lf 9371783754641110941742) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105521) (lf 1107993269130674244) (lf 2105521) (lf 2105521)) (node (lf 8255283307) (lf 801718806245687310) (lf 8255283307) (lf 8255283307)) (node (lf 3539291) (lf 1044943972583931974) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900812294115631236) (lf 7526983229984559317008) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 97318524477583) (lf 9372026969911710318676) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330887) (lf 6125057697579801018376) (lf 61029271330887) (lf 61029271330887)) (node (lf 69827377979451) (lf 1126027458379579412) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 82209907429036952849055752) (lf 8043744270026546003992) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 141296773791758) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 747674506507747340) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 747687705479266340) (lf 3244303) (lf 3244303))) (node (node (lf 119859250954386) (lf 9371729708147047514152) (lf 119859250954386) (lf 119859250954386)) (node (lf 12685107381) (lf 882795697723179044) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 9224416948942327840780) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 1098969576329035814) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241161) (lf 9150666020136072118318) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 1157559260223012968) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845393964) (lf 9224263827654508593166) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3309929) (lf 134148204118124) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9887652997286160605194) (lf 9371765723749927010320) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703057) (lf 725156514947497992) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 9002758780282980319240) (lf 7583965257) (lf 7583965257)) (node (lf 1153060609606975708) (lf 9002749780780306956310) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1243039678521868309) (lf 7527055294175667142684) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 101717107859607) (lf 141296774529038) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 675616917167456268) (lf 8120901657) (lf 8120901657)) (node (lf 3424537) (lf 8560181053094384680996) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613844549646) (lf 9298122875837170237480) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228243487) (lf 891803990382395425) (lf 4228243487) (lf 4228243487)) (node (lf 1827025) (lf 891790796242714638) (lf 1827025) (lf 1827025)) (node (lf 3195205) (lf 9002902918560800620594) (lf 3195205) (lf 3195205))) (node (node (lf 128104447385737) (lf 9150485880549023481910) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 5239505895649074839560) (lf 57730333745223) (lf 57730333745223)) (node (lf 140753663492304) (lf 882787994900283412) (lf 140753663492304) (lf 140753663492304)) (lf 3539313))) (node (node (node (lf 918828892453732493) (lf 7895909108658213191704) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102816619602099) (lf 891801246032773128) (lf 102816619602099) (lf 102816619602099)) (node (lf 22683533396) (lf 9224254817156718952456) (lf 22683533396) (lf 22683533396)) (node (lf 1056889) (lf 801723204426416150) (lf 1056889) (lf 1056889))) (node (node (lf 118209782161559) (lf 6715371534432717832222) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639465) (lf 107760797122580) (lf 3825639465) (lf 3825639465)) (node (lf 1810651) (lf 7231871351402665394188) (lf 1810651) (lf 1810651)) (node (lf 3227941) (lf 9224471005331995918372) (lf 3227941) (lf 3227941))) (node (node (lf 1319057) (lf 9372080991117006307372) (lf 1319057) (lf 1319057)) (node (lf 499769) (lf 1157533967831318578) (lf 499769) (lf 499769)) (node (lf 2023623) (lf 6125057700878335901710) (lf 2023623) (lf 2023623)) (node (lf 3539273) (lf 1044942872938086468) (lf 3539273) (lf 3539273))) (node (node (lf 1342104577880981514) (lf 9371864826031473524794) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 128107132035269) (lf 6051171642093026263048) (lf 128107132035269) (lf 128107132035269)) (node (lf 138554908508340) (lf 1125990074983677972) (lf 138554908508340) (lf 138554908508340)) (lf 3539321))))) (node (node (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 9371909862027747311674) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 639585921125171208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528440148023) (lf 91266713174036) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 25839664226315) (lf 6420178589958019465240) (lf 25839664226315) (lf 25839664226315)) (node (lf 102266796671155) (lf 88519813742600) (lf 102266796671155) (lf 102266796671155)) (node (lf 6241820693) (lf 1044909887589253128) (lf 6241820693) (lf 6241820693)) (node (lf 2105585) (lf 8560172038198548529174) (lf 2105585) (lf 2105585))) (node (node (lf 963857191877664914) (lf 6862963501421172195358) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416639145) (lf 141302814277652) (lf 12416639145) (lf 12416639145)) (node (lf 6241869901) (lf 9002758782482003574796) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 801732000385220646) (lf 3211559) (lf 3211559))) (node (node (lf 160532187643941) (lf 7600878309163263246382) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564849) (lf 1157560356110778418) (lf 1564849) (lf 1564849)) (node (lf 66528037642313) (lf 738668411462385678) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539279) (lf 107759522381892) (lf 3539279) (lf 3539279)))) (node (node (node (lf 92918464454789) (lf 9371630615761105649680) (lf 92918464454789) (lf 92918464454789)) (node (lf 846773498580074636) (lf 9371927886321861476428) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114897932) (lf 1125974681820758024) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 113643749955258445145505848) (lf 107759522054164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 113261375783055) (lf 8043564126041450856472) (lf 113261375783055) (lf 113261375783055)) (node (lf 134702591025331) (lf 891801246301208588) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 6567680478356856487948) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 1107967979624955926) (lf 3514795) (lf 3514795))) (node (node (lf 972878685320454280) (lf 9371909846634584522782) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 138001528610995) (lf 88520753250326) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832738461) (lf 9076680866765797359628) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 9076689888258703278118) (lf 3375405) (lf 3375405))) (node (node (lf 100617059377319) (lf 9371846805035894243374) (lf 100617059377319) (lf 100617059377319)) (node (lf 178125984563269) (lf 108862456561734) (lf 178125984563269) (lf 178125984563269)) (node (lf 68727060930667) (lf 7305793436785970806798) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473761) (lf 1107994367904022598) (lf 3473761) (lf 3473761)))) (node (node (node (lf 122891) (lf 6420241635954756255760) (lf 122891) (lf 122891)) (node (lf 104465417232526) (lf 9372081014206750490710) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448463) (lf 738665112927502344) (lf 14027448463) (lf 14027448463)) (node (lf 139105067032763) (lf 135247849963540) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7674638256168252850316) (lf 9372080980121890029592) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 747686058359308302) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568621101206) (lf 76973061865484) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3457297) (lf 7305712384087305895972) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020239958036) (lf 9150404808059149271080) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12685058205) (lf 1044925284308811812) (lf 12685058205) (lf 12685058205)) (node (lf 14966972575) (lf 1098955282677874700) (lf 14966972575) (lf 14966972575)) (node (lf 3522871) (lf 9224480013630762303526) (lf 3522871) (lf 3522871))) (node (node (lf 89464347826477860678582280) (lf 9371765743541136310324) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 179226167279687) (lf 17247879276) (lf 179226167279687) (lf 179226167279687)) (node (lf 69826438094895) (lf 1098956382189486094) (lf 69826438094895) (lf 69826438094895)) (lf 3211631))) (node (node (node (lf 112709673787525) (lf 9371846788543219826704) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686313) (lf 141296371138568) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 8560090965708674318344) (lf 16174948559) (lf 16174948559)) (node (lf 69827243728991) (lf 7305658333195195957270) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 47830836387863) (lf 9371765730346996776988) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 1125988427059118094) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 6125057699778824273932) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 9224263839749136498724) (lf 3391773) (lf 3391773))) (node (node (lf 14966579343) (lf 9372080988917983051816) (lf 14966579343) (lf 14966579343)) (node (lf 17114325179) (lf 1157552658723962918) (lf 17114325179) (lf 17114325179)) (node (lf 1810593) (lf 1125977980355641358) (lf 1810593) (lf 1810593)) (node (lf 3162439) (lf 1098976173398786098) (lf 3162439) (lf 3162439))) (node (node (lf 8560118009301034123400) (lf 9371873831031705026614) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 48933166948361) (lf 6567671468958578475016) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727597867061) (lf 1098960780235292692) (lf 68727597867061) (lf 68727597867061)) (lf 3211639)))) (node (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 7315234853) (lf 9371864833728054919240) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769480) (lf 9224011622776840503304) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1684412239320891446) (lf 1125991174495322132) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 25840603750411) (lf 8855148807692109463576) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482805) (lf 725157614727577612) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 74774173548552) (lf 64327672045637) (lf 64327672045637)) (node (lf 3219847) (lf 9224254824853300346902) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 9371729702649489375262) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 141303753916436) (lf 16711622837) (lf 16711622837)) (node (lf 6241820701) (lf 7305712370893166362636) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 9224173768856100552742) (lf 3326247) (lf 3326247))) (node (node (lf 99517413499013) (lf 7527109347266800336942) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548465) (lf 1044942876494856260) (lf 1548465) (lf 1548465)) (node (lf 1621361844068098120) (lf 7305658328797149446158) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3277139) (lf 1098986069003452484) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110512261111941) (lf 7600761199080276983824) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228243495) (lf 8855401038958056620110) (lf 4228243495) (lf 4228243495)) (node (lf 13758931085) (lf 7231799291609604079624) (lf 13758931085) (lf 13758931085)) (node (lf 136905775554745) (lf 108858899480596) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26939175854093) (lf 7896026202248525037592) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025317) (lf 88520082161676) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986733143) (lf 639588120148426764) (lf 7986733143) (lf 7986733143)) (node (lf 3211529) (lf 9076897045045469675542) (lf 3211529) (lf 3211529))) (node (node (lf 12550643859) (lf 6862972514117985091624) (lf 12550643859) (lf 12550643859)) (node (lf 4094124085) (lf 1157559254720086038) (lf 4094124085) (lf 4094124085)) (node (lf 8523604059) (lf 891789699415851020) (lf 8523604059) (lf 8523604059)) (node (lf 3162419) (lf 9003056034351061729318) (lf 3162419) (lf 3162419))) (node (node (lf 100067236446375) (lf 9150512897748741242926) (lf 100067236446375) (lf 100067236446375)) (node (lf 112713432342661) (lf 1157559257941311558) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930637) (lf 9002893891570336563214) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195235) (lf 1126008766681956422) (lf 3195235) (lf 3195235)))) (node (node (node (lf 24740957888523) (lf 7527055287578597376016) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288719401) (lf 9372081028500401651824) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378695822) (lf 9224110701968642834440) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 138555311210682) (lf 6125057705276382412822) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 12013723795) (lf 7600770212876601507868) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 882794047180668942) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1125976880844013580) (lf 1777753) (lf 1777753)) (node (lf 3293461) (lf 7305793448880598712356) (lf 3293461) (lf 3293461))) (node (node (lf 990895282853224588) (lf 7822320299542938452008) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091037) (lf 1157559255659610148) (lf 16980091037) (lf 16980091037)) (node (lf 778329) (lf 9224470992137856385036) (lf 778329) (lf 778329)) (node (lf 3408193) (lf 882803390882021426) (lf 3408193) (lf 3408193))) (node (node (lf 97318121824393) (lf 9372026952319524274228) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430101703) (lf 141303619682414) (lf 14430101703) (lf 14430101703)) (node (lf 13503584176538449985582) (lf 1125977980356378638) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342703))) (node (node (node (lf 95118293049477) (lf 8043744265628499492880) (lf 95118293049477) (lf 95118293049477)) (node (lf 8855234388183685070992) (lf 747686057956655112) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432081) (lf 9076599799773481287688) (lf 14027432081) (lf 14027432081)) (node (lf 1153061709118619838) (lf 9002758787979561713686) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1252047979033067543) (lf 9371900838335818137628) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9076626847213796245654) (lf 90170758299668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711884953) (lf 8560027917512914272268) (lf 16711884953) (lf 16711884953)) (node (lf 3359007) (lf 9224416962136467374116) (lf 3359007) (lf 3359007))) (node (node (lf 270367) (lf 9371765739143089799212) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 91270270533670) (lf 12819226783) (lf 12819226783)) (node (lf 2105553) (lf 7231799294908138962958) (lf 2105553) (lf 2105553)) (node (lf 3293511) (lf 9076897060438632464434) (lf 3293511) (lf 3293511))) (node (node (lf 3959791627) (lf 9298122883533751631926) (lf 3959791627) (lf 3959791627)) (node (lf 99135754527527676485861384) (lf 630578721870413832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1675405039931916340) (lf 801730896981164052) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3342711)))) (node (node (node (node (lf 22541666230281) (lf 5756068777307456864272) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 8855401035659521736776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1687756) (lf 801715503818244104) (lf 1687756) (lf 1687756)) (node (lf 16577650871) (lf 97863783038996) (lf 16577650871) (lf 16577650871))) (node (node (lf 9961448981879765196810) (lf 7895963151853741735960) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 29140480991253) (lf 1157507577001721868) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 1098953083654619144) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3285391) (lf 9076689879462610255894) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107210760) (lf 8043600158137004769310) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124083) (lf 747686058896179222) (lf 4094124083) (lf 4094124083)) (node (lf 14832853205) (lf 9002812825677532119052) (lf 14832853205) (lf 14832853205)) (node (lf 3506473) (lf 882796793812254758) (lf 3506473) (lf 3506473))) (node (node (lf 98967322140804) (lf 8855274920576303972398) (lf 98967322140804) (lf 98967322140804)) (node (lf 1515681) (lf 107762944950340) (lf 1515681) (lf 1515681)) (node (lf 15638012073) (lf 7231925395697705566222) (lf 15638012073) (lf 15638012073)) (node (lf 3424597) (lf 9224471022924181962820) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110512261243017) (lf 6346391609265000529936) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468943) (lf 9372081009808703979598) (lf 7449468943) (lf 7449468943)) (node (lf 990906280989720716) (lf 675614718278418440) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9445854496202495295672) (lf 1126008766681628692) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 44531361882121) (lf 7896107267041817853976) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296319140) (lf 1107974028415385612) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7986667543) (lf 9224011624975863758860) (lf 7986667543) (lf 7986667543)) (node (lf 3293453) (lf 7305658340891777351716) (lf 3293453) (lf 3293453))) (node (node (lf 102265185861778) (lf 8043564134837543878696) (lf 102265185861778) (lf 102265185861778)) (node (lf 4094009373) (lf 747687700647411745) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 1044912086612508684) (lf 8523604047) (lf 8523604047)) (node (lf 3309875) (lf 1098969576329019430) (lf 3309875) (lf 3309875))) (node (node (lf 57727112241189) (lf 9150548926545760272430) (lf 57727112241189) (lf 57727112241189)) (node (lf 112163609419908) (lf 1157562556476244038) (lf 112163609419908) (lf 112163609419908)) (node (lf 13429788193594314408012) (lf 891790798793261070) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342691) (lf 1126027458379612264) (lf 3342691) (lf 3342691)))) (node (node (node (lf 42333143965709) (lf 7822230214356251344912) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 141302814277665) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 8560036922513145774088) (lf 5436448841) (lf 5436448841)) (node (lf 114852675792889672658419772) (lf 8560027923010472411158) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46732801155093) (lf 7379454319987958022172) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 1157552657113350158) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 7231799293808627335180) (lf 8120901717) (lf 8120901717)) (node (lf 3293463) (lf 9002893903664964468772) (lf 3293463) (lf 3293463))) (node (node (lf 10551816850933027094542) (lf 7896134297435675148328) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4228309039) (lf 1125990075454144548) (lf 4228309039) (lf 4228309039)) (node (lf 106390194915959185433296928) (lf 747675606019375118) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522881) (lf 8560181060790966075442) (lf 3522881) (lf 3522881))) (node (node (lf 128104984289445) (lf 8855274924974350483510) (lf 128104984289445) (lf 128104984289445)) (node (lf 40136939708425) (lf 1157560360539963508) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946225) (lf 738672804676943892) (lf 62129856946225) (lf 62129856946225)) (lf 3457393))) (node (node (node (lf 774704907479523460) (lf 5829873772398985314328) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 168228903354419) (lf 882794046778015752) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505596500) (lf 882780301003620360) (lf 185823505596500) (lf 185823505596500)) (node (lf 2105473) (lf 7305712376390724501526) (lf 2105473) (lf 2105473))) (node (node (lf 118207768879251) (lf 9372080982320913285148) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655849) (lf 141299189956628) (lf 3825655849) (lf 3825655849)) (node (lf 8255168603) (lf 9076536751577721241612) (lf 8255168603) (lf 8255168603)) (node (lf 3522847) (lf 1098968476817408036) (lf 3522847) (lf 3522847))) (node (node (lf 1319071) (lf 9371909854331165917228) (lf 1319071) (lf 1319071)) (node (lf 516153) (lf 1157562554328760358) (lf 516153) (lf 516153)) (node (lf 2023657) (lf 675618016813301774) (lf 2023657) (lf 2023657)) (node (lf 3424585) (lf 9002902928456405270596) (lf 3424585) (lf 3424585))) (node (node (lf 7181131823) (lf 9372026953419035902006) (lf 7181131823) (lf 7181131823)) (node (lf 110514274869385) (lf 9224002615577585745928) (lf 110514274869385) (lf 110514274869385)) (node (lf 138555110105300) (lf 90167201529876) (lf 138555110105300) (lf 138555110105300)) (lf 3449251)))) (node (node (node (node (lf 1188972293469110281) (lf 7895891089861657165840) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 103365905588388) (lf 9372026963314640552008) (lf 103365905588388) (lf 103365905588388)) (node (lf 51132458639373) (lf 74774038609928) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528440295481) (lf 1125997771565187092) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 113810124972175) (lf 8043555118842196099096) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987297813) (lf 801729253753634828) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184308437) (lf 639588114242846732) (lf 134155184308437) (lf 134155184308437)) (node (lf 3350935) (lf 9076843001849941131286) (lf 3350935) (lf 3350935))) (node (node (lf 828750302635278472) (lf 9371864810638310735902) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8254873651) (lf 891801246972297238) (lf 8254873651) (lf 8254873651)) (node (lf 14832804045) (lf 8560172032700990390284) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 8560181054193896308774) (lf 3244331) (lf 3244331))) (node (node (lf 1324087980348211239) (lf 7600959373956556062766) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105505) (lf 1126007667169984545) (lf 2105505) (lf 2105505)) (node (lf 893035) (lf 801718806379905038) (lf 893035) (lf 893035)) (node (lf 3318163) (lf 9076843028238220197958) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652502148) (lf 7895918111459421437968) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105015105872015) (lf 9372081013107238862932) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 6567779555349635563528) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727731871803) (lf 7382859796) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 79724190736521) (lf 8855401009271242670104) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 725162012908371982) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 801717702841499660) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 9002758795676143108132) (lf 3293455) (lf 3293455))) (node (node (lf 119859250970770) (lf 7379508369780556333096) (lf 119859250970770) (lf 119859250970770)) (node (lf 12685107373) (lf 891802890870751265) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 76973196804108) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 1107976775717994534) (lf 3424565) (lf 3424565))) (node (node (lf 57727649128485) (lf 9298239972726016966702) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834058006599) (lf 1108013059601661985) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929871) (lf 1044913186124136462) (lf 62129856929871) (lf 62129856929871)) (node (lf 3342697) (lf 135247849963628) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9887797121270329483274) (lf 7379535378184181071888) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879702701) (lf 1157502079175065608) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 9076545756577952743432) (lf 5436416017) (lf 5436416017)) (node (lf 1153060609606779068) (lf 9076536757075279380502) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1243039680132481045) (lf 7600842270470639566876) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 135802505322675) (lf 1098966829294845966) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564384981) (lf 675616917301673996) (lf 14564384981) (lf 14564384981)) (node (lf 3473689) (lf 891802893421166628) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614550765582) (lf 9371909852132142661672) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 891803996489564198) (lf 8523341855) (lf 8523341855)) (node (lf 2105567) (lf 78072573493262) (lf 2105567) (lf 2105567)) (node (lf 3227973) (lf 9076689894855773044786) (lf 3227973) (lf 3227973))) (node (node (lf 6789194545579406164104) (lf 9371846809433940754486) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964745) (lf 630578715964833800) (lf 48933166964745) (lf 48933166964745)) (node (lf 140753663295664) (lf 891795194289242132) (lf 140753663295664) (lf 140753663295664)) (lf 3178869))) (node (node (node (lf 918828892453707908) (lf 8043483061248158040088) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 100617462112403) (lf 1157533965012746248) (lf 100617462112403) (lf 100617462112403)) (node (lf 22683533398) (lf 8560181037701221892104) (lf 22683533398) (lf 22683533398)) (node (lf 1056881) (lf 9002812831175090257942) (lf 1056881) (lf 1056881))) (node (node (lf 100615985488019) (lf 7379454321087469649950) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639541) (lf 141300398063636) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 7305658327697637818380) (lf 16846151899) (lf 16846151899)) (node (lf 3260709) (lf 9224480012531250675748) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 7379508373079091216430) (lf 1351717) (lf 1351717)) (node (lf 499761) (lf 1157552659529269298) (lf 499761) (lf 499761)) (node (lf 2023591) (lf 6567779558648170446862) (lf 2023591) (lf 2023591)) (node (lf 3391821) (lf 1044942873072304196) (lf 3391821) (lf 3391821))) (node (node (lf 1342130966965370924) (lf 8855364999165921312826) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114912455598217) (lf 6567680476157833232392) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135043461982617780) (lf 801731996492808212) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p32685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27e434389f70d0627ec33b8a8517720fec20290ff13ce1f5435187f5220a440c4f485e509ae18a2881c6810d0a27e4542910517720fec2028b9517520f4c240910309a644261e383a9220f3fdc3b3510586020c0c4a480371165440e5428bb907f61014340868713ee43fc4f387d50d461fd434289f90cee15ac2b286292203178c25249e78d021a1c4fb86770ade15942af85db08b2114c23089e113ce217421b80bf089d43fe12d825d129200d442e50fd8d021a1c4fb868313f60eb44f085af150a10145dc50fb88c202f287cc3ad093943de19a865aa1eb239c03a814e8dfb1a0434289f90d0627ec2b585650bc6179437e50f386761454314865b21e31fcc877c80b101143b6874885d002e43ae09388b2a1d315bc1cf839d00da032a381c76520a206220c1cb4917221c0c0c150e78e0243963cf8762a0ef43944e347038e0641dc1d550cf970a433c5a750d38d061a044fd868513f227a42f290d3204143960c582baa1c71aa437150e18a2a0cec0a450df961e187458350dda12e1fca86dc3a721b315d43ad90d78ffe1eb2868cab1041a2d2a810c681072615941cf814f11ce2c3486890210009434e34090d521a6239a86ac565073e0e4c0a750d38d0215ac1cf83990726034406682b502462c344e380d311654086340856b073e0e64810800913d2049c06a88b2a1a32ad4340839d07262d3c10e820d12dd433e14b8b0ca19b0cac865c0d105192f1e5e3823316d9432623f869580021e3c3e58694a18f0cac09b50c582c204e2861c56f0ad6003c0038410a1831c14356c7ff0d5942fe81b81a4a17b018c0a7506f8e1e41bc1e350bb853e062285cc2670316077a85bc12f00091e0e2ab8783092d42d6046808b110d42ce12f822295e3139424f4aef88ca14fc5778573082613941dd4aa395422a8c1d045e18d0e1782577c5170a320eea452caf115de0e82445c88b01122292858c74f07013f562ba8fd5040142be2e985cca15b077c2bd81e8a157062c0f450a9859622ba817c6a90f551b4e81786d2a14f1a8c3fa50a58aae1b9c40587a28f071e8c40587948e5b14442da8217084e1cb43d48782a147200436950a184ce0d140c58a9995362a641d0509f84ce0d1484ec18b04392bd60bd81250ad60e8239fc14b05461ba43fb873e823f05ec08f4af395e62bd41d0509b8a4a1982441c17702f6220a390c7cb0e4104960bd8124a0b3416438346bd8fd21af284cc4b10956155a84bc80b0dcd1d4e1c087d70fb21d4a84ac67b0cfe16e2849c80b0fa51e363c687d18fd2200a3c2c7d110221e12848c71b0f831ffc3e0508f8d161f042db508da06e0682347c68f0f5f1ebc2ba508b8e161b563e586d4a1131a1c3418681138a27042d789a8a10f0e741c58242a10b15bc2b280050016001c21b50838ade0e7c1ce806d018d41ae83583c4a1031e7c3b7469f8e1e11fc34f8792a0ff011c1188204a0fb4044382507b801a0012831c6870d0a418a83cc69f0e4941de34f8764a0eb1a6439150738d3e1c3a838c70f079241be34f8770a0db1a3c3b483c88d77200435d5027a04e069280fc2c9203e405a835c76f0f3e1c32834c7350d2e419e34a8000a0cb002c00249f58d0e1a142c5858d13e9418e2c5858d14814186259905f8792417623f905b8ed24166400878aa0af0eac82ac75b0d161a2634480008e3f166c2ba46fd893e27a2349c71f030a1a4c37e50538912410a828c69f0e05413e2d18fdca09b1a4c107871f03fd40f6007842f07753fee808871a9fd73fdc3c44baf80023fac0c446cd8ffe1b324f2c2710d0a1a0c1cc8393207a11fc23e84a7090217dc826827b0e621cd434786970e0e1ecc8188ae113ca15dc5de81a303623fec0de8a8b00120ad40cb49e583361a1c340839907160bac5eb84b3175e112c4f2860313ee279c2dfc5bf0ae941363428681057a0b2430c8bd6a07b1a1434186810ad615943c587910d1e1a6c3b4873704f609e415e82c9051e17e45eb857d0aee18645d78bbd094e0f1c1e983d507c22e6481e8a8aa097179c2f2904984f240cc23e50478f3e1e42822d0410ae9410e2ba847d20831ecc81fc7cb0f1d40f6005903b893e0ee24f2c6870d0a1a044fc89f50b82279281cc233040140de2ba870710021eba81ac47f04f640ce3c8879f0e6d40c611c81a4a05f2004398502d836e068a815c2c9200f15d4803827aa053003c00250278e0e1a3c398827aa04b035c58650238d0e1a142b7856b0af210242cc50218ad6159400884a4a03f069480ecfcf0e61406e13b873120331a3c38381a2a02f0b2413d50158f6615d2809c72f20231ffc37c500fa00e15d2806c29904f1402e14d90098aea09e4803c7b3200b1f2c39a5003840e40067eb82029fff18244e14ffd8d0a1a0c15685f89ff72d3c0db8bbc92c31a1c342868112ca25842e1893a8d231a440004ff9857a06927fbc7ff0eb53fd605f80a69fe706947f2cfe50e0d3fc62ba87b50d331a6c34c80009fdf033c0024fed80023fae37c87ff0d113fa61e48fe78ed23f96347868d8d1a00027f1c57507923f863d78fdf90021da27eec5751faa08127edc7e90e3d3f663d8857493031a143418981135e179c4d84fd78aea3f5638f8fd38fd21ec27e8c71d1f9f20043834fcd84662cb27e5c23317753f2634286830d02186413e85f89f8f117412d858b0bb1) (ReplayFast.packedGroup 6 0xc042cc857b02fe08ea388d0fb0af61a040bf868514561a1c2b2839f0726178c0a788ed21f225542cc830104771a043418a2d072615941cf814f11da0cec28a81710ad60e6438a886b0476005484e423b8d0e1a04514846104b61a0c5168677073a0e2c0e487110e261a8435188090d8a1d443ea865b01760e042ec80830476092484447158d0e1a04514825b0d0a28ac33b856f073e0e7406580150066072445d871509ba1a943fc8628a1f31a0487c89cb21f61a0c5168687145215bc1cf839d031606340ee89730196020443550f98d0a1a045158683145a0a3c2f390f90bf22f2287fd0ff16d943e63408683145a1a1c514839d072643e25ebc27107320e2c2bd857716e62f5c87fc2eb21fb0b2409750fb87260e74340868714521a0c5168bb921f316c411189728f6743641d5478f8f5a15d234bc6830d0215d43d986970e6a1e3c13c847d062a18fc87ac64d17852e462458b90a1d321ac84ec01713ed42165e78681073a0e2c1218b73046626a283bc6850d0228ac3418a2d07320e4c2f185e720430aec4e549f98dce202c36d49f7824e22ea4f9c3990726178c15d49e9801a0aea4f3c4dd21e527861cc83930575277e1ce8393000a063c003822693b30e741c9821e8103050410385b100aa020455849c78d0e1a145de8b4f03ba16624b7c62907de1fe44a4c7d90ef1239e0038004813b02744e248b3873a0e640f081e7001200123e9c6870d0a062c2cc44278d521c62097c12f084e060e2b58565093d04be340868713ee1a144fc812f13be161c26d845d0d0627ec33b856b073e0e642f1818312de095c2d883390bb61f4c3ea86a10d4620243fa865b0c52145428485110606239c4f989e1116604c484281268307060c34286830d0e04bc2fc8599073a0e4c0c5821e90bb15ac1cf83991fde048a0c1c5e3084e1204340868713ee1a144fc812f13be161c26d868313f615bc2b28bb90b6216bc4b789e113b210dc024806d00ea217447389e706020bfc4a489c70316060a4ecc6810d0e27dc34189fb0d0a27e409789df0b0e2ee42d789e1085e1a0434389f70d0a27e409789df0b0e1a0c4fd8bb90b6225bc32bc39d0726088a213c6810d0a27e4097868313f627a42f284270772000c00790eb2041109e341868113f61a144fc89e90bca1a1c4fb812f13be161c2b7856507320e4c21389e1086e01248758bc90b6225bc036807510ba239c84e830105fe41dc4a444278b5e0e945ca412f8d021a144fc868713ee1a0c4fd89d913c216bc874856f025e00542b590f5081e161487683a30d021a1c4fb89d913c2116434189fb0b5e144434289f90cee0e641c986570092109c3bf87810d421a943e9880d0bb60dfc12b825b0cb625bc4a485e30bce41da87ad0ed0d021a1c4fb868313f627644f085af025e005434289f9073a0e641fa8bb90b1225242c081e68caf1a044ec89e1025e00542b7839f073a032c32b885ca1db15ac2b2849c93b304bc00a856f0ad6276487683ad20461042876c6810d0e27dc4ec8949025e005434189fb0ad60e7c1cc90f50b6243b44b750f58d061a044fd868513f243a64f485e521d62f22869c0cd000927664ec90d3179243a4875c6850d0617da874c56b0aca43e2869c6810d0a27e434189fb0ad615942f185e513d20eb425249d9825e0054340868713ee1a0c4fd856f0ad615942d8910512de43a442e89d9086e104402480750b0a239c84e89e921a644044f350d3825e0054340868513f215ac1cf839909ba43aa4f3c6830d0227ec19d851502ea1a144fc867713cd4276341868113f60cec28a81750d0a27e433b85e509ae279e314910b0fe52766340868713ee1a0c4fd85b112de441409780150d0a27e433b856b0aca0e7c1cc839307460eb44f485e509ae14344ec85850c521fcc3508795092e049c45980d521e92766341868113f60eb44f4868513f2179434389f7025e00542d8896f073a0e640f4818b0bfe2ef42e98bce825f1a0434289f90d0e27dc34189fb0ade15ac1ce839913ce16142c48949025e2a1420881e90b6216bc4b789e103160eb44e385ff0bce2a2a097c6810d0e27dc34289f913ce16244a4868313f643fc01b8035116621740b98461025e278428885af0cae012405e86c30dfb1a843bf84248caf1a0434389f70d0627ec2d78ab100ae2762097c6810d0e27dc34289f913ce16244a4803510ba00dc459802f21fe15bc2b2812f086e0eb432b86fd12de01544ecd0d511cd1bf6340868713ee1a144fc858912921a0c1ce8393044e434c0c585fe8caf1a0c34089fb0d0a27e44f485e50d0e27dc1ce839315622ad42d885ff213a25ba097c6810d0e27dc23081730d0627ec33b8049017a1b0c35086e7101243ec473807512de0014068812f0b620ce437e8b8113b20c7c32b50fb8d061a0487089fa93cf1a0434389f70d0627ec2b7856513ce16c42d7896f13c2441488190fd086e0124036807510ba239c0ba825d0a2a0cec87d86c322171a843738148a20b1a0434289f90ad60e7c1cc8303220a43aa881c6810d0a27e44f4868313f6179488185f71515440e340868513f227a426b868313f6179433b86290ff21a9438a87f50d461b1434389f713ce16bc4f085b112de15bc2b2839d072643fc87d8437044e10140bf8bbd039217fc0c58948a1f70124036885d02ea43ea4f3c6810d0a)) (q (ReplayFast.packedGroup 6 0x8ec842908781a20ad2842c6870d0215ac2af839907163ff4174812f01d2290c262857d098d08ee34386850d061a044e785f90d061a043438a4f0d0a29342f3823aa0ef1a043438fcb000a1a0c5278685149a40844e785e720ee08ee068823aa0ef3f2c0029021204b1a1434185f8a04703a4521502187320e4c06882b29f9b03940974fcb8ffa15bc2b5839d07320034003800f03be2f5e2d390c30af210225d4c4a5057604b651e812d139d2e168438b190d021a1c7e689c096e705cc08c80bd0dba1fdc36247fd945603345b947478ffa0b54354874696e729640024b4b846e2dc252cc56b073e0e64003812694a70334515c39f073215ac0914a2982e214c48528148944f3f2c5b34a2596c608cc5d5472b8b161caa507c3bf148527f64d389b3077e26ea4fbc33b02951d8e2f390f684772e145b9839907162cbc174823a8e7f1a1c340873f0b0e1d8a39fc6870d021cfc50f49d9873a0e6485546a58d4a1b1a4e5c8110ddd26a608c89f902952556308873112a720043f3491f88f640cc13b48ed96522e041cc838b05da2f2c45dc2cb025d1c565d484b317950a8634386830d020a8438a8a4e901b2e045e58399071643fa3b1c58d12c51cfe2c489528e57006c5414729918a181c46047278d0a1a0c3408a510c0e291a38ac5b312f90a8634386810541169e34386850b321a0452688c312c6287c2c6801d15050a862d785b512f1054e3038b32825b179c8124081825a1a043438a290d0628b404085b113b225ca040c081170204b45a5868102a6272c14b8b0882a70e641c982b2810304b45a5815301021a1434182a120ee2f242fc85f7051e12042d381b10d862e54388c405076d1b0e1d5869ba1ce061a2d3c081054204b483b8bc90d0a1a0c2fb86870ad615942cc840509390a860a98fef150a1a041ce839907260e2c5948af51176043c584423b858e04ba0a9c081025a1a043418a2d0d0e28a43428565073e0e741c981530476089c4b985b115622a140a788ed00aa21ac01380290b3108ee0a980810b0a04b4342868114561a0c5168687145219dc2b5839f073201240039077150a294c09385b1117625cc26e830300ca18a443587fd04ba118405e86a90d95054e0408585025a1a143408a2b0d0628b43438a290cee15ac1cf8399072600541e0812711761374181815310d60194031897311da16c458490f301a6178c81041538d0a1a04515839f073200542b583c1024e22ec18184dd001e012404082a10b0a1a0c516868714520974230801902a608ec4b941538cee16c40a985db172a1f541d386a30ec61fd434d86290e02179c0c343c1873a04b43408683145a1a1c5148393044e25cc2d890d085430054340856f0ad60e7c1ce83990542032c87442a183620054040800f2045020609689d9010108ee1c9839d025a087a040c12d0d021a145158683145a1a1c514839d073225cc2d88bb90b0e1624507895503d200d4017886b010223b403d90d4825b1a0409689550d0a28ac3418a2d0d0e28a41ce839907160a847fe823b0af616641e985790aee090c17589a9025e2f1c0ce85a716e22dd45b185c50c0e0f0434bcfe10ae908ee11d82a11ffa0a3c342868114561a1c514812d12aa16243418a2d17722dfc2cf85f709021a5a2a6c5030c950a86340868514561a0c51682a10bca060c51242a18d0a1a045158687145204b44aa8589177a15ec842423b825a08ec0068196825b08ec006804902fe1a043428a2b0d0628b43438a290cee04b450784db08ba161c0a989730316272c1db85e7066a0bfc31487f30d421cf4150831d17ae2ef218ec6850d0615ac2b28217893a17fa0a9c2570b620ce410b85db21261ca2096c23b009205fc3408683145a1a1c5148153002a00d4435817504ba118405e86c30d421ca409689cb031625cc2d88339042d04b63408153006e22ec01a886b0d0a28ac3418a2d0bce04b20a9c6810d0a28ac3418a2d0ad615940a985e30e29054e11d800d009205fc342868114561a0c516856b073e0e640a9886b063a23b403f85150676062c4e582ff0a9a034c4fb454d82e21cfa18ec56f073a0e7c0648083047601240bf86810d0628b43438a290cee15ac1cc806912e6095c2d8833914b22a1410b87270e561aac35286ef101a049c584865b1176043c2a68b2902b2058448f4153847600340558153031601ea0a9c6810ad60e7c1cc89cb13ee04b6342868114560bfc3418a2d066a1a1c514825d02ea08ec006817f0cee0e641c584dd02a6034c47687110d421cf440482a104e204b41c087510d461fd43128601216e00144fe80cd04e60bb4097412d8d021a0c5168677213a247c095812d13fa289c18e85090cb142763408355216e27f2388c6850d0228ac17f8683145a0cd43438a2904ba05d433b874f070242dc00289fd02520d5448f41538d0a1a0451584dd05fe1a0c51683350d0e28a4230825d02ea08ec024817f0cee157c1cf838b05461cf435086c30db61d3c05c81150702020c071815302d6247a11dc39d0726088c340868514561a1c514823b0b0e283c2c48955211221ac3418a2d0aca0e7c1c989730b622ac402a8710a11315bc1cf839d006a032a11dc6810aca0e7c1c9823b21f21c460a788ec84771c44340868514561a0c516856b0aca08ec38ac5e5093e289211dd0fb0d0e1a143408a2b12aa) (ReplayFast.packedGroup 6 0x15ac1cf839901aa03ca07bc6810d0e15bc1ce839f00ca032c439856b0732297c00c80f3824e230a059c6810d0e15bc1ce839f00ca032c43980af0d421dfc3418a4f0a2a43b41d183ad0102015c22d8422816310dc1e040af8d061a043438a4f067605c40328685149a19dc2b7856b0aca0e7c1ce86db0fe602bc4e780b1118613741818117022a005406a80cb147a21cc00b801912c6287c079817f031625e402a80f7082202cc25240f784aa0e8c1d6808108b61cb2079c677073a0e641c982bb03d202ce2f185850c5102c62b5839f0732048c3f980650d021a143438a4d0cee15bc1cf839d0166290c26980f310e6032c0ac80310066258c2cc8301155a02c431340f38d021a143438a4d0166290c07b830101e6258a07bc6810d0e02bc4e780b314861a0434386770fe61a1452684d30ad60e7c1cc8393024e03dc004812b0576178c31440f787321a043428687149a134c33b8393000a217407b82b50bc61892079c39f073215ac09386810d0a1a1c52684d30f461a0c527851502e219dc01b802b143e117c2ab8535125203cc00240b38d021a1c3a78683149e0cec0b88685149a19dc07d80fd125204bc17d835907021a0434380af139e1bc40b880650ade0e7c1ce80b310e6031c041815681670194343868104b209544b1909f12f102be3a786f10db61a0c3408687149e0cec0b880650d0a293433b856f073e0e7417f80ff118608ec2a784d309b6290c50f8a2b01f603f4494812f06b20e040af8083018e21cc05986870d0215ac1cc837904b202bc4b1815f006e24a407d812481671a043438685149a08ec26d8a1f09a6290c2a786db01fe230c17f874f0de21a0c527833b02e2019433b8a9701f603f4494812f06b20e040af82590166258c01b8a5e84771a043438685149a1b6c07f88c305fe1a0c52785e70fe619dc2b5839f073218943148127024604ac07b800482b300c4019873e81631e8c37886830d021a1c527851502e201943428a4d0cee15bc1cf839d0c0e04bc07c89290a6a155c0ac80830162031c43940f78d021a143438a4d01ee03d45218607025d04ae016802b0e7d03fe17f817109ba034c08a40658d061a043438a4f0d0a293402487fd118605cc26e83030256273c11d8af704760194340868701fe24a43fe88c302e642dc12880051412201c09883550d562924377853102b5094634186810d0e293c3428a4d0256273c2f3833500ca19dc85b8005141204c452485090c7e196211dc6870d021ff446180ff1252039c52180e3047615ac2af824d8afe131a095c065025609347fe90210009093609580650d021a1c07f89290ffa230c1268005019e09fc7e68b2e849b1a043438683149e1a14526856b0aca179424f8a3c825b437c586412b847615ec11d812b0ade04b42b5824d0b02103a126c24d025604b403287fd07320e4c1fb8039017e0acc09580650ade157c0ca9083089e105a126c12b025a08ec2b7856b0b02101a10bc173135104b603287fd007e169a095c6810d0e0e641c982b3056a062c2f18979025604b20a9c0cd020904b6340868701fe24a43fe88c3025e039411d8685149a15ac2af85810afe130c521810b02a504ae34186810d0e293c19c806501fe24a411d8685149a1ff4461830309ba05cc33b83990716069c4e0835d049a0e043a886a30fea189430090d305d904063fb86dc80cb1a0434387fd11860e641c9800d001e04ac18e82b30d021a143438a4d0ffa230c006800f0256178c18184dd0cee0e740038399020207a42c286290fea1a8c3a887f10d561d0418e80ff125208ec0cd827100ca04bc072835905a104ae34186810d0e293c3428a4d0ad615941cc8393175103fe340868701fe0344002800f001a1ff44618683149e1a14526856b0aca0e641c98ba9204a03fc7fe85e30d021a143438a4d0ffa230c18184dd0cee0e741cc8003000e04040f485850c521fcc3fa86a10d461b9c3a88065051a1a0434387fd118605cc0248683149e04ac87088f280cb08ec34086850d0e29343fe88c3060605cc3418a4f0cee09f40d38a0913820cc41a9838104a20934439806512f1040600780070ffa15bc2b58bd681ff1a1c3408683149e1a14526839907260e2c080812d05da03fc002800d001e0acc4e785e7063a433a096c6810d0e1ff4461839907260b140029029001a0acc34286830ad6159410b812c858b1a0434386010d0a29343fe88c3060613740b980490d06293c33b812911e604b428a833b0bc6052486e8624820308ec2bf8100825b1a0c3408687149e1a14526856b0aca0e641c982b5093e04b2080c12f0d021a143438a4d0ffa230c3418a4f07320e4c0808005001a001c00782b3139e179c1628b5295ef23cc28a80d313ee27e408a42c581c61a0c3408687149e0e4c08080050732003415989cf066a2c3c0038685149a1ff4461830309ba05cc33b856f073e0e740b080c910e62e1408a8af7157a299c36e82c501661a8c7e5c75107012e163438681020200141c98399001a0acc4e7800f0ffa230c2b5856501ae127451e4b53863a2cbc545810f1619040634086850d0e29342b5855f16a6181c5218101098d2d4e34086870ffa230c2b5855f019a2ccc2639022961f2e1c343868107320e4c00682b316a62c3c14b89ce84773f2c8698fcb0d021a1c3fe88c307320e4c5c2800520ee))) (q (q (ReplayFast.packedGroup 6 0x118428486250c02130c52384b9145a0eb451f80d507822c0a25cc1710a26015c05e86cb0d8e1d643ec87ab0dbe155c25c81168a130194230825d0d061a043428a5109ba05c43fa87fb0fee1ea436286e1017a046402b80d5145a0eb451f44d38d061a043428a5108b6231c26e83f7002a05c42f180650cee15ac2af8b070c5203543fa87fb147e1fdc3d483ad0f4a1b84516811708b2144c0719099092f1314523445b87ee00540b885e30d061a043428a5100ca19dc019803710ea259c12e84610b122e941e086230fea17dc3fb83ad0d8a28b402b80bc87831a0c340856b0abe180425984c3148d0d5e22e858709b625ba19dc6850d060a3c2fc433181a20012128cb91160d050e0ba808b0a7202e436086c710221f6437786eb02ba0dd40a140f78e56288a079c6830d021a14528856b0abe0e641c584c705da291c097860701d62cca057c6570d0215bc2b2839f073a0e4c0a780af019a03cc04080b101ee032c002800b066103ce0798250816302c404040f38d0a1a0c1cc8393067600141d98011056617fa057c657015e03cc0978251024a0cee342868301a217dc1d98004815f0e7c1cc856b02460e4c2b2814f0d0215bc1ce808105422c245948ab1015e0cc419c80cb150a043c413433980160fdc1db433185422c24340856b0aca12745ca848b11de016c4ba42518ade051e2b2843681e715f41cf83990ad6048c1c98565029e195c2f180650d0a1a042af84c701e6095419885b1028e23d412888f086631a14340897b12ee09463038250828f15f42b5855f098e178c32b83930aca0e7c0a78399024603cc12a86850d02051c52280e91651095634186810e4e0944523414789ba0be40b980650d0219dc2b58565028e145419d833101aa196c2c485871012203c35086a70fe61bb431281490c0e25dc51d895f143a015402d849d21120eb443540f380ca1a1434186810cee228444088c5118e230412a83390a2a0bec2d884d301e6196a0a3c5150676196c0a3880f0f521bb2198c30313cd0b161fb803e84ab1a14340872884a303a4599423b8052032a0afc6a90ded03fe3a985da81f701943428681141616244a640f7815e20cc02d884a815f015c02c88d880cb1a1c3408565073e0e4c03280af029e23ca059c3f7007502c61508ab0815f02bc07186830d021a1c527833b0a2a1a14526856b073e0e640588015016628f407b84d702e20c0c06a811913f2051a059c0b10d0e1a0407d8a49015e15ac2b280b320ca1272059c0e30d0e1a042b5839f073203440998123125202cc46140b18d0e1a0407d8a49015e038c1ce839907260e2c57a88c301620344099892901670394092812e81631a1c34080b1016628f2058c6810d0a1a1c526839d07160e4c1cc80af01c62bd4461830309ba15bc1cf8065019621cc3418a4f067614540b886770ad6179406a80b1028e1a8437486db0fe61a8c08c86290f2e00642c28497143e0e8c20840b3800a12043408687073a0e2c1c98399015e038c57a88c30ade0e7c03280cb10e603ec07f8a1f0032297c02b847d07821e24059868b14f61d6c1d540ff8ad615941d8849c81f702bc07186810d0e15ac2af839f071603ec29685310a5628d44948a4302d6112c26240fb89e6050434186810d0e293c07d8a09027a18fc06880fe81f713cc07d815f01a201942b78565083210dc059800482bf0e4c1c5832c82b30bec1ab8380824b0e641c582e90afe0bb207fc6830d021a1c527833b0a2a1a14526867707320e4c27c87990d56201c32c85e30bce0ad44e740fb89e61a0c340864a81ef048c46140f3a1e21892059c6870d02002c1d783b3143e28f407980fa815f02cc03286870d020e741cc83930716089c4bc80af01ee083c54c40f7815e1a04343806507260e74059822701fd02be3408687016602bc35088090d06293c19d85150d0a293433b87630cb627cc4e740b381ee02cc00480af0d421e5434186810d0e293c28a80650d0a29342b78565073a0e4c092843707460eb451e85e509ae125c06a88c3006e04ae1118194824b0204032839d072604ac0928ab0825701943438681073a0e4c02d8158824b088c15040f78166002405786a110121a0c3408687149e0cec28a80650d0a293433b856f0aca287c07b8a3d0bca196c1dc843701020e941508b990bfe062c09540f781660024340868701ee04ac09289cf01a6230c529800482b3088c4bc412b8166002434386810d0a293439f859921a62c92092c0af0d42202434186810d0e293c19d85150cee062c4bc81830bc6196c05786a10dce1a0c3408687149e0cec28a81710426052207bc0f70bc6060a07bc6810d0e1a0c52780af0d421a14526833b0e7a05fc07b89cf024a1f4c0c5873f160d049634186810d0e293c19d80af0d42202428a86770cb605c437389f701ff084c4bc40f78bce0bfc15140b38d0e1a0405786a1016228f437380ff01661a04343839f073215ac09388c301a6273c2b7839d00ca032c4398a1f0b4e03dc0c5805512f103fe34086870ade0e741cf8065019621cc3418a4f0a2a05c42b289f700ae0f0421b83ad143e03ee34086870ade0e741cf8065019621cc2b58399024e299c00c88c281631a04343856f073a0e7c03280cb10e61e543738683149e14540b88685149a15942f284d701e627dc24b8057074602c2079c6870d02) (ReplayFast.packedGroup 6 0xcdc10b80d5013900a601880af00ca1a0c3408677073e15bc2b5839d15ae101c5d2815500521764230845910ea28b412ac42f018d00a60188027177a02bc00a86830d021a14528839907261f5c3ee87d90eb21c6401488c7006e259c18081c902fe03e658382bb053e2742014c6df0ff2295c5d286830d021a1452886770ad6157c18184dd0c4e045c30084bb01c600a2057c0650d061a0412d825d12ce00d443a4031802a009c34186810d0a294403286771446117426d80af118e03e45de8ad7174a2c1c12883ef0ef61ea43ed81550bb23f1c12e8967006221d20aac6830d0215bc2af844102a9094601386830d0215ac2b283a3092a027207cc6810d0602bc46386850d0e16640e9803110ea00b62b7855f073a0e2c01640af815e038c34186810d0a294451184db00ca117400a86870cee05cc18181170dc21b8c3d487590ff61df431483ef074603e42cc81dd02b3009c34186810d0a29442b5856507320e4c15d84a513a217a451f40f98d061a043428a510cee0c0c51184db002a02bc0718173022e019422e86e30eb21df41f687ab0ade157c56b80f90aae10fc0aac44f146d03e603286830d02288c22e80150d0a294426d80e302e60c0c08b86e30eb21df41f783a30cee1b843d487fb0c52009c2b58565091e0272057c6830d02288c00a8027073e157c1c5816b125628ac46380f9177a2b5c0578b2481f31a043418a2b118e288c00a86870d0a16640ee81550d061a043428a510606009c03286770ad615941cc83930576274407c8357161a0e8c06b809c82ab1a043418a2b118e157c1c5839f02d624ac5118015004e271c58a80af158903e634186810abe0e2c1cf816b12560a7c5768abd015f05540b786830d021a1452884db00ca161c22e80270cee15ac2b2855f0606039c52384cb0c02189c3fa87f90ff61fdc3ec87a90f4a1de4370855707de046424983a3013b129451f402d889e09243418681146e01944e285c50d061a0451b89c5011a2b72015c16b02aa24aa013c0af013a009c20286830d0a15ac2b280fc8053132c5234027804e02bc04e857b0b0a178c34186810d0a294403286870cee15bc2af839d07320e4c1c58a230b32117426d81dd0af217e4159802910ba231c01d8303017e18a422782490fea28dc4e287f70b8a094c3ea85d880530e4c057809d0d0e1a142cc81dd0d061a041cf8565073a053c47b8029118e00c443a821d0d061a044be80551562083c54d4029813a1a1434190eb0d02288c00a85e314a2019433b856b0aca0c0c1ab83a30939009e04e8015015e16142f186830d021a1452880650d0e19dc1cf85650726000c0058007063a053c47b81710052288c2cc845d09b600ac01388c710ea0c0c12e86290fea1fdc36280bd00aa277c4be40298d061a041c98565073e001c0a788f702e2002400a80af0b0a178c3428a5100ca19dc1ce802d0052231c43a830309ba097423086290fea1fdc36280bd00aa089c4be409d8d061a142b5856501fa03e404e90d3076243aa07cc0af0af203e207ec49d0bed03e63418681073e0e642b58127118e02bc2af838b098a15dc12a89fb01e715ec178409d8d061a043428a510bc60e7c1cc856b024e231c18180af0b0a19dc26e86290ff61ea437087f50fee1d44343855f073a0e2c51185990aee15e42bd85f903be42e47fe897d05d620344fd82a1145a02742658254813b1a0c34089fb00ca095c3428a51118e137418181730cee0e7c2b7856b0abe0e740718117003221d406580c900d623dc19b84c302b2027408540af8d061a043428a5100ca0e7c2b5856507320e4c057814f01f2049c46380f31446161c5838a830032043c43a8b2500c6434a079c6830d021a14528839f073215ac07c8127118e137418183930aca02bc0a780490bc6019433b856f0822430c1d18005025204c406680d11256292c07986010c4a17dc3f983ad101628b43bf84590a0e108a07cc3930aca0e7c057814f0bc61a0c340868514a2019433b856b0abe0e6400a8007000a42dc0948131019a0344506892b1496048c079835502de14c446386010606137431285f70fe2127440883a30dde0d5c0ad8a2301ce0fdc24b40af8d021a0c3428a5100ca15bc2b580f9015e104412840af81f21a0434188f70d0a2944032856f0ad6159400a833b0606137407e85870b12288c4b38407006a02bc43a804904ba11845b980d5093a28fa07ec0f901f90f06210843714590cee07c86830d021a145288065118e0cec01b89670b1203f219dc6810d0603e43428a5100ca0946511858701fb1a0c340856b0aca12741288a3e81f31a04341833b13a223dc0b885e30d0a29440328677073e15ac1cc83a30782288c22e858709b612e400a835707de0ddc17d83030ee61dec4fd88c710221ea409186ef0ff6038c07e80f90c42291c49584af02b512e603286830d021a145288587073e15bc2b5839d0732049c54188c7003a00644b3887503d22764065818d085e01fa1e0c3a30d021a0c19d89d111ee178c3428a5100ca19dc1cf856f0ad60e641e08127081e231c057830309ba0124007842f145a01fc22c851313b2259c2c486290fe6202c3bf842287831a0c340868514a20f0422dc3010606259c01b88c687830fdc00a85e30d061a043428a5100ca19dc2b5855f08b6231c26e84d30b12259c01a887504ba)) (q (ReplayFast.packedGroup 6 0x129451f803101b203544e888c710ba0ad2018c6830d02009c2b5802b0aca12940358a3e805f1a0c340839f0ade0e741c980cb10ea00bc11186810d0628b44be8059016100be2b78147005700ac01386830d021a14528839f0ade15ac2b2839d07320e4c005800f0022053c06582bb024e23dc43a89d1118e034c5868a670bd2006451f83b1144500ae0158004805b41bc0d1402b8056009c34186810d0a29441cc8393161a00b451f85e9013900ae0158031080a01a2015c0290106009c34186810d0a2944032856f0ad60e641c9802b005a28fc26b80330b0e16245118967081e00d40178037002a02bc0028875118e05d423080bb06061b1c3ec86df0232035c04ed08713a100ce58386810d0600b451f8027091a2ef2016c027030500ae015802d0063009c2b58565207500ae0058011005500b634186810d0a294403283f700560044016858912ce00cc00280270d061a041cf856b0aca0e641c980cd024603dc15a849f0062231a019c0d107ee00ac0088004805b0fdc01580111506009c5de86830d020e7c2b5839907262c1c09388c7021e2c947f782b516fe0a6c4e8402b8d061a043428a5100ca0e741cc81e912ce162404e4029805600a4016803307f60fd405ec0270d061a041cf856b0aca0e641c982bb024e056425289d1118e02f45864033805a00ac01480270d061a043428a5100ca15ac2b2839d07320e4c15d809d13a216244b381e903c20fdc01b8033094a231c05ec0d7147d00b601586830d021a1452880651446161c016809d804e2ef45a486830d020e641c980f8805b15e4014402b82fe00a401386830d021a145288065073e15bc2b58565073a00ac43a80c9001200b45118587138e40ec04e402d804e1a0c340868514a201941fb83fb006a02744b38589177900ae01480270d061a043428a5100ca0e7c2b58565072600b4004802b029e23dc05e83f707f6129404e8a3f177a2c3455a80d90b1201544e88967031625f205ec39f005a0024055856b073200ec869812280570054032846104ba05d401483bd0d061a043428a51009202f436586c70eb21f643d5877d0dbe00ac511858709b60fb2015c0150052009c34186810d0a29440328677073e15ac2b2855f07160fdc1fd84a5147e135c035809d15c22ef45cc85890922259c2ab8037118e434c181802b022d02763418681004e15ac2b284a5147e1234035cb0d09122bfa016c029004e1a0c340839f0ad615941cc8127118e00b4024800d00d6288c04e8a67161a005c4b380f707ea129457f8489147d03de01386830d021a14528839d073204b42bf81e6813b1a0c340804900d601a4511406b8d021a0c1cf83990ad6049c46380270d0a29440328019013a2a2c1288a66805b1a04341839f073215ac09388c702fe00a401380650aca0e4c0a7815511ee03540698a3f13a21294016805500ae25f4516818b075a259c2bc80f6805b0e8c34186810d0a294403283990716297c04e80171446259c1d690a1016100a63418681073e15bc2b5839d0052032443a806b005a103a035c06b0d021a0c2b7839d073e00a406488750d0a29440328a230b0e072456b8a83015a2ab20e4c6810d0615bc1ce839f0052032443a802d8af600b20aaca9314ce02b455e406f885e01e2035c6830d0201ac47b80490ade0e741cf8029019221d43428a5100ca15ac1cc8127118e01bc1d1809d1446103c0aa80170b2e259a0aac02914c629fc0aa8a88813b1374230825d02ea161c00c80bd07de1b2c3ac877c80df1a04341839f073215ac09388c7004e15bc2b28409094a288c51f801901aa299a035c6830d0201ac002800f00e201bc150897c80d7000c01386830d0215ac2b2855f21a604c424f84c5149628fc23a8a4680d3009c3418681073e15ac2b283990726049c463800501a22bc415a8031947e035c4e840298d061a043428a5100ca0e7c2b5855f0716005401485870b12288c4b380af006e00d4463887502e60c0c26e8461006202f436387d90dbe045c071816b1256039c24b40318d021a0c032868514a200a42c38a230b12259c01a88750062073401640318092019434086830d0a29440148587144616244b38037118e16141ce839903c200c4019c0270d061a043428a510afe04b2018c0270d061a041cf856507320e4c0a782bb11ee034c4e840298d061a043428a510062116c01880af0052101412b86810d0600cc43a8175002a01a43d486c9017602f404e87dd0eb21c643eb87d90ff21a14528867700d6259c01b81dd118e13740ac8628813b012403286830d0219dc2b785650bb2176c0aa83c1171901ae02486830d0215bc2b2839d072607240bf8437044e28b402c897c80d31a04341803310ea00c401480af002a1a145288717005a066c0e989670602071a019c031005210140578015004e1a0c340868514a20e7c2b7839d018e00d4019804912ce231c180817309ba01ac04e8a3f054225f403488f701aa085c08c83330dc227443d489e10e2e05fc0e442a18d021a0c516802700ca16cc5e48b9504a22c2204ec0270ad61594252406b8d061a043428a5109ba0124013856b0aca01b4035897d11ee0cdc04e821781aa143c10b4257802a009c34186810d0a2944032839f0ade15ac2b2839d0aaa1544230845910ea28b40638035006601b4035804912ce231c4be88f70602) (q (ReplayFast.packedGroup 6 0x694560870d096a125a09ac57715ae1a14340856b0abe186425384c50d3e123c0d0412f873a0e2c121802701a20e7c2b7856b0abe0e6409782f1026a058405180050986129408341358d0215ac2af8ae915ba2b245728ad30466199426184b3137504be1ce838b0486009c06886870d061a042b5855f051a085c11580fb099604bc09a80bb17662ccc25a89bb136a26e42e0863b20bd04d62d2831d144a051c1198b1909763f8a097c55f0ad6132c34386830cee296c5d58b7117a22cb405d84bb059e08bc09789ed13de199c31d89eb026a245423f815d0f161bd440087a90ed21c1c3ed83c71f8e068a07dc0d101f508ae2b5855f15ba2b24572823309b9085e068856b0abe2ba42118bdb0176132c07dc16108ba028a013c39f0ade15ac2af839d07320e2c01385810afa090c17580fb042e112c20d841706ae02a40538133098e08ea10bc38b07320bac56e8ac915ca2b3433290fc81f715f42c0856b0abe2ba42118bdb089602ec1ab84c6804f0e4c1c5832d0d020e64013857f042e03ec0d682ed08162b745728acd09ae199418f899c81f70e4c1c5832d004e085c2bf857b0ad6157c1fa85190456130c28983c10a2a06a429a866501f6116418f84b316f914d62b5855f09861a1c3428bb3170e2ccc18f84b5140a252c2c48a028a2b15ac2af84c3017614545d98b33096a264a115c39d0716091c1158ae48a330e4c1c5832d004e085c1fa857f0af61a1c2b5855f09ae130c28983c10a3219942e18bb3170e2ccc18f84b5140514662bf80650ba623b21e0c3c11781135e2b7855f089e2b3418f84d687eb15fc2b5855f15ba0fd42618512842f15fc1cc838b15d22f545c48217035a102c17642178afe15ac2af84c30af62f0c2898301042d144e066816102191166342868100ca29142c4895e842f2f6c5db86870ad6157c2658b3509760b2c4f6402787260e2c19686870d0215bc2af839d0486116410b8027024a102c564844f159a08cc18f899d132e17044c8402787260e2c196839d0486116410b80270aee060c34386850d0215ac2af86190a2614544cc89970b1224bc26280cd116514563438683063e146431e8515137d146603285158ba62e02289c6810d0a009c30c839307160cb41ce824308b215ac2af82331592102c26241838d0a1a0c3408b7f16ce289c18f899d1336266431d904b13c9009e1c9838b065a0e74121821708b20e642c182eb0b0a009c1158b87063e060c229422b8ad6157c26e402787160e64175839d04860e4c196831d046619945648b59004e04bc18f82cb04562c642098509819a058409f421788b20e7c2b2839315d22ddc2118b890a12085c2bb8bc30d0e0c044c582c708162cd2284c56b0abe0e641c582eb17b6137626180ba88b32b7422c8bd4842f0494066821688b31694205845887eb2f442b5855f09960fd226dc9b7126a16244da44d7828e1a1c34089ff0b862802040c57d0d0a1a042b5855f0c320204146423b800a0f44033823a89a71c94322874b1009020606784c4804f019401380810b5e2f1a0c1c38b07320bac34386830d0226744cd8997130a18ec4ca8413131e16bc0c1422b87160e64175868108a60c741158b710cca051c50044538d0e1a143408991133a26644cb89850c0a17045e8422b87160e6417586870cee0c74119822b17060b2409789d713a6199c22985d90f0a110a25cc4b3095f411423f44a594b2009406544938d0e1a1424989f513b616244ee44978f3e1e4423f44938d0e1a144a289470b0e2502248d0370345123e0db81bd158a298c23ac0091fdd074e068839f0aca0e4c0e9445d800a0e7c2b58399020a0094093440b82c2102c051445b8d0a1a0439f896488b32dc45968b83063e10fe163900688472f541198b76881b19942e7440b819a15941c98005026e018c01940bb8d0a1a0405d43fb8d0625748318a1a87eb2eac5968b8309760c7c16589d487832eec5928b7f0cca22ea1bfca330b8628ba05dc0bb06fe1814301898886ff1a0434280bb025e181c4dd435782c202a219dc8010f8d0c765e8823316e90c0e83881a48603174c5e64257815204d412b42a18b0e256a12bc39f0aca0e641c9838b051a0bc40b0800503a60292128c7b70ae9089e3048644842f0584051800503a742f409b41c98ade15ac2039065081d060e5b68bcb05922e020acc2071772084c1078aad169200340ca4155801e0eda0a3c5c70b8a0192096c84f10d2025441e41178aea3f841e240f9933e284c2e18a1081ef09a406340bd8a8219d205dc98d1ffe26da058c7070f8e1f9c0cf85cb0b121832057c2c9063e069404ecfd103fd01ae2058569081901a60ae86ef10221b0437280b906fe052201bc46b0a3215ca019c179029d00c61348222805f002c388402b8722159c1cf86470cbd00a614c829f1c25009e01780330052020c341868100ca009c00a80bf000a21d4018817504ba118405d88f70d8242dc0948131102228344958a4b0dde0d54298815c804f009c1cc83930d021a0c2b5802b0aca129451f868514a200dc2f489d1056a00cc19840378d021a0c1cf83990ad6049c463802700662a2c586810f21a62cba019c02b000e003405e402f8056009c3418681073a0e4c0178033001208740ac897d169e083455a40338d061a0486a88f7006300ac01386830d0215ac2b283990726) (ReplayFast.packedGroup 6 0x15bc2278687135a174c38a40fb873a02041c580270106091c2b5855f0afe130c2b7844f0d061a0411d841b09e6049432680fb0356432c0978147088202ec5d9412f8d0a1a045e88bd517060c7c81a8a070c0a281207dc55f0ade009c0418081089e15ac2bf84c3073a0e2c123823b0d06105c2bd837f0d0a102c07d8147080e0eb45e885f7029d049601380810abe020c2b5857f09860e741c58247048204940d5812e824b157c2b780270106113c11d84170af60dfc07d8125000a0a0c0d7423b8afe15ec34386850d0228bc5198a3104762f445dd86050b12278c0d589568393214c045890e81eb15bc2b5840f0392049407a803886ff2e942208bba85430a845e841258ade15ac1d7840681031a0c3408081024a09043264125804e0dfc252808307160e741248081024a15dc1c9832d019a072445982171776060c5e142178d0a085a1bfc081004e020c34286810cee15bc2b5855f073a0e641c584c305d6160c22782490b0a129405d8bb316ea2e1c5e884411356261c4d989af095212b415f82c30926189c31c87f50cd21fdc40942418d061a041c9838b0a9a0cb20accba509662f02040c0270ad6157c1208577094a0dfc2538617098a020422c831502b20efc5b1844116e10efe2af856f004e020c227841b09e60efc5d2869f034206f40db8a7f08ea2d121dfc02708822eec34f81a1037a06dc54484751699056601384a501060e2c1ce82490abe15bc22786870d0a26b44d789330b122eec2d1815886ff009c12084a501060e2c1ce82490abe15bc22785770d0a1a0c340839f0c320af4171816b006a11740d2870f0e0e1d2c40087b70e3a11dc32683bf06fe2eac2d18574877f1a1c34286830d0226b44d989af1362264431e8bb71786161c1df4477804e15dc2af856f0106113c1cf838b0d021a1430c82e302d600d418a8fc904fa0cac23b898106fe2eac2d1907e86ff11041bf447797b2169483f445d88ba2d8a01ac0830d0e1a14340839f0ade0e744d589b5137626dc48685c101162eec428840b0b0e032401a89a08483009c04186830d0215bc2af839d071611dc5d98b750482113c5e884410352124e3418027046226c434089b30b462f6c31e822f9fae41fa10bc217045e24ec2c3893088ef15ac2af84c3004e020c1ce838b0482129405d82bd08ee0a8424990310e1e1d2c3db871f0e2911de05d82bd0abe15bc0138083089e1a1c34286830d0226ac4da89bb137226dc2e08b71034a1c343cf841b0f2213cc23b84810bca17dc5e744a584622d2a24bc1bd1261124e2598b6288b30e741cc81e108ea079a07dc68501f61162247c3c908b73f7c38e42a189662eaa07dc68501f6418c150445981f628642c48950884706241fdc57521ae1be21fac59b20290f0618e876a877f41ac0d2437f896a2cb218ec7e90f910c063ff86f903090aee7e7875c84af11fc820871e824b1a14340856b0abe049210bc6870d0a085a09ac257026a2eca12bc4b304ad08ee343868106fe26aa0d4c32b0c99049609284c50c31053e2b58565093e1a145dd8bab16162f3c259848d0c3a28e209ac4b7164103ee3438134816312d47f440278d021a0c2a6856b0abe009c06880b10af616042bf80fb057a06b417081ab099607240a785a5035208ec18e83bf0c7619941e083fa84af12d4599423b8abe15ac2658681174a2f045928665097601944dd86110b8a1fb4115d081079106a62af856b09962eac5dd8bd1077e12cc11d414f8abe15ac265868717aa2edc5e18bdb166a12ec180813592b2418c50b40fb816215fc2c0857b004e0344146831501f60724002812f035204d4289822b0b4a095c0a784f305760c7618e83bf0cca0f0659984b517650efe342868100ca1cfc22d858b14410c7634384590cca2ecc23f878b10021da41e483c70b82418c4ac42bb974a2f04592866509760aea0a7c39f0aca0e4c20d8419014204e4038814e857719143c6847e84af1a145d58bbb17a2124c25984590c0a256c8318a18845715fc2c0857b0d0e1a145ea8bb717862f6c24984b308b20c043028a40826b15ac2af84c2825f034400282890d0a1a0c2b58565073a0e641c981af031a42b4005849d0bee0aea07dc0b10afe1604340856f0ad6157c1ce838b15d22b741238ae5089e2b4c33284c3096602ec0a38a328163009c1ce838b048603ec2bc857d026a2ba456e8ad715922b942d2812f0466199415e868f016104d62be80d10896095c20d412f8afa15e4342868115ba2b5c5648ae50466199405d806513860f342c389a681f70e741c58243004e03440978577026a22cc0e480fb057a0b8c30b83c10456169418e83f5077e42fc5b143bf88161a1c340845d084610e41df89fd0b82268a22ec4b51631108e0d2870d0e1e1e7c3a5876f0f9e0f142e685870b162582205c6870d0a136a1fac5a50d0e1a0c3408ba5164a12d44dd89b51372170431e8158863b15dc5d5831d17750f062bb81c91166289c51284230b4a0c741198147163212d41e4845907f61da431d88010f1611fa18ec577039222cc59684b508b208ee1fd863b095d03ee1ce838b04861a14340856b0abe186407d84c4845f16242c589a482b32e941e4876910021c740ac81fe84571a1c3428bd508462f0c1808217937a24e42c689a2826b15bc2af8add1592113c5698233083613cc09a82bd05c6))))) (q (q (q (ReplayFast.packedGroup 6 0xe14177472187aa0e9a38fc2cb200d1c760de81a28e330fbc4a4845c8e2b1f043c74713a0221b82388cff7074d1c3e82a83a68e0f0a3c13b46f988ce0f3a37bc6530b711bd62e985928ddf04e40bc814d0ae51bb6246847a8dd30b2c36246e7859e03c2371c00b07ee0ee2370c1b503091b7e11b82008dbb08dc7ea46db80160ee236cc2cf03491b5e2cb83808da700d42f246238c461fb2368c23103491b3e34b83c68d9713cc23f46c9862a1422363c29903111b1614c82768d830f4c24083b88d7f06d484646b9862a0af414646b78462080235ac20f03111ace05f803c8d630f841e346af83620652355c61d0bdd1aa631184748d4f254c82386348d470edc1dd83d309020f1c350d05b08f51a7e087869d81de1b5483346938d321cdc13b468f8ca616f2345c161014514a619185288d0f0abc0e581968d0b11744a483ec8d0709dc06b847a8a530ca41d0434f8a520d3c019468181a23d2a33bc36b02d519d610786688ce70f4c1e34671890219be14785fa8cdb0f5c1e3466983860612333c6910d123f6c80882030312179e18a85e68cc3411c380465f8aae1c8a322c2970c891976246829b123d196e34982008cb3122c3034657815a1a4426d805e8c8b09dc31fd013031118f613c8203051e081c0cc463b8c3a183e3d789530c1d18de19f82228c6b0c542f2462980220eea313c32b0c4b03441454623a08e11ea310c0110331185e34686099fbe0f1a303c47b0c0b3fac1d5460384ee1b4c07745e7851e0a2a2f2c61108fe198c27986508bbf09cc0c4406982e201a20a1c455028517762858a288bb742d444542c580160b122ecc67d0c5116fe33e8626829305c40a4414582e205120a5c171029516ce33c8668817305d405c411982e6046208ac173022916be33d86588b4f1ea43bd45978f521bd2000c74b000116263a587388b0f1d2c36c45758e961b422b7c74b0d7115ae3a586b28acb1e7c36b455f8f3e1b3a2abc79f0d6d15563cf86b08aa31f643c0454f8fee1dda2a6c7f70e8514d6405879a8a3320443cc43058f960c1228ac7cb0fc113763f487c289b71fa435a44d790021eea252c8010d5d124e3ff87de88ef1ffc3dc44758f6a15d222ec7a70aad11663d2855688a71e8c2ab440f8f42155a1c0c75507010c163a4830480031a74000415b82de056a0aec16f02b9055e0b78156817b1a0405e40f782fa03da037c00f00dd103600883b888170cfc85944078d06426a065c17d019503160be80c4819305f406440c782fa031a0b5c17702d50f3e34385de879b1a1c2ee43bf8cfe3f1a093c17b024d04860bd8120824705ec091439f8d0619821cec6850c6d0e66340867487271a1431a438b8d0219ca1bfc6810ce10a86340866e84ab1a04336424b8d06197a122c6830cb909060e383810ea21fdc389423b84f6072410142278702155c8178756842f15d418087ac83a71d341c041c98e421cd20d5c161014906a605f807a830715d480387b50f621e7c3f487911006089c23f41598aea3f4c3e4414f848a0e1c12541478b42103209acfdf0df504be00390d2824b3f7c39841039fce0f1207ac79f0d7d02ee25d83c88103187430740658792183c3b680358f961faa013c02701060e741c580810b0215f41248035094e129403281b101ea02ec5ba8bd101f7168c84640f580ca02042be85810af20e641c582eb08b20bc2032c02701021604252808307160e74124857d073203ec032841b0a0604945ed82eb04822e1c18f845280cb02042bc85810afa009c041838b073a092401a84a501ea03ec03286850d022d9c5ba812f026a040a092c0fb01ea009c0408581094a020c1c5839d049215f42bc856f0aca04940328bc1042e105c068800521860ebc21b412f8d0e1a1449989af0b1226b2032c0fb01ea009c0408581094a00d4253808307160e7412480bb057a40c4387874b0f6e04bc09a85bf00c904d634386850c0617044de412f8d0a1a044d98603135d0496342868116ce2dd45bb8665020701944e18589127903ee07a8027010216042528035094e020c1c5839d049215f42bc86830d0210e41e5821716ce2f0405d85a3057a069438787070e9620043e7871d0b9e41fc332831521e903d601380810b02129401a84a701060e2c1ce82490afa2f445b880bb008e0af47f94035804e020c0408581073a15f42bc856b0abe0e6407a81e103ce00240028103006a03342634035804e1604252808307160e74124857901f600d2081c39f0abe0e2c066816a81f7009c041858107160e741248681094a26ec34289b70d0e26d42be85790d060f2c4d0858717762f04332854d178503d601380810b021294041838b073a09242be85790d061a042b5855f01f60f3c1e684c7042e2d9c5dd8bc101ea106c092864d178619940668183051a001408181d30391049627985a3062a41fc281872517861d2c33288050c8903d62be857917822eec2c0802701060e2c1ce82490d0a1a0c3408399136626bc3328605178603d44c340fb804e020c2c0838b073a09242be85790d061a041cc89bb08162eec5e0866501762f0c07ac1a905d502060138083073e15bc2b5855f073a0e2c040857b0afe113c261824701f6056409a82a1046e04942208417176602ec0d58217080e095407a4125804e02042bf80fb054208dc2bd8159073a0e2c04182470abe) (ReplayFast.packedGroup 6 0x2a841cb817d02f20e6c0bd882d10f6005c46b89a9045226b415e81a703be2a740c6819f1522238438680d710e926b60bd817910f605dc4668003020a238c0728a94935305e40bb88cd02fa26a441649a780060e5c0be817702f20e6c0bd80110016003c5488a5d134e20b4466887b021e005c54a88d7020a077c0d389a9814626bc46d49a78016003c52e838907360e5c1c88011153226a40d881b5134e2a724d4c00b001e2974548801100060e5c0be817707220e6c0bd89a9021e034c54a8105135a0acc42a8911127e077c0d380a312fe26be0448a8e935b000c0078a9500160e8c45889a29353002c0078a5d0022000c2b68561072e05f40bb8179073605ec40e8895111226a40ef88b1152a008c252868d010a2a3c05280a30272069c45680eb116e26ae209899b0989269e007838907360e5c1c880111532066c00189a7038615ec55549a995220e241cd839707222a640bd82b3153e0a5c45449a795220e5c1c8817b112a043c069895d056624fa4d1c003072e05dc0bc839107360e240bd89a30022003c54c81df1522297454e81b511ae225408780d3152a24fc09b8105134b09f415949a38ada0e5c0bc83910ace0e6c1c4817b15462d6c53b800d167a077c57d81b511ae22544a7c0d500a312744a7404d82fa05e40268051105926861f483d514f920fe0b08509019a207e09b851d8a3a00ca266c039007e11c407b4225907e039440f422184420e3c11244c988820f541e2421b899a156c2644155885e055210cc21904360ae24cfc48908f626767f583a89337112c20b4999896a11ea4cbc4670799265628d824a8e230f5c38849938912255a1bfc5410c920dfa4c8c4eb09ce10324b2c37112c914fe00883bb08321eb4272853f0a2e11941d0498f8ba616ea4c6c6550be1262e293803293131d741d445238a4600ca4c3c00903b206524c2c00903b2065a4c0c3e9074d14de00481cd12e90d6e29b835b044d25f6633897b9eae0f5c7a549798a3e0e824bac195068a065a4b7c545071515ae2b5876492cf0f5c1d349658a8a0e624b1c10f0045258623d84810bf50fce21683f307410c1e183833f84ce0cfc15c495f892a0ea24adc17d02f6256a4aeca9d11622a524adc00912b522c60bb817b1161256e0e6803892af255c1d54959808e00024abcfeb08f9254625a905e929b0cb409b4713836a068438987049297119c132c2650bc11ef684087bc929303c41e489478b0e1dc241ec5a51079251616387ca8f77167c3dd4943869a092a4a0c4ef0626049a49ec4ef024524ee4fc81148cbf084c3a0865f0f751dee03f807904d20322013c0270ef51bbe01386ee8a53009c2944037804e00da2b9c02715dd0e8601385728573009c1d042b785720e3415b493589660f0a499c44b1263140c20d492fa0aa0ea2495c4f30872106a494c41d123310e420b491580861a62487c6af03fd243618f85a51fb923f6221878782ba057c3c348f7a08e1f8a330c1890cc211f247ad07903fd23ce18f90088d371a6c1d448f188720f12477c5930d5e16ea476c42f005d23660d8819691a3112c20d48c78f5e135c37a487d91a2039443e46eb817e00ea352c6a50dd523160de81a09187083c0c2489391fa250c073889291770f4c1e248b39fda1b8204cc6bb013122c617081048353001c0d4415982b2051a450c48907511f663ec881091174054802827690eb43941d448738b160612435c047013121a626e85ba90bb12dc257485381ea1c02428c21f00f9213e7fb83aa909710bc20b483d863e401a419c2cb0c1d202600488089027129c23f48118cca182a38ac7150b79203e249878e901b0b24181480b836e0682404c1cd0329201e83a87ba90070e9c7fb871a900306dc0c2907d03411ffe0d087bfa0e61efa3fec2bd051e0a223acc1b10eb11fee35083c88ff312cc23f411787aa045a3fbc5a30f751fd684083c489a7134c10247f389121aa23f5c23903411fa686c83a88fcf08cc0d0418f8006063c14547e1826e018c05147df846642fa3edc23303491f6601a90148faf22c407389188caf010c32b47d5830a1f4e80c86fa8f973f940d147c98ad61dc23e3c0450d311f0e1198fd48f7701141004217841a085a3dcc3d50e211ede88383c48e230f1438887668f6b0f5486d47b186160e4a3d6c011076d1eae1a582228f53174c38a85ba8f4f2b3c56885728f4b02a405287a384c6032a0c8c27f03211e8625983c88f3f049413b479b964a2c8c1d0423f82ca08fc054469f896e1a7a3ccc1050f2f138c0934795896e11ea3c8c2c903451e1616781a28d5f081c357478188720f223bfc38f072a0ad23bec2cb04f51dee1a2825f07411c9e328864d0a361c9a3bcc2c9033d1dde24485f08edf0b2413b47698402081c0ca81b103411d8e2448e0a8393065c0ca828f040e09dc0e482008eb713a40914759851e065a3abc2c90eab068c383c1b10e0d1d4e01a870a8e0f1c1c0cb4751820a138c261474f9b2e0f5c5ff46e7896e1b9a3a6c4b3078d1d2e25383d08e930ab414441db83b60abe15781968e8711bc07b47418426017a39fc41d07751cf630d85f68e73129c1e44735a0f21f3a36dc4050db50db67f68184817b193c326836d01791cb6328864b06860e7a395c007007d1ca616586448e4f0d241cf4725874e439c0c242f38406072413c42ef85e6)) (q (ReplayFast.packedGroup 6 0x1bcc84b810102960df408a419f8c2a0dfa0a2c37506ee24ec0a54051872e01441c8838907360034452800714ca021c4d38afb028a06d457981c30af62c120abc53b06be05720a2c17d02ee20ec0bd881d01ca21641c8839707360e244528845028a077c0d380a3109a023c55d40b582fa05dc41d817b103a041c43280e715d5021e001817702f204e4028800702ae299405a801707220e5c006839b071222944d38afb000605dc0cf88ff03be05142b6856102fa05dc0bd8087034e04144898aeb01d2246c0238abb13560292043c17d02ee028c48580871575067e57d8391072e0e6c1c488a502fa05dc0bc8145010a2aec052819f0e4a081c209807c833f05f40bc839107361074428414582fa05e4344870f202210743a28184816b055c0bd817910f6269c028856d0ace127445a850f028a425c57d8483000605dc09b8315027213cc4448a55000e29940b68503162216940cf8089010a02d4269853b08a5067e0bb81790006055c09c8503026e05ec444856102fa0e2455d80a505a20e2c265415780a200344d380030ada15840be81770ae2159c0bd81571112089404286a504ea1e9c0cf80a5163a112c5c584c5096a22da352c17b02ae269c4db40b982921a9405c42d182f605dc44483890dca272c0ae853b117219244b7422582ee05e40018137000600340038224849b09f40824225844a05ec0bc887b033e093406c892e849b0e5c1c8839b02f622a4159827d049a2c4c53490ad072e0e441cd838902f622540e181b50f3615ec58b424d82f622b40bb888901d622dc34486ad20220b4442a8a6b049a2ce40de82cf168e15dc5a848558d1240440be81790e1e062420e8745840e01f2168c023030e29aa126c56d0ac20932112ca77167a1a243568023036a070c5ad857b171d067e0bd817910f60e5c0bb8391020a26cc45a80d9134a22a20c6c1771361055e0288007001a269c001818d02ae29dc0878017163a067c16888b1044a0a5c5bc42d18ada0e5c0bc85670736077c4a788d6844b05ec0bb8105057a22c43498b78833f000c0bd817702ae269c028800714ee043c58e8105002e00340c6856d0ac20e5c0be83910ae2159c4d188b116f20acc14b8911127e02140d380a30f4d055e028817d02f2000c0068007031a067c06980d507521d948288189040e01f40ab801702fa05dc0bc895914c202942098138833f000c028800d000e055c00b818d134e067c112856d02f2159c13a827d11c2035c24e88ea84eb05dc0bc8136833f0e5c0bc8391033e29ca112c17902ee23340bd810511c603945344157831a0e5c0bb817907220e6c0bd89bd1386233446b81df033608940d3810511c6039417c835904ea0acc13882d10d121d142cb808502ad09d60bc88e1052e0a2458d422582f205dc466818d072e05f41c880a311b60224530810f157e22c4565819f85660a5c470418d872e05f40bb8179073605ec535810f002e2c4c082818d119a235c0ef81a70146067c46d418d82f605dc535810f1626041400b839702fa0e6c069818d127e24440ef81a7014625fc0cfc089158506360bd8177020a0e5c0bc8391056609f409b4051934e0e5c0be817702f20e441cd83891542228c028883b119a270447f8a9101a626f4488818d15310146001817702f2262454888a3134e2a840be817900a220b442f822501aa034c42c885504fa2a7c13a88750e6d014654888a3134e2a841cb839107360e244da89c112b62a7402889ad135e0af452e819f00121c144e18a9892b7228c4e08a91134e2a841cb817d07220e6c1c4817b12ba29744ad8041153226f44d481a7135925760cd8a911372228c001817702f626bc0878225152a25740838737094e26ea4e2d06904f526e6451817d02f205ec3b69005138a06c44e08041105a297402882251372066c548895d8006043c13a895d153d27163b690050ece228c4d38aa100060e5c1c8839b07122a444e18a99001229744d7810f044a26e454a8275153e22c402849c39fee40441d480d7030d09d60698274938305f40bd81b1002e010452e48a382fa05dc0bc817b103a21ec4448051044a26d445681ad114526fe21c80a49373000c0bb817913130c5409b44cb86be22e2112c051000615b42b0817d02ee05ec15e8105152a26240d8804114ba15fc2c08ab709962a9c25d8225002e22da4c4c00302f605dc15e8105152a26e402889a7154226fc0e6818d14ba2a4408780231152129406c8988937f000c0bd8177057a041454a89a715420e5c0be839107360e2454c8a91137a207444480eb136622d406c81870df61c047ef89bb8d3202144dd8a8e937b0354069869a937705f40bb80a508720f0c2258aa6937305dc0bd88ff01ca2252028c051152126d60be817713690146028817b134e2a844dbc9b3091622d24d9c56d0ace12724d8c179027101464d8817d02f6010452e89a70ada159c06a89b3002e01424d9c56d02fa159c24e886293632a74001839702ee0e6c0bd8a9113620af40828a95058e0b3c54f8ab7051206342bb81e0936306c40be817702f626c440e8889136626d6114808901462a3a4d9c9a715420e5c1c8839b071226cc52e80091532067c386870521ca40441d480d9030d26ce01190c1033d26c60d889a7154215b41cb83910ace0e6c1c480d501a61a6c54c818d093a27224d7c015134e) (ReplayFast.packedGroup 6 0x5e40be807692270f5448945d18ba21662474c99907ae26723f2c5a50f1d17c632a85f111d21f924adc3d50fd1255e3c790110d69253e819847a92870f5c34d47038e060eaa49fc5a304a11c3e1eb870e927b1a5c3364431885610c249dd0e508f124be13b892781d2037a492d06904f1246e2cd8474922324446b182971b411be637c859892270f5c602491185320a7c6ac490ba1ca411c47fc3ab0e2e11f2475cff710c923a682886b491c70b8442c48e181a20a2246dc233101522ee2d188ba91af16fc2f648cd87ae0ea2463c4b30d5122fe0da81a29177167c6e248b98b46362242dc4f310b522de28b851f083122d60fc86d89163420482388ad879222ae21c86cb083522a61ea83a9220e1d32452c3d50dff1edc1d445b587ae44222d6c5ad211916a60db85a90b5a07b40fc836c8b5b09447f8905103d606122d4c1b71016423438687050d3240440f981848947416423d44a18946158c250450f8b6a16a41d587650ec2414428a850f031116a62d685a903121bfc2f845b5a02a09443d9851520a217c42da8188914712d435646ff8a2a1bfa2e0c31f0b812256834900c886310c41d048898b4a167c6e5485f882e106c20e84f312ad1f6682187b30e2f13cc38b42b38b360aca0bac5a10fb103fe0ba80fe8cbf011432f47418b36231a057c5a5015d0fce28f885e87e30fc41f9453f8a7e105a375c0450e81079600386ea83c707941ca81e28f77084c3dd4649819e192212ec36704b901d61a5807490f70c4c49e48758a4a250a433c4890d431d3425986a090cb0fa41d44863800a00ec06688618622048a42fc49d0ad210da42dc3ab0e2f107420c434d869a148412545a78b4e1c5a42cc0cf0511215e24690428c930b8c144454188520edc232841684bb19242a0838a81ff097423080fe8dfb1bf422946a389661a8a3e1c5a30f8521567ec8fdb0d6d21463328610909b05dc0bc813a908b146427c483b82fa05dc3cd482d83ba065240ec33b0b95203625987fa8f4f12cc406479b8452028a2b9c42f001e212c20c8573076d1e3625986ec8e8b03641d5472b8d2a11f237dc20d03091ade02386b68dcb05cc0b784b501d91ab61ea86ce8d4b13a40934661846e168c2e6465d818e1cac064407580ea262a31fc2690195185624c849b0741170610781448b5742ec14f84750a1f16ac2f844d98832118c20d44d387d2070c33485930997135c37d44c78006431223cc5a308e9104615685fc86c310bc20a430786c2066418381968763122c23e437d8b361e3a1afc47d0f1a190a159cfd9063a42ba0a9cf210b363c8a029c0d1218d01460018078809b15b42b384f300a210e4209815300a61204026847d0f163f7c24e88bb076d013627980510826054c029848108720e5c1c8839b0712000c15984110762002c026837d096a0d7c534857707c21e6a208c5670ada127402942d1a0da1e2a029c0510826014c1dd805302fa05e40378377000601140be817900a601bc0a983bd00a210e42b6856102ee05ec051822905a2041c08284a709860af4173830315390b46022817d02f2014c037815300a210e4279895115290ace0bb817b05a2041a085c2150309014e27980510826054c085804508720e5c0be817702f20e441cd838902f6417c25384b5082201e454c8aa1152a041c0678a9f05662a44245805288230ef42b681770ae205ec0018107152a2c74003840914d20f5c026437d8792416c23c410b82a60144209843909e60df41bb804520be05f40bb839b071205ec25384b509662a5455b80a302160b9c121437d82fa05e4006807885a3129c82f415382a60df41bb405388fa1e247fb901102fa05ec14b83ab05a20ea44558857030e014c1e989c086fb067c129415380a2104c0be817907220e6c0a942d1852e198212bc29709164122129c045154d03ce156819680a305f40bb80a506ee05e40be805100ee081c20b841d01e6011c56a8adb15b2077e2cd87a880a313cc0be817906ee01bc13a804901e615b42b8800d000e104402881df07a2129c23f87892022011c56a8a6115b219d456141df9342011c56a415380fa01e4006821e809b01340284143808a2a52079c417083a15b42b0817d02f20e24279857706fa012403781df02a6131c079857b0af20e6412b84b708fe1e2c7ef90a31f9e0b440a180bb13c60b3c5af41438ae20e6c1e784b706fe05f40bc85c1172e2dbc36c82cf0dce1964129885b028623921bfc17702f627b449280e5117d0b460bb817b13e2249c07288c084af2c9c58f8b2b06be095a13ec59d08e903ce1cb838901e5054e0bb817b02a60df416880cd02fa05e4037856d02ee0e442b38503026e092c1bf827d093a17f21bfc39107120cb20efc1df008e2b8a168c2d106fb05f40bb80a506ef01140238a8e86bf12cc25a8b3085a3105c20e817d02ee05e4279806f014a09d44c9804715bd09d62b685610ae2159c02387a6844b12d4163865c83bf05f40bb80a4809b05f40bc804d10c2012c474419f82fa05dc0c6c44b0149052e83e8184828b18fc13c411587ae0142080c29704f102d616381a4810f18ac2fc405182fa05e40bd89a7010e20b440e805101aa26cc431405182fa05dc043883b02f620740bc882d134e000c1c480b5031a26cc028886315d6143c26c8105028a04040ad853b026e067c43341018de2))) (q (q (ReplayFast.packedGroup 6 0x177e1198fd90f5e1e3c7ed8fcf202207fc2ef81a489471b6425b84a28def174c37b49e18f161e4c7e7858903461d643b748ef8b362bd23d4c0cd01a23a022ebc48b0fb1175637386d9011e000226bc0d113c1089e11384b18916167c3ec42278afa16041138df913f22a0c6f68dfb0b3612dc165902b202a0c5481f80350bca21446fe4411819a37a218cc0d11c310bde0688e1c844f16042be8ad30b3e15e47ec90150f5e137481f8fcf09ae23bc11384b70b2211fc240848909e6106420e8ac9000637fc2088e0a844f16042be859f15a615e426b88ef0f1e3fdc3d78fcf202a40fc7ec84dd1fb6000c7068233211a06940d882f7059a065410386b703fe42546b2844b133624cc20d841d0d1e13cc3d485bb063211fc5df85d50bae12c41d584850906089a477c003159a383425b85910902122458444d78f5e135c80a903f1fb213747ed800313f629944f282330ba60acc57684391336106c20e84f311de11fc1e9874a9613000c56682cb1066382c445866f8c3619ba569c0cd01a22b4a583c0cd1cbd2c1680a803510a102062448080960725646c94aff92b22baa57bc4b7129e1df2475c8eb06f92bd62e988ee95e703447874aef819a398240ac15f10292bb63d78fcf000642340d281b10592065410386b7019a35e2572c0cd15c92bae0668d7695a7000c2cf8ad295d318ac2fd477b88fe13cc20a414d829a1dea572c0d11d051a3e0688e1e88230ab4208868f03311da61198768869b17ec1a685f895c310c41d084fd08292b7e0018acc95bb1ebc1678fcf0fb5263614d898c95af0b24565c7af11163f3c56548d991b2068a566d03715992b561b3839895a709448398de51c122b3470c4ad18a4a10da39ec6530e792b36163888b15971d640d14ac984661b62562c2cb10792b0e30d86530bf12b061638ff2957b0a6c77149fb81a227ea4d4c48b13512aee0db87ea956f03340688e7a93b303444ec4ab5862a09ea558c2c70d25271616389c4955b42442dd4aa38b3642ba54ec20f040125fe2cf897e9537043c06f496387d2258a265c4cb0de92a660e18a188fd73f943f54a97883a2a22431c86300792a4e81b86d0951705040704a898a0610620acc5a102b12a163c990570e2e0ec23afc75f075525fe10786dc92df25bc27f84fb12fd2a0e0688dee829706dc119814a94ff0344709468f840e1a3a53ec31f04f524be075827a8c4719641d587650aea16244974081896e0b2c311808092df106c4b784188bff187425b88328b2312dc35443a589020df43e084772022174c3a08591030e0e9430d828f0b6e194c2ff4a7b8466409a1b6c1b706d9291e0688a4694cf033473c4a1b94360942532c0cd1bb1298e18f85a52011297e0a880ec94bb122c3f44a5b89161aa252ccfe71341295e84089a094ab084c1014a5384261ffa528c0450001293e022820d175d29362cf85a31c7d1ce621c87388e0b27dc0db870520222862525c421042a0182524c4db00c1291e0668e748483093c12045a7836e1bea0e3c5a7038d29166868a3b1e99052e0a5880a94870a7c7b34873841a21ca520c20d0b3e21ce2108872947f033473f4a3d81a2385251dc59f146d28e60668e88946f01147f84a359342416c4cc4a338d9a1cba518c0cd1ca528be2458489199528b680982788fbb0a5c6654427891a26621dfc3bf038e109c3ee49e788421c824cec4b507aa267449589e694571d9442d83b09453407413b41e589ca13a40f24a278e6e09e2512c047136d288e0f7800094430a640238699175e1cdc80681f108e91ffe2cf82028b27174c0de87ff0b2528762cd8ff09437414450cc297030d1f4e16381b50fa6061a50bc20f175d284e0238ff09233107448c83c494231af404d4a0d836e061a505ca0108e928262cf85a31f0d281e0238868940b0a5c2e04a03841e42ea35ac2970d690cde19b8148916322c438649f7836e27da500c4b51157420482388ab136927fe05f807693fb10e44da47778caa1dda4fdc0cd1bb527e60668dd693ef0b1c0d149f5819a379a17cc31f0405046607680f105f204624f9c00113e31dc43c988ac93df03346f149ed819a395a4f3c4b520ba26824f2c0cd1bc1278e0668de493c3033473e49df8b4616947e049dd8b3e168c7b2450f89120a6428747b78f6e259a4edc59f1cb127660668e5093af033472d49d593aa166c2d08ef493ab3bc42ce8efa93a7167c3d749d18912386a392c3e903861c92439c4751fb21e3c87284dd202221cc1d34955859625524e7cd971ab636ac4abc59f052e255a361c48b052e1b0a4e4c29b01bd19a6334820f1ee5257e1eb895e938f122c1d449a387ae12244d149c387ae122c4d149c18372074a4dec3d7078926ee34b89b48e571234395486190c200f24dcc993007121a62d18ff08ebf21a43af45f1853e17c2203c4070c9d26de2cf8ff0935b167c4d644d38ba6083c269456b8916070c08783e910ca15ac011487390e616ea4dac4b5079126ce1fa8e249363168c2cf8ea2935f12242458e32935b168c7d149aba07e167c80a42d1896a0b444cc49a9a0aa21924d3c6951331269624686a893470ea488389a1896a0f1a4ced05f079213cc3b384191fee10743904993823e048c276803c931306dc0da8c0492ff10c41d08445888a105a4b7c44908610e76187839c8d370fa40e1869a92bb) (ReplayFast.packedGroup 6 0x44418c8add0b5227942bb8411059212cc4f9824f2056278c0f785de890b168c10684228907122c303415f87aa057c23a437b88721fea17bc76d0ee240148398756830712cc0c142a3a0220af4383818482bf1ed484089291269055e3c98765091223fa08cc48b15d1044608882a30232055c08884b5140226744f9870d147a15dc17b88b50af6143a0abc1110546057c1bd8157022212d44ce89f314021cdc24181fb0ef9120e71d857b1c190dee08882a30afe15dc088815f133a38120afc11102ae0b1c25a824f13e5055e08884b514b6046608884b502ae18e4354901508ea3fc424284830daa40fc84086e508fe26d44d0852d08a20f5c27c879d0a32438c0af840f02320dec048815c8b6f0b1c3d78ff1200e3f3c0a9c1f50349044618c811114fe122c48580d10df104460ab83190b6e188c31a85030832107432c84b70d1e15fc0a981110dcd18d618c86348c4716dc2eb83191be6188c71a84b70596055c18c8e3508ea1ebc353871e8c4715fc56f8e028b6f0c642db86230c6b168c71846238b6e055c18c825108ea1ebc8398589208e254c3118e35096e0b2c31a877c8c4715dc2bf8e2d13ee380a2dbc15709160a5c54b86228b1f174c2db858e8e6715ec7cf46ff862a2bda37cc4791eb51b9e770859b1dbd1a3e7d3859b1f59181e1ea82918dfe10e430241838e6611ec3c587931f9e162446c876e82af0c640c181570c0e1cec24586050872229418c818302ae181c1488aef0e76122c21c86ff07a60f5c06680031d4230ec0ee803f007a065443d82690df10a460c181570e76122c57282970d1e175c515905105211a3e0c18157150a1cea303c0cd1d31055e0c181570d1e122c06883190c0e3d820abc92702ae0a8e2458606852307cc0c441578306249c0ab8e0f133a060c2bd8e3c82af060c0ab8dfd00060b1c151415783062b4c707892716661224241857f133a393437382cb096a1ebc7f8888b10663f7c8518953052217644da80f10c221fc404889cb02ad2b4e49384b503060b1c59a8e3d0aee2b4a59ac3d5036e00b2569ce4d0dce2b4a599c607124f060c18c89271dce38dc24580030b0e2cca088c2c702212cce3548acd096e253e794857f1f61249e18c81831c6e122c14b85870f1e1aa444586cd124d18f67ed90050c791d561638754921f033473b4173846602720b8c17102e52366147827311b105ce0b980dc8e6712cc4a79016813b027414782790e621ccc7e78fdb121e068204ec197033206c4103809d03412cc60668e54963703347494ae9896a1aa23c0cf2b084234020c1c1830b4a175a0c1c5a515d22c6c23a908113f60c7c598841109661e040c14b318b4a11d4840857713ca0f5448c87b496372ba4455c4b50b4a22ac23a478189e61e0420d4b0387a6268238fcadd14fe1c7c71a4ae9863229fc18f85a515ba2ba456e843f14fd2ba6701857f158b2b1471a4add819a377a564c4b308f52a1624580011509181e25a860712520b42515c7650f2623fa315c62b0bed1c1e0d881ae8dcf168c72446d78b4a3fc22c3c5a50b463eba18cc0d10afa160457480810632168c2c388450bae0bda2c3c50f09623c3218cc3191ed6122c25b847b0c0e1e4c20e899b0b0d0d562d185a51d590a8e56681118222093e0fd81f9204d089e14781b120350446001870720cd0206113848b01020a8c2be857914560b1c088824f052e1c1444585a31f71093e77c85a30fb1044616384b708f61e2c3c990a31f9e254c2c480010dce03bc36c81a30c221dbc3be816f06aa0444047824f0cf2055c14a86d686e70dcc1cc4227844e020458d8ac9108a38fa564c57d160521162d18adc810315f456480810b022112594c2cb096e247a040cac90afa16042bc8e091c1a38142d180811612382a582c5a116092c262c882cb096e2c22581c2271c852b2658d8581159127860668e588e7703346f542a38afa0a8c2c08ae9108a0b1c001848b13c22ca4597873b1b992116592848b1e7e12dc23d8b2f16061e4a151cae90af216042be82a3108a2ca62d18ade854705fc7048e051c1a168c1514ae9819a2ca2515c48b0bae2cbc5748793145518162458605082d2cbe245844b1336181620d841d09e61812594cb1b044e2ca2596c04520ad2ca65928ea295932b24592c5a30bad2c8e164903096433f948184845844e38fa39dc6d1008e3f92297c045196d0a8e25b82cb0b2217fc38f8475202a222c41e8833090a0c5c82380350c3e11fc30882a30a5e211439d4b1b844e27ba302c60507612c660d881a28e0f4014383894493c312dc23d82c713c12c5e08780ee962b03347534b11846e0812587c4fd08312c361638a7b863e29ea511d0510b1206245118278845f16941174b0b84663f72117c31f045d2bb614d8aec95ff168c2d28e4895db0c7c13c4ae98b462bfa39ed0e510c916de39e85b68bab194c2fb44b189161642113c4b1044d161e83985871b3e3c242ea8f6a8a4318ac57485f90a421272564c0cd1cd9089e11389fb0b02143c2be831905ee166c56e450f81a237fa1d2c0d11ab1089e56482270b0215e428783a515da12dc1658e091c16166c5848590874b29944fa89e313ca166c1d287d89613222c4198af5890219ba576c59f15a740ac1288ff120e607d436c4ac98afa089c2c085791c1a16a471d4a83853217021d2c1b70749)) (q (ReplayFast.packedGroup 6 0x159c4ae89e9049603f211dc27d01a205dc0bc8139009a13cc00c807900021e4c864847d096a08ea141c5a3161509f63a38111003109d6004882c803309f400c84f3109a0c5403c817d02ee05e409c800304ea01140cf80a315422e2c1148b9700ee12d42d1820711ea27c213ec6991726246c5cb40198ace15c402b882b02ee05e413e8139154209f400c817902ee234c0bd888d0ada159c57d849d01aa248200cc17b02fa09f42b681790ace034457d849d16f20064410883101aa21b200cc07900322b3c13e884d062a021483390050b2d006613e884d062a01e4414856d0ac205f40bb857102f6067c5c584c5096a21bc45e892301ca27ac81a8b790506239c53b84090032285213ecb93009a1a64281827d174108ee2458b0080af2a2402b408b802e025a03ec5a11fe1015e11d817d02f2015c5d085a501162a8403e85bf040e0134800408b80ae08ec5d085a5008a1a447ed820304262e4a02bc23b0116015c022889b1fb9015e44d82290f36022c024823b0ac20e441cd8389129a015c1c58adb04462b64109842112e2171c4b94057808a400c02b494d8f3615842b8844f129a08dc1198581158d253656d82310b022dba3cdc08b047605f40bb889b0f3620ea483c3d70205226e2d185a517a520ee0228fdc811708ec045817702f2226c4838ab9151e169441d8fdd009a25a2483c17d02f20e441cd8906913708ec0be817907220e6c44d890780fa253410f489b808e2ae42d2808d8d321c8c04682048477022c18a814382ee05e40688136822b12d4864408b87220e24196808b00a2050c08a811115410456426804d022a081c0888ba1063e1694800411582222e8418f8114828704445bc411580f22134026817702f62e4c5d0859d042608ec48380e5113501e6414807902860452534c32d12d3034409c411590522cac4148969157e08dc414811493f31a6439187ba92d320a40be8177014608a408ac07912d22a5203cc829009205e40be806f00f2045458f819f157e2cac11b85a3008e2c744a68b13164e083c7ea49e9872e0e444f44079905205f40bc807900de2c724b4c6990e461eec593474782ee05e43a38138822b20a454a8b1d000e0454534494d801a01e24a1c3d30819247600583308f5b10743d648df836a061a46ecfe50341212642489f916c921260da81bd168d20ae0248436905320a40bb817911bd20a642480cf02ee05ec4158828825b3f44102408d846e2aca02bc17d02ee05e402b812d011a25a402a88dc811b0224046891c919f084c56c48cb94fe41fa424c0cd0e8f140c04541158ada15c41de811480f305f40bc895d0e8e01e208ac4090229211e1069000906f12244a1482fa1921a642798737156a21322c7c59b0b1d20ae2538106905313cc02690c8811705dc0bc83910712253202dc01d01bd0166118908c80af05f40bb882f00ae016402d8837012a211a02cc17d02ee05e441580951051015e0bb817900b2022c02b88ca905f20bc02b88ce905f05f40bc884900b620ba556c23702b12a1635b8a7f9fa21b42533c4f32191237e0668138919f05dc0bc88df0112233a36fc5a30dbd01460be817900a128f617384c2940309cc0d249f9838606f459c49df87220e6c3a38222938b2b6c2d182028e8f01cc4ce45bf909a15b42b08177072215c41c485be85f3167c17c46ef8b3e08022dfc32d01a21bba28fc7470b7d127e13381e6854b147c24f41cb83960a9429a81968f7b26441c9459587c216543de83c684d300440ea82690081251e4a383c68a6b000c144432186420a2a229c45309f314d427c499d82220012497c46f086d04c60988004860f0ab418347ab84ce1eaa134c26903290d761ae815c8d1f01143464597925e432215fcaad040106e61188047015a215434c86910d1e1c3439186bd0da206840fe886b012e0afc16181b9062e0e0629c83810b2e056a4b1c71d037a43044b1497988422cb2493c57f0b02086a48cc011032d064e1568192921f0b8c086490b85ae033c16c88588ec71d8c78c848d1c011d8e245876285b30b641868104860f0c1c14546338bfa17dc275830f0725145e1f0810286d7145c26f853d07410bae31984ef0212041c1b582ea91ff0ee41db84df12f1236621783b6916b083c40048a5891637e243dc047157520360218b208fe308cc6cf47e189b21f5629384368f3b15e42be8eec82a741cc0a946a780e2262a2dbc2c70d4e093c2db40ff8cfe03fa32fc59f0cbd1dbe00187e08e77167c4ef40b3801602ca359c0070d6516ae3f185aa8e3f08cc2d190be8e0f13cc37cc315027d1b9e18a8151027d1b96118804715811b762d186dc8d4f3fc4347c9c503ee2b02113c199044e065231ac71d05762192311cdf30012306a2efc1b70fa90c660ee815f8012065a088c15f0222188c3d483190a1e12cc4fd848b0bbd188e0af81110632143c4fd8577090614b2303c4b30bbf0dec302452d81a2299a287c0d1121d057e287815f0c0a10e4245880d02be04442eb859f162a143c0af848b121615dc23c85d70b3e120c7d9450f82be044418c85d70b3e2c6a208c2c90da1057e088815f0632044456e850f13f2000c29684110b530b2425989f3049e2b5a296c57713c627942d1847907aa1ed428cd0811231143e088850f02bf2994088857f08220c6456e857b13ca278c2d1815e8a1f) (q (ReplayFast.packedGroup 6 0xa1c14581a70321063e1b881cb04be01e4069840b004e063c14381a712e9072e16b81ca8323000c0c8456d8b4211d22b3c69508f51306260844907a10eb607283ad09fe10622b0c27714662a6a11ec23d035d14fe0238b108a77123423e8789208e40442d541258902250a05dc0bb024a1df2299c13f02720d044c545298842259a286c2330fed132e01f875b08191276164871c80471f24011416b827205ac09e4431a10243941e28929074d104e21c8930881f1674439440982c604e200bc0170e910de620083b885ff0bfc2ec4365863e3dea184c127010a0c242a1810c82d70d940b54375898e434a05cc37906ea02e21f8c3f11dbe084c67643f1841e083469643cf8386132c33a43cb885e02321d0c6970e990e6e4aa877c872f41e449f43919e5a070c75e438b82c204121c4cded037a37d21bfc1b718290dde4bd83e107d23d221b5ce67096639c219fc48b1bd9056e18d853b063e056c40a85b283a719fc12d81d2860f13cc09e42f1836a2372174c20d100d0ae60c490e7075109f66fb8213197509b64e88e1084a70a7c65f424989f61062123c247052e290a123ce170532390211dce1f0532392a10ec25f048508661068d0283cf09b41e741d1861a047a00cc107021a13a400c41cf82c2041a0cfc20d031105f60d2908b01e105ee398878b0d0505e62e9881d0f5d05de0e781d100f105b60b68c6d053e305a0b6c299052e308a0b3c3fd076d050e83881a0802f005c183412b802e23fa07ec01715c103a600b896e81cf005c21840e5802e185206ac0170ae5034e00b8218816f005c19f40b3802e0fc2046c0170a7d009e00b80268113005c2944037802e00da042c017074101e600b82b880ef005c1e8836b083501be171828c80ab059c3d24053819e243a026c1610a2600ae08380198612049a00bc01902f205f4037801700f200ac0008771096a0134028c9fd1261005e01586990e4605dc0bc801709e604ec18a805105e201440be8177031a00ac34c872300aa080c02988ce80ab168c2cf8bc480a700ac34c87231fba080c11b821317890146015817702f22abc2cf8051002e2a9c279805502760c54046405180f200ac414856d0ac205dc0bc817b077a12d426286990e6e0144281805302762a7c18a89a7105e09e454880d910f9014603c84b5009b00ac533817702f20e441c48a69027500ae0268419003200ac217804d00ee05dc0bc813902fa028c052894b105215842b68051098a03441cb839b0712090c2bf82ed047601145558aaf0ba62aca03bc179003205f4037837702ee05f41cd8389014615ec121405182ee05f40c6817702f2013409c802b00a20dda015c02b00320e441cd842f044500ae026817702f204e4001817d00ee0dda00bc0fd002e01340bb8179027203444268315003201e40be817b005602cc04280e711a6210402580d300de2a42042c04d02ee05e40be817b1042223443f80850096015600c817d02f201bc0cf8a8e805705e400b801902fa01bc129401781fa005c00c817d02ee05e43488fdb00562dec068806f154e04dc0298315176a16941018213174d00ae000879308fa03f400b8079096e2ec4580802b156215fc5af402b81fa005c2468bad00321204015817902f60a3c06c82970bfa21fc5a085030c4221d4314402b803205f40bc806f01fa005c03c80e707220e6c55386911fb6088c07e801702ee2e9c10987ff12120c542818bb502860c7c5bd4017805616040cf801902f205f4037807901d2039c0bd80b3094e0e6c1c48249011215e4414839702fa05dc1cd838903ce015406882e91072245c0728503002e2a1c5398a8d14f629ba02ac39b072e079c00c817902fa01bc0bb8391027204dc12e812b0ae20e6c2f0839703ce05f40bb8179072209f410e8054811305ec00c817d01660e5c0bb8179072215c41cd8003002215e409c813703d209f410e85e104ba015641a88fb120a2324481805511f100ae0cf80190ac205f40bb81790722159c1cd838900de091c01580d5026e140c001838b016e0224111824b081102de00c841307960eda044c07902ee05ec2ed857d096e2b8a015c315003205e40be806f033e05ec059807902ee05b41cd8389048e0354281825d0056220443b881710f219e4299808900022984573835d151e1e4c40280b70956169432189cb08fa1434207402b84ba140c1cd8389048e0c5400c817902fa01bc0bb83910ae205ec0158223079e10241bf888f110a221c448805580aa170c55944098ae20e6c1e7817d02f6208c40c8827103620942e185b117890dfe1c8801902f205f4037839b04460e24123817b06fe015444c869101123f6c4e2437f803205e40be806f151e022439d8fdc81ab00640bc817d00de05dc1c8839b02f62084446887f114e088c04480d5113d03f607e801902f205f40378253219103f600c817902fa01bc0cf83772191035602a8a8e81a701e408780d301aa03f2178ca53174d03ae147862081cb03ac072807884fb21245408a6b036e29ba075c07902ee05ec44940e581ca03ac074888281cb01e40bb817b112e0394480423b80f205dc0bd823b0fae0dfa11dc07902ee05ec1bf80eb01d2223a07ed04914e5015e2408a348033015c2b38571086e09f40688397071208ec2be88290b020bc4144856d0af20e4c0bb817900a6015c00c89df0722) (ReplayFast.packedGroup 6 0x13162458a2a80db01b43a1417d861a049a04ac41d0e721a643e2409389c21312048c04704622372047c08f02fa03c44a486d50126419a047c08f0ee20f2404a80911fe5023e8398001011e069215fc213057d129681e8155109622dc2728133889a021205dc3150175012e00186090af23ba44f680d11d921e7416585810a82035475c8cef101a3614468844b094a04cc0254609822215e4768417b8aca03be0bd80ee8bf306f43f345e993561bb22edc7010abe2a6a0bcc59b02f116c62178a8883f709440a2c1fb03e6051217cc2f91c95119e1e6842908cd14fe0db853e8abb033474645538b3e3dca2a4c297145a286229fcfed143114e67f2880a89cf0cec2e644cb808e413a252c3f700ee1b8a236c46d0fee3632236c231046e3c5a22ac29907bd110e2fc85fd09ce1ec2206c0ef21160692173c2e702190f7e0e18186874b002c26542e9808a0ba215fc59f057d0e4602386dc84db178c136437382fe0e421a1c0470bb50136066804c80ef112c03b40558aba0152199c59f0bd10bfe005840c85b3033c16c42f58b4614fa169c0470dbd073e06681ce859b0d0c2d8406f819e01ba132c54906e502e62d1876880d302e4034402387c206f401186b08097000c05480a500961e6c3d141499fbe0b4c1e340218f2600043c584b5214600840a880f101da043c0a48265008a32f416380d1197d09960a4878b214612d4010815101da043c3c980011fbe1ac42bd816f808a33120a4c78b214612d4010815101da043c81f811102921e2c25a8fdf02de0f1a0e9c13306c105be00183d311b1008625a878b1fbe19cc01040dd808e011464f404b88e21e92010c2cd00420e940258793000203741ef82cc81bb000c1db801501ba02a4052815d88de1e8a06ec00305fd012e3c980010f1612d407187890d9a428c001810f01de03b415e83590c120f4c1dc83b707be120406e8a9b05ea0ccc0b78fdf0d6212942bd89270792024429c815d1396074c00f80ab0096029465641d3802a06c400d81d3035e110c3d1826510e1110e236846f10e10f7e00188d887b70a5c6c443a58f163f7c4fe42ff808e011440c42cd80421e2c7ef84b50d62428c08882cd021e03bc2bd857f1f060b2c34042cda07e04440a4c9b31c4d0086010878b1fbe12d4358811102920f1c16982c7059e03447a585771ea505263c58fdf096a1ac485181111c023c4c08780ef02920344780414982220b2c2bb8f1a80431e2c7ef89b5029210e43c98001096a1e2c8518fdf00420f1c1ed82d3059a0e9417f810f01da14e447e43a59f9e428c048809301da00740d042ff8f1612d47ef83c705a60b1c1e9801507490b4e7e790a301de00740d140218f26000425a8e090f16428c252810f01de03b429c809105a6110c1ed845500410b4e1ac8786829310e43c58fdf096a1ac43c486cd12a6428c00a8003088210f44d083d307be0ee424081490aa61bc40878a9b01de03b417a8297053e0d640ae86f3214e153417f82d3102224c457946f180060edc40e8d568aa71e2c7e781b50fcd0526001878b1fbe26841e983b9090212d43c980010d621e243668fcf21461d64410881b021e037454d817101de03b417a8333059a057437889cb212e05243f385531381206e001881b11b232ea40dc01510360e9600183b7103a0e92410ca510f25206e3c985890f163f3c00187548eb3000c1dc84810f121b343c584a51042355c40d8d7d021e037454d804b0eb2007a410c003076e005440ec0a9014a098c23788d90195206e00188d9194a15ec656481991b2327a40bc1111c4d205610a86e0900f0dbc1b481048e3b1c74106820f195d2016210865e8b7f0a6c2df47f7846636b23eec2331c4d1f5e1198d7c8f9314c41ae438987123022136c48d04d91aae24588c6805317647ae80291d8d19760b0844e8b7f0a5c77b409f813e1972129c6ab0b7e094c674446788ce105a3dac20f1a7d09f613e820d041e331a3d6cc831902174c63f479f8966350a3cdc46f076d0dae1b584b7096a3c9a27cc4f90de117662ec8297053238ca2eccabd1be50e260da8d92804f0d8c013437f86fe17641c4477d872631d40db8c528e8f110455647398b36263a206c403081a13a401d4735854e0aac03c471d9946084c6c346ab84e216fc14d829919751a9e2cd837d0ba6423a34ac02f0db6101413a831903ba01b4020830d0eb51a0e34188e68a330f543da851908e91a0e1e581111cc919e62458dd8877f162c1df464781020012321c2c712c518a628083608c2b004456641918fce3f4428641478322051a2f4c047153917861e987ac8bb708dc36f8735154517660da81c31c0913be6ef84b31bd10e4e6208ed1037a3ad21bfcc1d06fe304a189c4ef06260e4a2e1ceb51d720f5475b43918b860e4462d45c3836a06dc64445bf99ea1f7468b45b3808a080a2d8c647132911ce1a386a683cf11cc0f345ab81a2005a2cbc55d0ad21312232c42901090eb642588d9207a11941d6423984720aca2b9c80f0d5511c62328471014915c6223841680670dd428483410065102e0d8891880cb12cc03283c90ff617a43cf43c185120a2c18a82bd11950dc61ea874c850f144c08284bf024d069e1ab87390a25063e0c7825d0afe259420d419187820f220c7c3710396063c0c882a900f209840d381ad0519069e00181948323)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c396485387e2241233bca89085a24c423184390a06066c066847320ca088406288530892053c002857d08ca02cc29983b30af212f413283cd03c609bc175c72d0ca20bac04484f1061a17ea1edc19b07b624ec33b846d11fe32a46b78045158123fe02386e50d32335c745872311fd19de544893108c6140c49d83db0b6e04444ef8111126210e42818d710cee336249dc3db1262140c49d832b1b2e3434023820d0f863d3a195c0d1065524ee544893108c610e42818111065624ec4efc4490faa05aa4e8c045041a1be43e18d9e927736646878677841a1be2195c32b0cee151432846f9808a245411888a70e46054437c81fc8cef43341958677027d1fc6106839087b70f6c3f88ca9008e21a469147f1808a08343f887c31b591fc61068a0910a90f6e3f889311512140c21c841d022214cc0a888a707b6327c2458cb10e0724ec1d543db914e083402287c31ac20f6c2458702914f011c1188a110d21214e6328d991a1e06d405682310df6214c435447388e600123f8c7f101c6066c523800508e634343b482e90b463d3a3f8c111000a08844988a8908e6140c1f98463086e20d4293813d062a066c0a788a7091628ac4b589590fe1229e6ac84cb1c310fe610988a6806f0fe401b49c58b3e3bc24e0c7bb1de526ce23a88ada08e420425988ac935f0f5c21849ab887226ea35cc2330e3e1ae482748b991723fc2029c15100a5265600085ec931f084c0ef497b9d9a168c42a82131d9525ce3dd8ede9253168c247c70d0e46123a124c3d70e1e24a408140e78492105c20d84ff01cd0926226813301ce09224b8c5771af125be07d8e8a9297243c4a58e88921f3a244878d6e92d3255468849679a3e15dc69349658aee31ba4b1cf950aee3e024aec2c90d25248e119892292ab15dc68c46738b3e19cc51546078916181a458c4b5116227da4a6c44104711b0656486c10e9920565ff88151b39252e2cf8fd692871924037828f062a06247fd81fc9247168c174492194123fc248fc71d0f85245e38e8184921f08c419944a5885e15c425248199b4e3dc440c8f7292071f0c48149099eb2083c482cf590e4a366207dc23301f5240e4db8fa286db08341b643ffa0ca0ffc1db4901a0a228aa47fc20d0a1923f62cd88729133167c44c48978b3e225a369c4b70da523ee08888e691f3004c002464f8b46101e11986be873306dc048438389b215dc43b84370c9e192c2ac8ad486cf0e641c18367080d1fae0da87ea91eb167c10788548e4b167c42a4135841e1c92016c1b707c204d43fe802c8bab186c24085d48da70b3c36c870b207e1b4a46ec315209d23661648a9291a71a5c4de48cf841a199a465c2cb11152196245886491930c7c7ee48c385961a4a45ec3fb08a922d610788a784a2228683c87fe807f101401f489f852e09da44dc1b7211922663c790111185225e1078666912b06f42484893836e1242448c1b5092116d625985b4911f0f841d0488d896e206a443c31f008e22523fbc4b30fed206e40d8850910b0f5c3f4466d94ae246a17bc4752102060e259866c807f002c01f811b0549008e25a8022824b004417b8011030604943a64785896e0b3c58b908b0f09220e14b848b123d220621087b290cf0f5c43341a3836a1ebc3c78fcf2022068c3fe88de90ff43644af45958b2a19bc09a4027839a202401381ae8047043c01142bb90ca0aec462487d87d2164a31dc4b30c7513ee00584ff09f60ffc406800487ff100c1ff4879891a231a265c237099521de20c84d915a100ee27484e5007521d61f083e91a392186430803a90e337145028d6087b70f6c6b0486f852e1694511825090db15a4091484d808a169442348499d3e0f8474b481f865a207c09f4841961a322241cc54504a920d6107820d1a2520c62018132905f0f8483588c48bc3077c2f08740905b0d8c121482ba0e63fe2414c2c91452069212fc25f04860e0c10f4827893240f2099c44702650ede00183b6805700ac0864825951604f23bfc07502790d162fd83450bed0d2643a824b069218821a2c3490495088e3bf834504451586163856090473ea47d785d31f4118de133863690430044869481d863e0e6a40dc7ed0aca2c5a40cc23111690ffe1ff8084901b000c1dc479d84661e721d6c00f07591196216846490073d543328f4e8fef1aa436083a08feb246c28ec4410fe90a1606781610a1204dc14283470a391f168399079091d1ec627e841a8efb169410043938efa0e4c3c381c31e251e9667e8be9037a347a180ce65185e06f474341eba11a1e3c0f583008f1310843c4479d859e1b643a986108f3719d47c1478990061eea3c3c1b507251da66cb82311e011d6611888c48e870ac403c46f387aa10c2378c7230e36155c872901100be0e9c00d8184854b0ee415283b68dbf00240ca46dd93421b044cc469b9e0223146314681935e38847bb853b1ee50ae624582b88cfb10dc20b44698a8602921efc7fd030d027e234809e80b306dc02c413587be04d43584595838616522efc5df205a3f3c3d7870d03e61a6233dc1a5087208a41ab46738916331a304c48b0d3511ce001832b0c4e2a242818473027917be2538512891f41fc35c86d085eb110424782f48bdb12cc4f840f1896a03c228fc503027d0d461eb88a085f717bc1a882fb0a3d138633d867d0bd9) (ReplayFast.packedGroup 6 0x4746b68d9d0b3e26ea08ec047016223d473d4109951210ac217812f019a042408e81b5012236ac2cf81eb136d047660088f518ed042649884391512107438883bd0a06113c1cc8547008e04fc6048c07062a166c7ec8233209901ce0308a89085e140c498807302d6112c07481091eea3dcc7a48e850b360b1c3ef41099512140c0748931089605ac08888e7021216dc618864f1d2904267ac8c651eb6083c0d940e9a1a601c41ba407380c22a24217819b02d601cc074810908da28242bc811d0f5e09447e79079034a0b1c487411d9b2e07f47a541099ee63d24742820f058e191471040e982d62a2420e89310872044407488e70af204240da811d0b6e1b0c6f08de51aa608e46f1411d836a02446b68d590ad6366a084c1090b6e2fec6088c33008e14fa084cbff18ce21ec63540e9921216dc6b888f51d2501ce0308a89085e24c421c85030092066c097838303c6042440c839301d2434c0a7899708da133c039806700e224dc49c892d1086235433f820b041e11842ee88a71b5504261c180cd025e2a2420e85031262066c09a80e921a612f40a7899700e6019c038826f027a022408e8109057a0c2c1ed875d21ca3f3c36888bf08f2302209ac359036a02446db81351b690f6e1d383ab07a612042784383825e15e41ac81b501f602446dc43599806289464042eb837a1d020fec0470a7103fe2d188550882083c07f41b3836a1b8483e87e681ff168c119804710aa229c4ac80910d1a2aec590820b06b21f3c0d986bb0cc203fc435406180c20f6c0fe89311512140c0b582eb085a00cc21c83830b4e33cc2398cd08b4f10e402286991fd21c8c25a8e5b1cb21436109850c870733a4728804501610bae03083db03fa2a24281816b126210e41c184470b4e16dc1758cd08b4f111c21c80451fd212d421b852706ea396450e8e5a8707107476287b907063b220fec3db00c207f46518231126205ac21c8ce919e21e9c67b857719de0acc67941fd80c2011445c81fd126210e40b5850300c208c4022897b15821a6434887230d7a1eec43589e11cb202b40a5872d18910f6e1ed80611262140c0b5844b19da3b1c77080450b6e08cc72a88dd0a110f6e03081fd1262140c21c85a7194633b4679804707b5169e02280610b4e247c6c445a780c207f41188045126210e428189150e461eec7788edf07b70d9c0a541fd80c224c4544850302d610e40fe8ca319d2011c1ed41fd80c224c4281816b151207f40228439083a0f6c6c08d891aaa122c38143db8462229c56081510a66044451841fd808a10e46bf8ec502223b340a5c231209e1b9c453406180c207f44988a890a0605ac20e842d07b600cc0a544498b3e09420a5c4390892169c2bb814b0ce6083c2cf89bb19be077c66d46739a6e22c466e414b906a34440a58d148b4f169c339859f137611d44568ce28ce7350c69f82330f4d169e66a8d15108a3462224c439041a01147f48699096612d438087230b4e143474e85771d550f6e030816b12660fc41ed8d2f1a1e34b42d1825120a21ad466143db9266011448143998d3211e44db8c8e80cb0b2403241fd80c205ac0fe89310872140c544839907b603342248d231a1a335c239c23306050f6e21c853302a205842248d0d07b6335a224c20d008a1a647f48723096a143474543db858e12d44a4439983fa2a2420e89310872140c03081110f7205ac299816107320e0c68885b719b50e66106804520ae1a647f4848b0e4612d42868de483fb2a2403089310896111c28181fd02d6343c2db8cd905d71f541ba41fd80c224c422581fd12463dd2115c1610a6507f6544841d00c224c4225820d008a415c348848b1fb6143471840b3888208ac494406181660184498816b087207f41758399008e32bc2cf85b703d632840da872d17b90e661ed89b7195e0e6469b43db8aee26dc3cf8fe885d7329c41a87251a2507f6544841d126210e40b58061016607f417580471952327c2458297144628aa175c2eb07b632a43dc8cac87b73fa425a84a70d321c3411888a70da2202c0a882bd1a3e336c088810c8767335c181c2c7096a0c0a175c0011fd212cc2bb8d270ce63fc20fecca71a1a011c3dc8fe91a2212cc4aa406192620184059804508721a647f487010e4612cc10681fd0b4e14346e086990e46083428681fd0aee3732030c0b31262140c21c806102d6011434c8fe90e0212cc25a85a705d63a04195c5771cf10bae10680cd0e5a1be440a416b81a211ca030c0b3126210e4281820d008a3fa425a8061065635b473a81110df1018610680451512107434884db00c2050434c87230e0200043b289310872140c06684730df204f46cb831503121d143ff8e1681670f6c33b8a891262118c138819b02d60bac1b3814f20ca031405983b3194232bc5ee82c70b3e22421d9c6e5008e337c3f58be085d734b41f88725195505ae544841d1262118c28182710336214c2248367029e419406280b302d60504106804514921a42059ca89126211242329065016610b411084630a0615e425e857d000a0f340f18533076609bc13282ea90a70fc402281fd0f8636e2396c0cd20c907f6022820d122a08c43868723034a07f41398bae8cef0f6c4988503087219dc195885306ce27446538d15106a0e421b3ca8912621124059842d08c6140c2be880d01ca)) (q (ReplayFast.packedGroup 6 0x1aa40ba87c10baa16e2392c475208e223c609878d18950b6e77c82db0df340a467b42db808a2874779405380a60b6c2cf8eba85b70b6c029429189160a4230ec7930d810cfe1ea848b0d410b6e03089d485b30b6c37c4053867e014c7638ec91d9a08cc16c8ec50d5a228c08b871f094e394422082bd0a2635fa16cc2d907c2164c76542d9987e1cb4728906503f23b2a029c05301a20b644738a3719dd0b6676e861d1da21c94622428781a21924171816105b20a1a392c3d70fd2122c6fa461d81a23ba4119825120e6069415e828d062a0a0c02284c9a05233ba07ad08101ea0f1443583d3015a0554677405380a63b842648ed507aa1ab44518fd90742129c72d8fdb1df201bc17183150a2641fc6c444c981a213248328c4889930f840de856b045208c42648d888b87011428b44c988ea124484082bd1342069c72d405381a2014c12890731fb23f6c11985f91886239c4b98cec81673b6c76c861d1dad014e029879f01a202cc473849707aa1ab4451871f0fd2129c15e848b0a26375a24bca3719d5123e1ea8a5c81671c9435688a30e3e03ec25382bd037a144c614406b8f4606aa029c79f01a2053c119806b00a61ae402288e71945014e1198441008e02cc3e2848f094e12cc25a877101ea132404d8ed900a6394a035c1e300d6170c1f084968f3f1e7c06887ab0f711876259861c8f5708cc1f085f90b261c34840874d0d62268477984a70f5639623dcd0650d7201148148be28f570b8c289479f81a24194119879f17fa0f842c98d868f3f08cc220882f129a311a392cc4107c21c922e1cbfd0882045c620433f9d66034419f9029146e339a19fc5c31d6a0cfc3f4479d886211d221ac3e10c2d05360078435029905b60b682788f2314cc1da47878596223232bc20d0cad1a7e165869e8ef3284c6cb47699426329a2b9c48d0ae503ae11982c901d500ee01d88628bbb002c1fb849910c211bc2ee475b959a3a3a101c20d04051d162458dfa8ae70a6c2b942bf8ba60afa3a0c48b1c1d1cf677b8eeb0bf2312a392c3931da23b4c22d8ed48e17336c5f08cd10cea3372384ccef037a2f8a381c0450d711be615382888deb0b3c40d46e798823b5476d8e53103637c2372ccf90d8633ca368ced51db6394c361c6650f3919be2d185a51f25169e58287fd090915ae0de908c899f0b2c445866f106507262b582970b4d03ae0e481b10ef21c243858fdb200a133c07582768d7b075436f439b8cca0e6a30ec61d02e919fe163883c8cef2c8c839893e8ce70c7c2654609927e31e22eec0c7072a09ac3ad82c48b4f0a6c75f456b9bda0a64705453f863e0272113c2c9044d14e634c849f8e1a1c8c05c440b928a102c5584121832e127c0cc41078242041a298c95d0f22102e147840a8a4b215435780908a37065c3d581988a0b1cf423a44f99cae3bbc5868ee888c31cdc391831f040609e4075c20701d50efe138846084b7096c1df43498a4a0d22278c1111471133e2d19038888b10a4222430982fe01820b9c5a302e504861848120897b011c4bf449d852e383a230c2970475116e3f387bf0de903be3b68fdf0daa03ba200c05501090f6e4738c1a803f043c00f439f9a1a239c631436d86da33120fecd0f11ce31920fcc4b50cda07f435441f3836e07ac0f981f910010e6614b8608870734444738c6686db239c60e435d808a0db21acc007017e26e2199c1b7042d07f61e981fc83db07b40da81eb03f207cc389430b936e3d32178c27d0f8507c60fd8ff10d322ebc0f88a2683f7288c0fd41ed9fe222cc0f682f085d712cc168c4b51d1908e60238fe50821082e7f286d883fb120440641b38c9a146c1cf414ba0e6112209fcfe50939047611982b2821310040aa40ff8b4628da039c3e105d5018603089311512140c21c841d085e01cc07f811d02d603a40848ec51daa11cc72941098222239c08485b70e2230a208ec0ff00e60184544842f126210e40b5811d1b023b1411887a706063b64729812f188220bc09ac5771da10476039811d026a16dc6b489db142504d6039816b023a03fc49884391afe394402380b0823b018407f8073151210744988439025e04742cf871104a225645fe411d9b0e311c023890682131c4461f40ff80e601845448503126203fc0b5844b01d23b1c2db8e5481ff01cc0308a89085e05ac08480ff1b023b147298047058e2c8476a40ff80e6042449884390a06044407f85b71ad2011c0a58e5a81ff01cc0b58061022235fc7658ec70462239c2bc8ecd01fe30fa084c19b00c201cc544842f025e04247678d811da631042bc82310b3e1e1c846410980e60184066812f1512107449884390a0604242cf847504a243944ac83a71b062ff41f485791b0904266c3804702963bc207fc87d1d9101ce0308a89085e24c421c850300e603fc0b580e90212282408e8135089226ec82886b51bb904d674484731f0d04764dd8e7482132a2428180e902d61074498843902221c443dc88e7021216dc61a8c370b3e083c224823320e641e451181a504e607fa084cc6b185a319c422896481ff2a24217841d126210e431c819b02d6042407f811d129612d4163895105a20c0c4a485310a0a08c427c835c823b365c73a87691e9a26d422d833281ff1ee408e85b701fe35d46b9859f08ea22b44b840ff808e03fc4db8ea2823b) (ReplayFast.packedGroup 6 0xef4112805305ce03042bb8439089a0da421582bd08120f244de86f488131db43b8903f20e61f6c204442b82c21d4428944099bda3b042458ac886d33ad476d8233028d0b9e869807f00250a160b080a90356098c121832506d20a1209ac07f026a0ef400288f90b7e10e41738a890a0610ac0388409089d0b9e17385ef07ae26f40818767008e3fdc4e38d548bdf313c5fe8673187d16fe49882e7098f168c5098bfd1aaa11be1eb8a5c85cf3b1476d86731b0104d603f82e708de030421c846f0e1204d42638c3f182630f42df848b0466409c3fd8571857a17ba263c5a311a504d621c8eb518823b6c119882f026a051a060d0d302c202a40d58063018220b409b446f8026434a173c5a310d20114237870921a6019c263843902c2234c609848b0ff6129c25982e71899131e21c8571098d1c26544850301d115c611484391db615fc0a3c5d5028e3b62263c1610afe028c2ea806320be13cc2634067a1a606ac033841688df33ac5f1846f0872234a237c161015206ac3d1846f0ae11bd62598c4c8bab12cc76c45bf862a0c7c2848503189d10fe25d86f4844b0b840b0851312161e6204cc0ad01321a3203fc07f044a10fc77845b3863e025221fc59f146e33cc217884b083210e42799061046b15fc77c40958b3e0252112c22501fe33c4007903d02aa12041e98a3504690d86099841a85e3126424d80e505b704cc27f841a846b434c72c422580fe15ec112807f046a40f40aa848107a6168c23a9043210213cc4788360846b0b6c2bf85a308ea3f648409047063a10fc3e38cef19ee12cc46386b108fe12045f184f3001608d216dc5a308ea3f6418e82f105b6168c1289079063e15342d9800b20ca07e48698cd08b67168c1289079063e1534677883d057a11d48408be307c21ac433684a70a2633422a6c04514a910fe2d1825120f210fc6c28cef09f3084c169443f8ba6175438e83f885e3168c128907905e20c7c3398ca30e3a16ca1fcca9703bd0bc67778d8b0ba6175216dc7c719f10b560998054852b0584093802b052a1134261429582c2013402a8a3d020908d61dd83b9083610b4418422585b603d40078155207a0f4c24082f0826312cc42840f59d9603f4674407f85b601fc75e8ecd00c227540308efb063e10fc51b8cf313ae40a203fc0f500fe168c2bb89b31d81025602283f880ff03d46f680f51d763ae416d8eb3044a01fc76183ad19ce01141098ebb012a2a2203fc5a3063e20f480a900504f20a5414985a304a241e475d8b3b166e01fc11a822d1f96153407e8ce702aa0f4c1d0866d05a903f60228a1c80ff3ae42d1825f056607fc6738439040e10bc0078361026201fa07ac06101ea03f477a823300c2097c67c8155207a0f4c24086a10aee3bfa07ec2db01ea03f4586831f01ea08cc81382c90aee2c1c392425f808a27e20d4c045057d03d61de805300c203d477780610b4603ec38f8a37037a0b1c67c8c4f025e398207ac3bd00a62c3418f82330b4603d44f09029107633c207ac3bd00a62c3411980610b4603d42df872d09f20acc51b843919a23fd4217825f035116fe58682330b7e13e42c98c288b7f0334814823301f62434022870881eb0ef40298b0d063e018407a872d09f225346b440f5846603d46c28bfd0b270f842c940f58466168c220907f129a1c8c07a8c44844b0b6c1128ebd0b7e3b3239ec31f20150896112873d1d7e37b475d83f5207e15dc3c68ec08f270114141473d844a0b6c07e80610b461cf43c98dfd0536222c51b82c719f22bbc81447938466168c18f8b0d0f26033418f85a320162434022902919751cf611980610b463bf418f8b0d0f2603348278045205233d207ececb0466168c4e98fdf04a241e43dd8ce9021205541e983fd0fea0f146bf843901f908961de8053044a3af42dfcdf90b7e01844ea88f31df508962d183bd00a608946f68ebf1d763ae480589d3134a215c2e98315067612d427985d51c9e14246be42258b460ef402980610e7a1e5c6fe8eef1dea215c4a68225201613cc6c586c91cc11e5e2d1831f161a1e4c396879706fe03ea3cbc31f0b46402a39ec5a31dfa0c7c586893f0f2641cc396873c8f27375c8058e5c8f230b1c4d084b501dd1b96246898c81fb184407e42f1946a2764002405782aa40f41e9805685b70bc40b589d50af60b6a36aca3719a119ee3508ef885e30ef413880530aee0bc2308c44d0c510bc6068902901a21c941788cf30966159e02289f285e303440b5872513aa0bc46fe8b5516ae33e425980451fd2185c2b390c9087a10ec26a848708a50bc60b582f10c221b546f6867b1bad1b5602280d120ca03441de86e506d630f47279067021e1e4436a8a5e8dcb034435c467b89761b0a308cce719a212cc37242f18c2237b465d804505e118463a3866501a21844022867b0f2635f233dc233008a1d1c068867b0f2705843c8467b808a27e46c346118e5a339c65184b30c22269467a46118f260af430887ed0fde4204839867b07911e4e0b080d110b2144c08282a70f2d1e4625986170ace43241e9848109e61e42392cec11df208cc37cc6f9008a1a6439189c08cc311043d045d588821982264c71703bd0b6e068816b20ca15fc16d84c91dde223c62744c981a2175451b84c88bab034483287252052223c6248be3188e12cc2e9837d0426))) (q (q (ReplayFast.packedGroup 6 0x41e41d8870704090d0e04382f502ee3adc6f98ecf091608cc77284a31caa3fbc77386650222168400980c1087211342e7842b10561f3a0bbc2f51dce01f476781111be6122c2d0817711ce33b44408ede82ef122c2d08c430a0a0dd203ec2f5010e03448148ced008a01f47734087868603a4043806106ae16047598eb502ee02044738ce712f23aea1afc2b7094207244c1435781d20d0c01dc07700750d0e17a808701d20d0c767811111ce33b46f9848b16862cfc31c85a306ae3b7423c87e920861aa487284d107c614ac1d5841f08a50d5e030857b1d6d0d0e17a808700c23adc2bd8edd06ae360c498826308720d0c76f435785ea021c0308eb70af63b742528edf07e20fe2162cbfd1aaa360415d8d8481d30b1407480870b0201846be8047143a3aea162c0e91266021a15dc48b0a0903a607482f5054f281c6c14263951210bc1f840e985ea021c07480611d6d03a617a8ec7010e15fc17a82631dca37cc767848b0222140c0028a89002603a40388e550dfe04f2131c2f5188637cc13182a716610aae24689c8854f15fc2528ee519da09ae022869e84c70bd4814837a83a305dc72785911d8105de6f6848b1d6903d63a28ed880ef0fdc371844500ed021e17a808701ea098c0bb803b03a208f65038d7e83a30bd413181d1063e09ac066823c84d70c7c1558081047b239c11e41d1940e362a01dc44500161cb41fb80d5000a20341db803b0bba031c152826b09d20b120bbc9d502ee0bd407a826313aa0a9c2bc81d1127e19cc8398d7d0bf22ff2153ca131b1508f60a3823c84c73b1c7738eb7045e360a07ac2f50b0203d20e8c6731b0903d67638ee70ce6360a043c0f507362754043844b0576009415581d102223fc4473804519d1074622589d506be094483c8081063e112c15385b703a2153475d4025819a434c1ab81ab04c60094403824286bf3b6c3028dfc8577021c1af8def187e3acc762848b04660aec2bc8ec886bf021c1af80cd01020aaa1afc0870896001400980c10556112c15385b70c0a37b2153c6051bad021e4ea82f51d8e3b9c75b8433063e08cc04388e70f2633b2043cecf1d8e16dc72a8df309163b9c18f8c43054e0aec2798501204e3b74824835f057a0a3c2ec8653010e10aa1cdc0f50b020bd44ea8ecf02220e6c4738a3719d90e6e17a8ecf188637cc2458edf11d60dd62bd8edc81eb0e6c20480cd06ea035407a44339d8e3adc5868b3088130bd483283750812112c06a844500d603d607a831f0bde2c3467380951d7501ae035835688133b1c75b831f0466413c022902919d90e6e17a80d50b020dee67680fd1dbd0dd606a8cf9008a287477a41678866059a1b4c48911010d0620183608133010c04c4325857a10aa17ac06700fe0c9403f806705ea04441a083631db10d06030834086c722b423c43418afe3ad217ac06700fe0bd4192c1111da90bd6033811100ce034403f806705ea03342bf82aa85eb034408882f485ef12ec1cd42f59d8a3b6c2ea8ed9063e0e6c51842ab9ca63b1476d8b0d1d690a9e8698063002509761eb879c80c7058428483750682018c1968363014508f62d186730fae3f72059c233203d019e03380b3138a3fc402288e719e508d651b8cf2816702cc033807f046a168c4348045047a12d44738a5b197508f647386d4846b394c25a88e70ace33aa0e8c5b711ce339a0bbcff1008e35fa09ac93101420462081c1310ea61f6a059c10304e20ef4059857f0aee014a059c07f00ce040c0598067026a239c4348047008a32ec67b8ca3091612cc1bd8284826b0b8447383bd000a04d44348147808e0114651413582c20432059c8e719d6011420485d511ce33ac022816b06d20b842bd8ed101660a2415382ab051a0c5419282f502ee01e411e8d80821b0414086811b004a11a426141038206019c473813519d237bc24589791d9504d600288e7026a21a40238045194632ec0b0848b023233e418f857f19ce08cc81382bd0a2604142538025137e1fea09ac5a310d2011465d86ab19ed046654485030a65040e03f806711ce051a033c07f02323b5462480671cb6229447440678232019c03f816b13aa09c476a8c4907ae0ef47f880471b1208940298df90aee122c33d406782323124033843900fe3b541eb89bd02063f7c02380451b1233cc384813480cf04646248ecd00ce24c477d831f13aa3af41178d8906ae0304114883b19e5019e03f8ed507ae074402380451b12019c67941d18c2e12cc11a413593aa1eba08cc07f026a04640b58271077a074412e805305ee12d434b8c4f187a1b0c2bb8c4c85ef168c2638c2884bb168c2bf825d0d2e228c2bd8c4484bb30a417b8e5e83a304640b58271077a394c25a81d11d6a014c36885771db1074676d8e53096a31041de857f04363b643328df10dce043c15e825d107223040e8828884bb394c6208df1021e0a24146841b03a2097446041478b46125a08cc119028d1a5e2d184c68bdf168c7278cd11cc208cc02288c88233168c08c45bf92622a2421c841d0e2104662638c13023230a2263c3d7098e29746eb44c787ae1a5c4d042e7863e0e6a0a3c5a31ca6051c4d58930828f394c25a8ec51db60c7c586839b1d6a15fc76c4135826a05ac03f82e7098e3b6c6c08441008e08dc0a384098afe0da635c8eb485cf04d40b5827100fe) (ReplayFast.packedGroup 6 0x20e411f82a083d3004c06680710222080c39d81e884073d547158d291f323a3c14b8045118507a60018a371a6a1fdc6a841cf851e238a0d6c31f018501562d28054830f1fa44ad897c82ef169451b41658f1e0a8c803415d896e0b9a038c2f500e1051e022884681f330b466a80f91cf104e665f88e7182d004e2c0801282370a7c2424115817e001c01c410d821e22ba085c2970909032e0658c77190e123c60f40cb8966060c3588f7c81870114101409f89ce1eba00cc5a51ed9004e009857f018600642c380710af6032c04f810b1c623eb42588f748217161c2bf810b1c6a3de423c848b21ca0eac38b90428217161c25b85910f1e404408588e7010e122c63986691ee1042e0858cc30b4e38da085c48b1a3a169c7bd409f8b0e3a6474a8ddf1d0a3a5c2b6809f0916439442d40cb8af6001400c80710b0e004c2bf80c3043640a4832810b019612dc11083f10f1e1644808808703120a3c06b889d0a6a0b5c08f410b8b0e3a4466c8c3101f3070c10b40cb946e34ca038c1771dc1018e2d28fba80ab011446740198032004c06180550e7615fc505807080ab15ec17a80190026030c2d180551416239c2d1857f13663a347538e9f10e6338a02ac5a30afe282c2d1806308ea0944872905100aa231c2458e891d0e19d461740559d1a30e442489c6803340a400980c300aa1cec505801880ab4194814857b05ea004c061857f0b460154128905114161c2c06580f905ea12cc2d340f99bd23a9c5018eae80ab168c8329029018615fc02a856309320d1430d8a0b0b464054128803520a2032c1028ea71d3e19d461c40cb9d523a8433a8c3a818715fc00282e102c2043411240c1928e2c5a038ceab1d161aac6f2406398223774277893c803328dc66f4013802615ec00c8ee11f3a3d6c7d78e31063e0a5c13c872f2022062454c820d1906239c69740198afe004c17a857b000a01c4031801305ea01c42bd8019019501c600982f50af6419407a801980321cec4d9406391ce03d4031807109e61cec060406380c613cc2808325018503d67b28c6b1ec6070c44c40cb9eda3d9468a8f4f081e3d8a061c019014212cc4419035063e3922050cf931c4e28147c3406b946e345200cce471f7e28147e240138afe004c81488e7004a00642bd807109e6082c061806a80e3239c002841b083201c409e813902ca0284196838f071a0bb40f481ae8187161c04f8f5f1f6238d418f8256813f405481f885d0762377a035cf491c423dec6398e850f0e3de2015c7af1fbe26ec6f48ddd03063042014c8991e99006600980250af60014031850108560b9427988e702c200ac81485a30052032c03584a7039e00644a08344810f306c71686751c5d00a615e84f3035a1dbc166832d067a110c2d1802880d71a048214029a02a40fc23f84b3028e3da470e853b1edd004e2bf857b004a03d403590650026161c1f8825120a206140c481b1051e00a4043844d088e042c0428437083213cc8218481068a17f418984eb069e092c1668041071e027c09b40878f62105c07c83f3018611ac0208313068901ae2bf80130af603d42c3802507e204541289051030a01ac0e18c1b0d6a3192035ce2d0d6a3d5a009c0f502c2021c27984fd002601ac099811b039e129c065c587095d01ae0b0801320ca021c27e815c8027058404385010af603d42c38025000a004c2bf8055085615a4172806b103e10e41c780cb014608a41f887af04a20cec82885cd0b9e06143d688230cca070c7cf411599023ea47ac8e2f1d261e1c7d340f5822a03d483282550afe111c01285a304a241440858437083213cc060410b89fa22dc043841910ee05940508527027a0cb419e85fd071a0bb40d781b1030e094c085824684ab106c279857f0417168c060c475208e030207cc7b10cf903d608a857b0b460014009805501ea10e412889bb20a20a1207ac569079a168c2ad80130836105c27983af0afe249c12a820b01ea03e42e385c5141d015602a844d02661194587405580aa119420b40c18ff211fc06082d0852b0f841e74285946e1c2a105c02504a2414423a904708fe12d4174870a840b12cc408411582c2021c08a906509fa13cc2d1815d026611d408d90471026073a0aec1ab125e105a08ac161010e14042bf842b05ba0b9408a881f088e0e3c06581ad0145051e4459007063e0efa08ac57f00d615a414a40fd8fd2231c1ea8c8a81f308a407c85c70b8a287a07ac95120c203d461c85c319c503d674f8d3b008a0452060c475208e410c245847f096a37a2043c533083101f605480a502ba1052015c5590ac6130c0154025810e05ac03e89d501823fc404380d1004a051c02388e70af20b12060c087040a01f6012808701a201f44ea820b018215f407180fd0466074422586f91db203d442f41d1896e1b0a07ec1d12052339c07e8eba8183009403e808701a203047278dd70466112c14286051ca50a168148cd104be3962060c02500fa021c22580c08417021c6fe8ec3089608cc0608e61041615f477f420b8416128c022848b19f2035476d40c181a20304142420581a2275481481471fe101f62c08025804a05ac043402585ea0a9c03e808704e205dc029857705ea05dc75b82331be63b3c24581111dce16847728665094639540b0834311ce00946768439008a173c3e687cf208e)) (q (ReplayFast.packedGroup 6 0x11c34c8737193a0c7c0b642258dae3e5a0a2ca21151210740848187008e28947c4870f1921042611d8187044a05144448255053222f452782630b8232bc0848dbe84c7370c0848cb684ab371c6e989110b810516544842f0e3a095414c8baf031205141fd42559b8e28ec659423b808e061c11286990e02095411d8299110e11545278189041e3edc0848d448477011c34c873704763f0c18f81011c8108ee02386990e02167c10786b520022ebc18f823a84ab011c34c870101362a2420e842f0cae095414c87b503110956544842f1a8d089611282551816095e6038a83181d095602386990e021cdc12a8299201a062418f820f1929095664e8c91042b169410a4225951210bc12a8c0b0e3a2f7414c822484ab011c544842f0136325c14c8a4f175e083c5f741ad8b4a06b20adc5a508e9026e023868d0d7625643e787710882168c11b84cb0cc202c42e7815b0135094e14b8d668497166c505401d8916044414b855f21ca411c06f80e107520ec40a0801d09e604f418a8548848f13cc412414d852e15d42c480e10202050418a8307208504260078109054a40f41fe814d15e1085618f88b480bf0854210805e847b161c7f84187848e061c11e8ecc848f16040c38d991eb2083c1c88f5a83d310840f4422b808e082634c89dd08e907a60238237057d061e2c081871b0636dc4ab8d5c82af288c0ab41878b02011c0b2c9ad1fe104de023820d0de20b4a056c50315121f8409e4097815a011c04c8201012e08241c0411b8222365a085c0251b1103e60888f7681d304446d340cb804a37e205ec161026d00662d180188027160400940a1804a3be2015c59f01d1004e015816b0025021e10785bc8057032c01580f91eb2021c009820f1eb6168c0888f49094a15fc687804506fa24fc05088990f8241e418a81b10dde08a40d7857b017a1bdc7ab40f9819600ac088857f01f23d4c1b18f4e81f3004c4ee84a50afe000c07c87f71a3224c40228439016103e62bf800309ae2adc4fd81e906fa120424684770f8220341dd8a3f07a610742bd858f0a5901c625a84750d52420403840cb8056032c2bf80f5022226b407c8f7902162c2408d40f98056032c4d680130afe03d425283f101f2042c08dc2510b12046c71a89571f4d046e16586e9113e38ca085cb1b12ae2b7207cc57f000615ec2a082f1101a0eec319841d0ca61c547d38b1b096e133a065c01301ea15fc08880cb141215ec50584f11416044410789570aba278c4f284c90971032e2bf84a5019603e42d1859f01d23ef469f8299041a06243808e3f208e1e3207cc0f9141611d48238b1513de1e346a0810b1f7903e6107844912ae282c82886c713e9032e2bf80030af61504178880d077610b406585a30b3e03a47d984b30b2a323c27d8340819715ec2bf880d0c66194c00183bb083a0f4c50584752102032c58a84b9125624d2065c20f0e29021e17a8ec680ff011421a402b80fe03d42bf857b0056021c7ad8f591eae3d24520811b03f9021e04389dd0196239c23a8187135e122c60b40cb8f1e3fdc065895b091632fc4f38e16819728dc688408793ba3d3c7a98f4b1e9a11e449f878f0966083c44c85d32102414483c87c10d6206240d885b918c60e7c147865311ce1eec07c8229088606ba015c57b01ea01fc0158165135a032c473808712ae286c7cd81c31901032e1f880cb1c6238b471788fd198505967b989571c4100ae2bd857f01ea01fc015816481970a5c2458901031100ae009822b11ce00ac2cf85a3149a323c1cc8fb280571ebc7ef802b0196390c64983991f6900ae4ab802a845708ac2cf85a301d2293419f8fb2845728dc80a903f141608ac6a18957199908ae25988c708fe122c2798cb9045610620b2c57b0afe03d403f81650025080e43c8d2482cb28243d78fdf02ca239c10180cb1f1505965048a0b02c9080e80a903f0f5e254c1289051041e080c0c4831504e6091c3cd8c7a848f12cc2f24165941209448288165052e255c0c4820d1a4105966ee813582c2046208dcf5706ee0f3a043c3fb010d03e67a78e111a1a046c7a8402b92621c2421c802a81eb0bd40128ee081d3168c7df407f8afe15ec832807f2052004c2818a89023204d420e816104ca194432583150ca603a407a8f5b04c63d642d1871481eb03d42d18a0b01f103a6498843901d205942cf82631d2638bc3948fa682cb168c0b282970b3e38fa0b2c2790e621cbc7ef9011136a06241078ea281d309440b28589020209f203fc07f01d23b8211fc31f040508960228bae842f009476a40138b02004a038c48116062032009c01301a201c20f4c8c70f51028610788a1089101c60388013042e07a40504203841e112483c81ff04520592050c11101423d244558a468143044405082031c41028618f80cd0222089408880a109e20bdc2bf8f8a844b16945028a8301422be457e8ddd123612d433689bb208e11fc35484d5087610f427a878283a718440aa903d09ca126c072813303a611c210bc071002604440f48f55022238ac4ab8f8c83d312940f4420b896612d46714205863e2132101ca051ee507a62bf8013040607a4038822102ee085c1028d191a8628146664205819a086c10286650415085e6648d15140a34fa105c977041e20d440e8cdc840b033425984b70a1e2c6c50284ee8407) (q (ReplayFast.packedGroup 6 0x32d414d82331051059634c8ff10e1a1cdc23c81f71a91058e2be80450d323fc4386873708f207dc72389a90af23ee208cc063026a059408885b719b224c4544811908c6058c32e4165826a01140b24063826a018c196816d197e343c24585050af23442196c32d0676333c664831f046615f480f8ccc86770cec6a5848b0b4614142bc8d3c8677169418f848b0a0a0cea19ec57919590cee2bc8d390afa08cc80f8d3a865b0e8c69a85a5063e08bc6558d2f04662c342b5809d204e3364695901f00060af428981611a66129c25f81050fe605f42908d3080c704d4031409984620262031c045065a0cec51b85a3135215e4031433b95fe28da196c587146d0c963f28495109d04b6119812d0fb504d6088813483ef0b2480b81f7034904d609a83250b46167c6108bef091629445154325826a0c1c2458a370fd2231c1ea8bf5044b15dc5f64135826a0f5c1488a4c826b089409a846f064904d61eb8a5d0b6e28dc65c8ff1008e04d464f4313a1b214a2112c313065a1694112432d86260c942378a3717cd0c4e19685a50626122c1488a2b07ae29445fb432d84ba0c1c24585b7146e2fdc5f0831f045e401c5ee85710d510c1e51b8bde844b08941838c70864b28dc65f43138b4a333c613804504910c1e1eb8290860704bc6b74039832a25d401880388603419c348831f0c790bee23a8ff121ca01146708be106a2336217cc6130c990bde4738c7e85db434c74a42e99b3a2ffc4738ca70a1a367a05ac25120e6066c84680b506010b967458e8d0cee35ba16ec6990e1a127c75584111aed0b6e023804519510b5e069819485a33dcc7ba850d1a390b3e7448e8b0a1a335a0d9c1b30ca10b161628da6859b011429c42c591b23de215fc55b05b50ae60928dcc854f0f1c1e284a70872152a151c2cf11210a8621c8302853f370c18f8d9a8533239c69642858a4a3662131c5251ad9095e18f814c84a70c7c0b9423d83ba10141d2423b8f5e08ec80a403f83ba00fa11dd03f1fbe1b72102c70d0e6e1d520fccbf7037a34f20e7c2310b3e2154357908c830f00741c440bd819a02f20a6c59f0a9900760bf801c8027004c0ad410b8216056c0a680251d790536030814c82b700740fc810a81fb009472d401d8afe073c0c3801d040a056c444847521ca044411d8dd500aa359465a848b11ce15ec46680fc847722244d9415b8afe281c02386990476056c7e2423b92b21dc402386d706e215ec7dd4205839e044400e82050b0236e40b58dbd0b42015465588e71806357424585050af636d2102c187008e160411e41cf839e081411d82530afe36c2129c01d02d636cc6d682530b4235bc06780551952239c2bd8c01111e36a2129c16b1b6636b42d08a0a847f21d468f423b839e011c49041cf839e247400e41cf8afe081411d823f1b9a168c6e4878f07ea246c808903f039e35e434c8999008a120481e8cb4847f00ac509423b83f215ec10288bb04a241440e78a0b0475073e00e80cf20521c740e78188847735cc4478bfa840b07e42c08da70afe36e400e8dbb030e36f41028d71019e01548148caa840b36f42d085911fe21204022903d195507e611d818782d600760c3801d05e905364ea8a12828b168c2cf8d3e803b07e40a2801d029a046c1298da51b3e16844738100829b08fc0fc801d04a60444473888904a205346b38205193d0536088848b0299094e11f801d030e0ef44988a890a06136422785470222239c299423f828a07e44e7422b946e3432112c5a51c3d07e60a2804700023fc450484c5149905160a282251b3a061c00e8d9f0b36002c396800503f235b2084c001021108960a2801d030e002c39680d5000a08946e280ff195d08964ab88bb00e2354a0a2c187003a002c023800102123fc42bf802a820f167c2d28fc2820328dc653401d830e00740808d9f17fe041c3a78d97028a36942d083a10455041e00e8101030e367c5ff81071b4a16843d78fdf044a08ae2bf8da2844b12cc358857b1b35041e0c383bd0a0624c454484d90872113c216842f0ab6151c2a18ca7008a02c46b680cd020d05b62d28d1a828b24c40a28a8882131dc430e4101803a08aa043c37908c9007611281870212021c080816d047e11d46d6801d1ac108fe2d28db30492094c0fd416d8b4609746d5823f1b650406607831f0b4a09442c4810117f1021e28189311512136420e80871b5a302445d825c810f10e41de85a308f2113c7ec90810a8a13743258653010e301c4de8daa82130424112816d04ae21c46e74257875a32c451d8dc482db04241128187077a168c23c82511fb24204823905109ba095c7f880450afe098c657816d1b91098e12890510d6a08fc6b342578a0624c454483ad0e3a1364227841d0312151414b864b0ca6021c6af4255852e0ae211dc9590e760942043c59f010d08960c3809b008e25644db85ed0afe3efa0b6c00f0d81055e60c85191839051621c841d0f6d04260848187028a055c0cd8255044a05b412b42259b662a0c6d54157844a08ec14c8156847736ac2bf859f136636c2112ca89083a302c6d783d7074e1d747ef874d0afe37420a2ca21028905b61eb8299106e0d4424489a310ce267c0e187650ec212a42c48515201a0bec3624145808e05140c3810912b21a643b28723044a11e40b688cd09163ef410782f882db) (ReplayFast.packedGroup 6 0x434c21c83b28133025c2a9809700d6006400485251b4e16dc74280eb040e026441f80b106520a3c0cb8985016d0266191809881d700244c386df03320754044883f068e02f2058cd1d008a16dc742852505e6369c18a883e81330d2c05e406b8032002403580971a520c7c11c4097803200244ce4075851e298a035c01900120b3400c80450012294403184491f81018e2d2830080330064031806b18c62f9c02280110d32127c635406b80d600640318075012e02c45f589330132011c5ee40b180222fc411990d312620a845f04099802215f4499832d0b4614940758c0c812f011420580110d32127c4108c368117434c618407597d20114000860880d70064031806b002201d45fb831f02e62fc203ac06b0022011434c8075093e326a03ac5a508c101ae5f48c7d008a169418f9001042631da032cf491e9601cc7a740198032019403580750116011c0228ca68117004434c870d093e097a03ac9330af21cec045406b8032018c522401980ca0064031806b012e15f403a8047008a327c65881f7196501d62be80970022434c03a409792661cec19f804503f101ae0cd806b05b611b434c868d15821c3439186bb034206940dd82c9058615f46d88f911a4e2e6c5ce81b90b46084404b406b926601aa032c01900ca02640a98209008a32fc68b8d131a3212cc2f440998aee2774045cff104a201148398d150bf23442032c0630032059403280110116011404c80b10592093c56540b18022350c869859f0c2a338a04cc0450aee051416e81f5159a15ac1ba408b8022102c34c870d093e14c404590d31d55022e2bb82ed1262434c21c85171d39019603282db1262054421c808b198202646ad408b8536249418a808a80cb01946608e21008a24c42818e270fba10e4058904f0d923772032c9310a0610e40a88247008a3474691823300ca20bc4b3424785361a645588925062a14247458247093d054649884391a4a3ddc02280010a2e17b44b1408b85361a3435d86890d9a1a64395848d048e13cc4e480e1093e050409d81511b5a08c40458090848f000c34486cd0e56123412343579ef215dc7b8416582ca018c1ab80451a1a05b4687801121a608ec66a435782ca0cea159c59d101e1b920b2c16500220acc022873b21a618541a142dd813a08cc6a3900b19910ace0b2873b067d059600c806302ca01146948cc11a4a169439e416580c605920c6c4e302f905963378ff0820b3e245768f8c8033063408280190566011c02281648567018c00c8105031a08ac00886990e1a127c499825f8af2367c3ac8f62845734347a7823304be3d320c6c019020a018c0c68357008e01144998579117632c4656821d846615aa0c6c92112660b6a082c063003204140c68011043a011468d90d30afa335468a81d11a3108760318019020a0cea0c6c66f045505de225818d014e0dbc10e410580d6004439d8105067e14940fc8cb702ee32c20fcc4450e76004422585790afa0acc04e831f03de351469e8d4b03f21782159c2290466029c6a4863f044d05de119853e820b011419f40758022102c16e406b8cde05dc6948d23063e08cc80f857d1a4d006600c810500ea00440cd806b008e011404685411a1e344c653842d05663454300807312d101ae03a8208803301d400c8105002201ac0228d1b197e343c8698cd5004634442bb8d19087e3452035c0110d32127c035433b80323fc203ac10500ea0cea159c93105e204cc1bc858280eb0d5c022808d002224c428184390682167c15986010592089c03a8363062a027413d82330e620d4469784bb02910d8e328826502750ace2cf893108720acc07182c7112a0ddc2bb8ccd1a66082c1b143779a7211cc69542b38566434c67142b3926210e42bb835104660acc1bad0d319b50d061a08d2d198e0b1c25a836381de26d21abc0110d32127c20589b70022434c7514351a1a6337a1a0d0d319b90cee082833b0b3e004419f804506820d3c8698342869f00441029081208e1b721a1cce504a6337a1a0c0450b3e34d418f809d046634ba19fc01108161a64230849f21a63ab219dc33f008a0cea19fc0111a8a0c7c0b98d3e86771cec008840b0d3211848698ea8820b04140318a4506760cfc51d89311512140c691843907e621dc11987a70c9617dc3098d26867f3484022892086773dcc68e825f04663dd2082c0630cde04141154191a1a63a3a082c0630cde0644694831f08ea041411cc1731a450416823822f19520c7c0018d2304662c34813901f19ae0af469381610a26041425384bf128205f44b0419180c619bc0bbc0450d321c8c0bb8f8d0a1a3e4a0bbc045063e095c7ee82331f0d058e8698eb0826b167c2d18c8e823308cc1098789100a006c0c8406380c6058c08c8063026a05dc2be833f06762fd411c893317b90cfe612823912662fe219dcb2f146e168c196cc99047230220bbcbeb008a3fc42d18c828233018c08c816397ce305c245897918d1046609a80630232058c5fb8bf1063e08cc2be901f17e9058e02281630dae309a0b1c045091625e436b8c94823332140bb8bea80c7018c09a811902a6058c68a85a3142605964998ca682c7011434c84791c3226a42bc8f6282a7343c022800108923d6208cc1190afa058c0b28579065a0b24127900702a60942196cd49199a34ec2d182ba83ef))))) (q (q (q (ReplayFast.packedGroup 6 0xe601c81030002025a01cc03300020064004804101d602c40d0800921a624c42818541089e151c2ad813b024606e4044803903161af2081c0010455018e022806281a706ac1ac40c78332031c0904093801a076c06980930332075c3a140c78c5e0d3205cc00100d501060ec82ae807f077418c8405007e0c3c186859903ce0102019c001017201ac0a58001017201ac0198a4d001a2b341e58102817300cc0008e171c36167c05c8e1102220da483d8cbe817300cc0008e170b3e38647ec82331fb61eec06a8cbe806700cc00080c7029601aa019c001018e01ac08283cb14121284006819b159a2b2c29287af1fb20b247e78fdb022a053c6d6846d1b5e00cc6b78173017212342798a89019a0c540f7877f12d50456000806b079628240068acd025608cc07d81b1032e25d415a830d022a434c0a8ce8d0aee02d2095d0d31d15041639d8001018e01ac0068acd202a40141e58105025605cc18f819082573e3c1598f92818f031c095814b801a2672096c0fb1eb504ae0008097018f0004063800d02563d347a8859f04da215c354852509e6365c4688f49096a434c73a412b8796031e000822b0002006406389dd1fb23f6c0958d0f1eb214347ad412b8002002451b8a0b21a6335208cc51d093d041e0978d7a8207434c6ee40eb81d600060b5800081bb26b42d18a09149a167c14883d7191d024e00682d6806307741ac8030807f00fc11e407d864e0b7c146404d83621782019cdaf10ae356a00bc597012604aa000c0d120f60004156801715fe16ac001874905160af418a8033008a04b404a8e3e8067332411981a50296331a00bc07d0002005c2d580030e920af4019848b009a01144bc86b91f81013638f8d4a806734a43818f92802f005c03e80010b56000c0048033055a0a2c18a8749057a16942bc816d09161c7c69c850517e100ce2d28003001215e43a482bd01b9005e03e8001055a00cc0268ccf1c5638dc0228111002e002461383d714b237ac32489951c99013601980010b4a16ac001804d0aee040c71887031985040e0018749057a040c0228703132a391a081ccc902063332026c009060e28dc664821d198900ce03e8001009a041c0018009023215dc01985a30cde161c3038fc480670ab414583150e920af40b683c11a5200cc69a411980020ab403e804d020e0024001874905160c5415e8119008a05b40ac86b90b0e092464d41199a522fdc69e848b0c69041e2d58000809b01f400085a50b56000c0048749057a04642bb85a5055a0a2c18a8749057a05b408381508067122c0be87db0e1a411c1d8847b159213cc253820b196a00cc2b1804c82fb2fc42da8d4882db01140c9868e82a3347469181031a4d046606e810789161ebc7f890430f663f7c7e7804509e610740d28415046610e45f889bd1a5d03760cd84911fe201143d2407d800200442d5400183f201f40008aff03ee037451b8cce81bb1b5c02280dd1996330422584890f66107420b400180fa041c0fb8001008a093c5978d288003041c0008699089211e47e041078dae169403e8047008a041c6588bdd046615ac19e410780fa01140fb85a5020e08cc2bc8b2f17d215ac68f4107965e348a03ec331002201f412f807d066200442d281071fe201146608bdf145e2212083ce211836330c71881191c5d01f6198801100fa041c0228d4f1a6a352c2d1815082b31ae47c9407d8b4a0cc40088003047e05b436b8045049a05f40ea8d331a5e34c40b0823320a60564279843900f9075624581d51a9a16d45f9417d8b4a349c1018d1c82db0044001864905c60aa436b8047008a05f4123823902da32aa123c2e30c92000c0b68cb282fb0b8c32482db02db144c0b684bf02f908fe1238045047e08cc2d28251202a41cc83c8515034a0af4144828f04d20b4469687771a6109a623a904704a241e4134848b13320bea134c2cf084e3492123c6b9048d093602380450499097e7258ccf1c5612244bc8e44820f00043b282510cde041c2cf858712be3252127c0470a5d09366598cab17ba32d44338ca8848f169451b823f9a462fc469789c319bd08e624581d4842326441ce41f980120cc2063c009088a0fdc03b86e3054a0bfc2748269018d07de0088330832740047e782071632064a0eac5a5064a1f943f99053118e1fa43668493095a12a427a845707aa05c4270845908ba429c2a884250eee195414e88d68377034447341b98c4218dc48c41a18022146c1a3852313160eea0b6c83f02c209320b2c2330b990546694887f17ed049611f8be8823b01e406986bc81d701ac00c800901d605b4687800502223434396807119a903ae0358045067502c60048541011a0bc421682bf016102de26080e4806f112c468899b09e613fc01b874b08fd02c61dd83b908061192018c00903ba09d418c8975007200c41868992813300c44dc406b803201ac01d806b003202642db872d136100f600481dd04ea10144ba803100790266058806b0032002449884391fe201141a085b7008a24c421c872d001202642bb8351023a336a058c06b003202c42db872d06a902c6035801900121cb47f8804506860d3c69a8b0d1a5d026666c812519c501ae00c809900d615f405885b70012434c49982e48163006404c80090c8d026604b8a09013201ac04b8019146e348c11980091262) (ReplayFast.packedGroup 6 0x101c5f0401f808a12d403581b500e608cc3f381430e1a10f421d85550abe15942bb801f005a05ba00fc10f081a0af4144801f01da0a3c06f80db090e01a2039c8991a7d01ae02281f304490196832819b0d721a64380857706e60f7c3e54037a0ca0a1a014c1b5005100ce02a8e8e8063078c1374023800203d200cc00100ce3b3a000c0230af200640a5801900020f2c504400180e601ac0008031058a006400685a91f22026c6d84031806600640118093070e00341d6842f02ce23b4064807b040e00c401b82c9150a36e40448dbc806f3ec41178dba806300640068033085e008c81e88ed01260e1c0b380c900f6081c07286290a8a14040b4815507a60eb4153876b0eda1dc48408fdb200a41cc10286b7057205cc3ab831f02c5000603580330032008c049803700ca00047bc8f7504661c2419486d31d090006019802300d6006401b800d00e60004071907b0b521572000c001033600cc00c8023006e00340ed82ef043600c408f85a918f638a474682eb058e0432032c06b00660064011803700e601947bc8f7506ca02ca032c019001a434c00c800d0066008c0ed803100ca02040428207044d02160428e8f1d16022611980ae810b0b2400c800d040a12ec2b28149162e1cc453e8e2a810302047464037801a00da040cf99161a3e42039c00113ba0064006800100d601cc1428019001a000404580330032008c0498387001a0004217903d02aa209c0b3849b11da12041e98085019218a403d8439040e0f143b58fdb0d6e1a846d1407380d600cc00c8023001a000403980371e9101ce000801900e60f2c7a78f53046617b483986d90e1239d2039c019000201cc7a78f551ea60744523907a80e700640068023006e00ca035c577004500de81e882702ce126c099862901c9008e011801900d600dc020c08120f500de00c803701aa282201bc037004600641e580e700320f2c0cd803708da008c00690d3016900de03589330032008c006899d01aa1cec04882330139008e00c800d00020104011899d1e95008e00c8001008200344ee80230a4a1ebc1288d9f02363f3c83c8233118a0ba2011c00100d600644ee8041004600340cd899d1ea63d3c7a687af08ea08cc7e7904702f21a6c01b880280d7008c0cd85828083035400c40238afa008a01cc8e7089602fc0528177025227fa011c019006600e45268023011201ac039804111f6040a039c023007202240358019149a239c40b8233017101ae00c8033149a0eb403580d300e5022601c80230032000404488fb1c2102260118019006601ac04f4073949a031a01cc0730066008c00c8039079602dc020808911f6168c0734089806600640118041001a3ecc0e78dc0808300340208088816f008c00a80190092000405b403980e600e406e80230032239c08880ea81bb00cc00c802302aa01ac1e980dd01d23e841178db481d30064006800102e60a7c023811881bb3eec1178dc08073006401180150092000401c80b79e9604441c140398066000400c873b00460034035803880e702dc0398023003200341e580dd018e040c23c85250de603a447341038046039e00c800d0a4a2b3418140dd935a120c50440d3846600640068525159a034a063c019001a149406340d38a7e041a063cacd15d6001205bc019004600cc0068041016e0226073862d03ca17ec158811d070e19ac28180890ca102de01180730e7602dc1198033003201ac47380b98222027600c800d013a0c7c869875a816f00cc00c873b004601ac47380730222024600c800d159a04aa039c019004601cc04f88fb0121027e000801913ba003481e815509020f4c14280010032003451a90d304c50246000801913ba0034045c5251b2d01ce00c802311ce0444019801900d602fc00089dd001a01047a68f4f0ba608cc07d809f036210e4069406b885e40f424d861107fd008e2be8019004629340358c1d1c5a0f2c12e8e2280d700640118a4d079601ac0de8073017203ec71840738fba389471385931c4101ae0ab8c1a804715f401140398a4a366a011c01900460f2c01c8019001a037429285d71b5100e60118019079601ac0de809111760aec01c406b80320f2c05b8c0118f231cc4a68c768073066c2368da71b5a164c6d540238072006403583cb004601cc0458019079602e44d685d68173037412e408b80320f2c30083571efe08cc384893105423a1a039cc75164a3222011c08b016e00641e581bd001a02e4011812b00e613c483d408b80d600e404580b780320f2c06e85d6811700641e58601141231e463b8c730466092c384815080d700e40198019001a066c39d80c7051e035403580b7011611bc075c019001a3e141298f7e811700640068c8904a63232035c0330032066c00680c701aa0a3c01c808b037a03ac32183e900321cec00688f321a601aa075c1bd00321cec00690d300320034566896e817303ec7ba408b80321cec00680b9159a123c04540b98032003463e825318f102de4798fa080d73aa422d8eac80cb31f46178b0d18f100e600c80d5029600047a6806518c50066000806b0032000470b8a3b197d006605c8001007202dc4ee8019001203ac7ec8fdb133a00047a7850d1e9903ae0008019001234345978525194d02de01980010032025e22283390dc60fdc03b80b70bb9021e21480e5010d)) (q (ReplayFast.packedGroup 6 0x204504801107960684281893121a60d8c21c80bb136102060378581135a12cc0888659091641ec00288a9028a00242108c8680f726e4266886d01ed01ce0b58f0a80df168c2cf8f34803f15f400f406588ea411c7938e6706d60b2c41985ff0f2a222c30d86711e4901660008060808307cc36b40379cd616c451d8cd28053399c01b80291c9e39b449f907901aa334c0d687f11ce624cc6b540299cce00dc7368e6b005201bc1288e7320f20f2c4998cd309f235aa01bc0371cca399c73685a3008239bc02c8c2b0af239a433c8504808339947368e6b00ca010466940658b460da201bce671c9e39ac7368e65006e30ac2698064806f39b4732811111ce15e401b406f863e0254034c0d519a501962bc8e6880b31a0c0048097133a399201cc57d0067016401c8033001e434a019c0331e423c8c10783911b1e1c247018a051e5100ce03280691e6a3c542d1803280d3083c0348f1707ae09547044069852a255c2bb8e0480cb31644ab8c14807300e40328f211c0628142d88f2880cb00e40328f351c1228142d88f4080cb003c2d18065141639aa032c9570476376201cc05900723c847888e031cce315414b86b50916176a01cc0391cda3c5c62d89c31c1100e62d1806500723c52032c9571c0230546ec805b87ae19b202cc17f00b2016c6ab89571b21016e02d8f23097a3c8202dc09b144a3cd202cc12f0aee001c00280bf00b2028c09489ff00b60e54133835880b7087c1c6805a80b30164121838500b707841ac4059872a09841ac403998b200ce0198e06806f334c73588fd1cd100ce1288575052e122c50d805b0fd100b66ca80431a1100a6735859b1cd9006601b802d04a2414400c80290c9e237c0328d9e805328dc00c8029022200b401988e714262ffa019c019005a1da200cc019005204440168037165e28dc0398138805b00dc0148019005a284c01980730222239c60480fb0af22622019cff1008a07cc19e402d806e00a400c802d0222239c128905120e62cbc01981b50c9e226471f40339842307c119820f034a1ff40c4402d803200dc014802d002a04441289051165e15e40198333124638e2019c36d199207cc50685e7050500b651b8073165e2f7a014c059005a1de40198019033600a400380388053016401680370052318a016c0d500d2006403b802d006d016600c8037006606ec06a8ff10af200040cd839303d500ce00c8037146e00cc02c8d23046615e444d8d1e80b328dc03b857900020944828806f036e016448b406f942632b2019c03300de01ce0da85ac80df28dc2bc8bec806f0064000803700d7042c59780ca806f000401b80d5042d00de00080250469007e00080a080330064011825120a2044401b801f146e3d6410786e103f900de011801f003204440d1806b07b628dc7ec84dd08ea411c2af8111091605c41d887b30fd21aa422b850709a214ac01b820f113242540db868480d704440d18a371fb20c7423a9047061234d45528aa91986122c1d887b30fd21aa427984f509ee107422b84d1082a116469784390a9e059469685d307d9019e106865a806f0a64640401f803200dc00f806b00d20e8c50981ed1fe2046c0f980671ab101ae7f881eb036201ac23a806f0d660f4c218406f83da175c60b406b946e3fc40f98d11197e122c463895480d3284c080406788ea411c2458ac900ce15dc4738c0c80cf239c60240378032007c3d78fcf1fb23f6c06881a3006e239c2eb8c2104661f6c15e828d062a07fc1078c1e806f28dc00080d10f5e3f3c7ec8fdb0bae332411987db057a0a3418a827d03fd007e00082f48033006400f8779142600da032c23110aa06048464037803e00646ce80010216226451b81ed036e329c5ff88ed1b35007e00c801f142636ac000810b041e1124828907301a200040858189051e0a2415e87db1b59007e00c8a1301a200040858309003e3fc406a824e803f007c000810b0f1e1ebc02a81a320223f3c01b8caf11da301a01bc0010216083c44c8189051e0a2415e87db196223b40c3403383e63fc200fc01f0002042c3c790111b7e06dc1ef8892803f0004085889920ca262200cc0190046007c0198f490616291c0228d0d03da00dc6314033806601946328067008a07cc68788ed1ead019e7ac820f0f863d6a019c0cd0412000c0f987f700e20cac3d4401f81a2006600c801f006607b451b839e80cb06d40964033a0ca40a4016ca3703da2f9a00fc0190002019c7634019803e00640168f750466248c68e88e70d7e31ca016c02d0066239c032825120e601a43ed82bd0716144c0c6828880d307b463c406580ca03ec0da8c2f108a31ea032cf911d160a8c63c4033946e0c2412890731fb20c746938d291a4612cc1d082330cca05d407d88db07a6172c30d81b10ba2347a016c02d00de0c542bb803311ce0a1a019c033036e0ccc07d8d22805b00b4473806504a2068c3d7847520e629d453c8c2f18f23f7c82388db096a26ec4d0899908fe10f421d84d509ea1c62032c3091f2631f41198713041e3e32016c309141600b201bc1eb0f5e06c47ef8b030d6500ce0a38d1e805b00cc66b40198032007e00f80232052419401b8a37005900de51b906513662fd40da88991a85007e011902920ca0194022801f005b2fac0da88991a59007e0329065006e020c022801f19be) (ReplayFast.packedGroup 6 0x12040a9804f01ea15dc44f8ac5024d013e01483d3101a12040a985790e6e411c3ca804f0aee38d2027c0010af20f4c038880d09021cdc823847d01ea00a423d84ab02a61a642af82c70b0a044414b856101c20fac2858775212e1914027833682a702f40144127800237cc1848e3681db01c414b80f480e3006408880d100e203b407e85811e9103f60af802880e301c400c80fd01a2042606a80b319f503f62c080d501a2054a038c0710051026601480e3039a0d6404c403d8d2a00f206dc2c70119033614b807f80520b1c09640378d4a049c276880c805303340be8187000601fc01480130af600dc7538e9b0b023a4c06a89ef02ee3a943438099032500de014807f006e036c0be80e720f2160474c80d504ae336206dc17d01aa061c06d817119c5026629b809881b705f40c3807f006e036c2d98eb08133000c40481cd0131036e0228003021100a603f818702fa000c06d80010052051473840db80fe00dc07e82f501b6062a07ec07f01fa00a2046c297025901fe068818702fa3a0403f80191cc501fe06881710b0239da01bc18f02fa01640c5818d011a107406a80370b0201fc7498e951d22263c66c407f82fa01640c5818d006e02c40c3818f01aa064c0c88eab1d3a30dc03f8cde83273a9c66e8e9b186a01fe259807e8163035406880891012088c0468003016201b20c8c17d011a107406a8187023202d426e8477032205cc74f41918006077c477820704260f844048be0806f016401b817c831f05f402c857b006d061e0c3817d031e15fc01b418f830e05f4068857f01aa398c7398e6b0b66334a0c6c0131c9d062e068817f0026398c735895714c9061e00080fd81fa016400c80db830e27bc6f58de5041e112418f823301b5061e14b8a6312ae3aa20bec1111bba034473a817d1cca0004729829700b2298c747417d8afe16040888e8d02e63a120b8c003028905a639c85d3021a14442d74161808a239c67e415b802a05fc44c8577072504be068889681ff02cc68040ed82223c0206dd079020102f625a812080e7004c6ff406d82b620240e6868700d9019e70182971e05017626d811880570114015405b9e7a01cc78c805d1cde016c7a181691c15016e0398f190222017473780671e6e15f44738f2500b63172039c067001e0cc4785805d1cde019c06d8ebf0b623d1401c815d1e85019e07f8d0680bb036c75f80731e8a019c05e8f250ada04bc683820d00ba03b2097d0e51e3203344738c5d1c1621942bc8f2e817b019c05e8d07025e317478c83d70ec6055205ec1611e163d140be80af00bb061c114868b0156036c75f820d008a24fc0b8856f062a01740a080bc830f036c75f820d008a3d141cb877c82fb036c75f820d008a08dc3a389431e8505d683c80e680cf0334814806682c33d1406d8ebf1c16281479b407382c202bc0a7817500e6036c11b82710ec60d7a0bac16101b63afc05787f101aa341a0b0c0db1d7e058406681750e12341a0bac1191fb6030c18a851e81b7036c62e800902fa267478c40db81b63c940be8f190b7e05d206dc17d01b623442798763025505f61e5806682eb05f40ba8e6f030e00442be80f31e4905d60be88211e32044483d800500123174683857d1e4a05d479b417d82fa20840c3cf19022241ec033417d9e863d1473784b705ce3c2c19880110ec6037a033c0b31a0d00ae015806682ef00ac2b94065805601920bac02b062505ce01589b282e300ac80041478056051a0b6c02b04b905a601584b082cb00ac28241638056232a0afc02b141501c60158070818700ac06141598056133a0abc02b0c1d055601587e882a300ac31d414b805622420a4c02b03d5051601587f6822f00ac08b4143805626ea09dc02b074104e601585fe826b00ac38a413380561eca096c02b111504ae0159042824700ac419412180561aa208ec02b0ccd046e0159014823300ac7ec4115805616ea086c02b0b71041e0158640820b00ac2e4410380560802080c02b03fd03ee107821881ef00ac52e40f3805608ea076c391015d03ae4ac80ae81af0b2c25a89a70d26035c34e40e98056403a073c02b04a1037e015859081bb086c85440db815e034e0238084819f0bd475b40c980561b3a063c02b0921009e0e580cf05c2238c013828c813712dc04d409f9226027c60040c18056436a05fc02b0f5d02ee01588c6817312342f840b3808a0212057c0b3015e03546c640b7a02202d6015878e8167329451d8d90815f00ac2eb8d56814b00ac23a40a3891600ac3ec40a18056146200cc02b0031027e1eb83e11b51027625d82cb0181026e165860280f7072c0e6807b1011024e0158422812300ac2e9821308421d7a045c02b0d5902260e6815e810b00ac7f84081808a342a037c30d0622065a015c59f0b461cec02c8f350102004c0378a09079605142bf8045132a00aa037c73b00de16fc040c59f0b461cec02c89ad0b023cd2037c06f0002018439d406f8e7601bc040815b026a00240e6808513ba00142bf8537101216040cb802b135a02240d790b301aa04445044089851e0af413b88ad0e6d01b603689b8810b073400480f3000a14dc0cb827f050206bc0c781b2810301bc09a80810107004c00481cd039600147f78975032a065c13f8359216606ba040c06f0afe01bc2bd802b13ba16044d68013149a))) (q (q (ReplayFast.packedGroup 6 0x3c3a013c0270af23cca013c0030e82239c0b28c608043009c03d401f801e059a00bc00311cd00160028003803e000c0888017007600fc78d4003807e00ec00b801f1e7200ec00f8017000600b401b8f3f007a3d1a001c03b002e00b4001801f004201c401480e301a200fc1778ec101aa111479f83cd1e72342411080fb0ba6121404a827312d900fe2be80028077007c00b802d00e200a409c803f00b500b60018581003e0084001802d0afa3cc2016c02d003e008408880171e263ccc01bc367000500b600b801f004201c401482cb096e38140888f13000600ec796881b18ad005e2c0800381fa008400b802d1f42007c78f801302223dc4038800300c60354695402d8042007c07e80171e3e00b42bf8732805b008407e80170052038c0888f71003e3c7c0098e2d00e203540588d2b04d631fa00bc01f01fa01c401480e3002e1804016801300c900b60388029002e04e407e802d1f4a00b40148071002e0b2c25b8601006e007c07e802101c6000c79086870f7a38bc0218481077617ec14782770e62428c58b8c81013201b2021c01f01fa3c840148071059612dc3ca8b290f160a3c8518089162e320201fc029096e01c4090848102b100b60388029002e04e416584b7006e03f40918121025a186c240828f007e17ec7d54017802e03f4016801f129d005e00f80fd002e3c8c2bf8fac802f005c00f80fd00e2004c75b8f2112ae380a00bc01f01fa005c021857f1e41010e07e8fa6802f01c408d900502320c7401b803f051e09e418a8017006e000c02187270c9a194c2fa873f0d4d010e2e980fd0cc609940bc8105045210e405482371b75005e038811b200a00dc01f828f04f20c5409682bd0ba6046418e80210086005c33184130209005e01480e30006194430c853d002d010e10885f305f100de00f80fd02223c4402180fd00e200a425b813902c6048c06f8af501f100b607e8111005a3dd401b807100520574021c57f1ef100b601b802d002603f40388003007a03540318d2e807b01c403a803e805b03f4016801300e2000c0314037803e03f401e805b006e3c8201fc0030332065c103804c807b03f400f81111e223c8c038831f1e4202543398cff03a602ba01bc01f01fa01c41598e02805f004c75b402d81aa34b200fc02f005201c4016870501fa007c00080610cfe3b9a016c071005e03f4010801f0002033476e401f805e0084016801f006e0c2406d8c8d00e200a4017803701b6007c0168021108100de00f80010095007e016802f00e200a40008705004a007c0de8c48803f0004017802900e21c14012802d18921e1400f402f805e01c401482c7018d00b601d802c805f00b4000819b01fa00841bf802f036e00ec716402f8002032a016c02d00e200a41638021022200bc2ef8e22805f00b400081111be100b60388001005e0a5c016402f80fe01c2016c111042d008601085770052013c2bd802d000615e462a8e03021e01c407180d105de0dac793821b0596026c45780ed00de047a010c08d005200844cc8481101a0f4c4d08771011a000c0148021133212041bc83bb096a11fc279804f0af610b41b080ea804300a4010878b1fbe0142016c08d000600a4079802d0af2013c2bd8eb70af2013c2bd8071005203442bb8f2700ce058a016c08d0052038c01e4021811a15e4027857b019200b4010802f1d6e00fc62a402f8af6013c016805b0102032404680710052034400184b5006e00bc20286db007e10b41528ebb03920adc12284df0caa273201bc04f0af60084016805b010201c40148c1518b2109c47b86e4804315ec027802d00b602340148037096a00844cc86ed0902203470383d30cda382201bc57b009e15e4701857b009e00b402d80810af201c4014810f0556157c3f186e51e4100b6001808d0af2013c2bd80710052038c06880d7002a03a40ed8037005a380c087857705de0dac06e8f26805b00a404680d701d2000c00a804f0af601c401089990902015c40683bb06f210b404383d3069218ac04282d5015e00b4021809d197903a60648579009e15ec06740d7819215e4027857b019e00a4027857b000602342bc80e303b608f462a80e901662f92040c57b0af2013c79480d701d2020206bc57b009e03bc01485791e5201c406b85771e8d03be2bd804f1c1d03262bc804f0af601c40648f291e42281470140c9809e15ec07480ef1a16011406440ef809e15ec0748071063e051c6818a05197903a6046805700510326027857b00e212742bd804f142e3cea047ce0112ae3c52046c0fd0af6013c08885791e21013e047804f011a01c401482c7034a08cc40b408f9f9e02fa046c07100520b1c04684b5011e1c347e7817a811f00040468585011e00a4038810b058e12d407783c9087203440718153077a15ec0d28229015215dc09482ef043601fc06c88e4811f01c40148791058e12d407783c908a2054c26a808f0222227c06d87310e6e0fbc8518fcf208e1dcc07881a508fe272c3e4408d809e01c401482c70002161404680c881b701c414b87d300510326088804b1d9d013e06480710052036c02740c9800215e407a404f809e15e400080c901d237ca064c029096a0322074c0e909021b6c014857900e20b1c0a58c1a81d315e4074802902a6049c03882c714f9013e014857900e20b1c00083d3101a) (ReplayFast.packedGroup 6 0x2e0058015126632f412b8006801f04240058015025e0114023801d01aa01dc5f285791132070c680400b81aa0ef4014808d077a00a4005811b006a039c828820f03120a3c47086490c4e0af4684800702623412005c17f0036016c0118007077a00a402680a5208e42040738069028602f44d086dd087212041e9800b001e0ed44ac8037085210b400e80650801006e10780611bb2039c82880a5208e083c0a180bd096a10e423f84f3082a10740314011803e083c00d80a50236024c8238035051e189c0038011197a122c1d8803d026613cc02388e1083a007468282bd082a266c00a8131087234242bb80328023007c052908101ce22640158015002203ac00b8c1507ae060c4d08e0d050e3762008c015003e029482390e501ce09c42458999119a256400e801700220a1c615402b8146005c0bf802e803f006c0bf801f0056255c44c8cbd002e00be2bc837e8057007c00d8cfb002e0e8c2bc802e8037084c0158421014a046407380930182155c26e9051022a061417e825b00361baa015c0490056023400f402b81f60ef4022802b003a112c01f8229014e02ac02e805e807f0114210810303521c8c38d855721ca40442bc8a4b0756062406c8e048057108411b82d303d204dc015865f0f121c8c38d825908be439480883ab0312135417e81c707d900c62bc8e04805f3c1c78080871e0a134c6284023805e008c23380308047004c011893302160104042402380b2004c01783ad019e160c07d80230086012c0288735007e01e2018c01300b200c406780310026008c009805900820eb407d803d008500c601783ad0442004c4998097088a053c062803080870164043801f12660262020c059008e0074499816b005100be02c80130af200bc00a402380b2008a017c2f5077a05ac00fc17f002a00a4017808f003e02840b681731c0a15dc029403992ae3802017c02900da029487280b302fe005467d8073002e122c4668c5080530424011c015004600a465e8045136e381a014c023052e015a011c00f085e008c4ab86a300723ce2011c42f001e2a247038007041e112418f8215107a029483c8101008e0af48408229003a069c0798dd8803f0a5c0f840158052004c00a80b30081005601480130046005478880a31c05005601480130046380c0178f21041e005462a80e71132018407581c300b6184400f8f1e8083008c67f40218012020c010401fa07a007c0724029804e02140228029005a3472014c0a3005a02cc6614023802a008c0f68059190a027464040158052010c02c8001002a00640208edd00aa02a2020c059000201bc02080f480df00040cd8ee706ba005c0404043808601d400940438122010c78840298af6010c00a8017015a01d400c858516ba2d8467f8f111d6e380c022848b00de439401483aa815b15ec02180ad01223c42056c001002e010c02c80a91d9e37cc676848b12f23b7a054c0b31a6a21bc661405781f6024a008c0110032014c03a802d0161014e0098056802300440298019015202dc00986071bfe004c0678c1502323f6c00b8e09197a030c0568484816f15ec002800d001202dc5f2848b12f2316205bc009182902a6048857b18a9024600b80050012004c701848b005204ca008c0190022010c00b80050012004c75a8f0119fa05ac02680068023014c008857b18a500460458c5518a2004461e8091001e2f94022812f18b1024604580908023022c00880919fde03cc615408b804e004a029c0a90122022c05b80c700a6006462a811b006a0294840811909ba12cc5368a7102760f241ec83dd18b2083c44c8093037e07042c5858d022a04340ab860b066a14441ad40c78032317a05bc0a90122022c0298043002e02dc06380c907aa006407b8e0c8193006479340c78032031c67f8a411e41031e052904721ca420439083d5096610741e184390ef502de08c80e71fb6414400c8f0119fa067c06180ad851e0c54312408b80ea000462a8c5f096602b4045814518a502b60008011182a181c629409180260014013802d002600240bf80ad19062fac3118c730916024464040ad815a02c60598bf4815b029484083710f8e2fa2054c0a9015a00b400940ad8152005c00c8c568153006407f8013000a00240598bec80df1c8c38086fb033e030c03782fd065e0d4c120404f862a013a01dc14109e600ea04ec20f00320c7c10a883d0892052483c809b833a040202bc0b300ad02661c8801c811b01140974089805a348a043c0191e11007600e80ae80af015c62f408199fe34d40208d2a80ff039c0429073144607d4500407d805a02cc67e407b8292021203ac009000901c60088e2a80df0834081406d80323c02033cd29012a3e32032c5630c620d12031c1890bd604d2030c0b72175015e00b8d088007000c0b0405580060bda028c00300f9013e00180ac809b000c02a404b80060b62021c00320c900fe0018320807b000c08e403b800604f201bcd051a020a545f240338f02045c014ccff08423c82013c0110009001e00380b31a15001e06a8f1d004e3ca40148007006d00a606a8f1d004e3ca46308029006639ca014c03b01aa3c740138f2918c2034c05783d702763d1c14380271e520f5c09d80291e8d00de00190d311ce00dc739403b805a3b0a01bcc610067270c707402d800641ea014c0270066)) (q (ReplayFast.packedGroup 4 0x82002c00501660222002c00f001215ec002802d02ea0032002c57f005a178c00e8005063e01d400d801f8b02005200dc3bd003e006c04a8c76803b160403a8015003a007e69381250275007600d8c77009e025200dc0450d3210d448d84b31f1500167cc8d291f1a2e8c5cf806704260df449f83170636046c3e0907902d21eec877800500ea08b40388c7d21620a4c30f81c502260b04182400f805a2912004c0090af63d347a88f4b005a343408c80bf1fb63f7c3dd82290afe3d4c2c0801502a212cc15e86b1035e07346314009814a00b43e38d2500123302006cf7d1a3e095c0a6804f1f090026246829b001d00060048011000201f2004c011000202948728005001200340518e07182a32f42948421002a26040184011842e01ac07a400f81ce162413c83150aea04ac01d80e08017122c0b24007823640fc00383d3018210744cd400788960f4425386cb11a1000e05980031a0602cc0018e070006005c62c8b6b16d2046c81f80d51e2a122c07b83b1026604841f283e70a0e14ac37e4003801e002c008820f0036000c6298e0102d6056c0038f1b016a02e408c811b2022016c3e8803503120a3c78b862511c2199418a82bd0c1a2b0c083401b825e003e0058011007201b2005c1191fb6083c06a800f12ae002c05782d31c11) (q (ReplayFast.packedGroup 3 0x7ec13d81810135001600c8003800a000c0004005802605fc000c00701ea15f400280150af2001400a80070216000406a808b004a3af46798ef91dd2011400480771891002609f8018800f009c00040058002009c17a40018022000400280070af6160400a807501a6027c004801508f20554840848b17f2060c2bf8d6480133704604800b1ac1001e0028007000a00440008075005a15ec2bf801500120f5405a80f71fee00345ef89e7183d003605f8fdf0166060c6664009802a0294004848b02de1a62004c15501760f5c64540058022000400f83bd0af600142bf8009017e3f7c059802d024a1d346934009802e) (ReplayFast.packedGroup 0 0x800300f60014000800301ce41e42c4808500fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32685 : (runProg 6 (evenMask 217) (s32685,get4 s32685 0) p32685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h41 h50 h51 h57 h67 h74 h77 h85 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u105 := (R u41 Z2083 41)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s32685 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3868,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5731,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1858,Z6738,Z1858,Z1858⟩,⟨Z2999,(R Z7217 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z299,Z4920,Z299,Z299⟩,⟨Z1286,Z6006,Z1286,Z1286⟩,⟨Z2136,(R Z6851 u118 118),Z2136,Z2136⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7351,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z551,Z5202,Z551,Z551⟩,⟨(R u32 Z1431 32),(R Z6198 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u101 (R u77 Z2336 77) 101),Z6965,(R u101 (R u77 Z2336 77) 101),(R u101 (R u77 Z2336 77) 101)⟩,⟨Z3495,Z7578,Z3495,Z3495⟩⟩,⟨⟨Z894,Z5513,Z894,Z894⟩,⟨(R u32 Z1642 32),(R Z6516 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u115 (R u113 Z2617 113) 115),Z7085,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3675,Z7756,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4746,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5787,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1943,(R (R Z6760 u74 74) u119 119),Z1943,Z1943⟩,⟨Z3073,(R Z7248 u74 74),Z3073,Z3073⟩⟩,⟨⟨Z346,Z4965,Z346,Z346⟩,⟨Z1329,Z6062,Z1329,Z1329⟩,⟨(R (R Z2186 u74 74) u105 105),Z6885,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3331,Z7387,Z3331,Z3331⟩⟩,⟨⟨(R Z613 u74 74),Z5293,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1499,Z6260,Z1499,Z1499⟩,⟨(R u112 Z2386 112),(R Z6996 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3522,(R Z7600 u118 118),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5545,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z6566,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2692 49),Z7125,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3758,Z7786,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4779,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1195 u85 85),Z5857,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1996,Z6796,Z1996,Z1996⟩,⟨(R Z3127 u57 57),(R (R Z7284 u74 74) u118 118),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z382,Z5046,Z382,Z382⟩,⟨Z1364,Z6108,Z1364,Z1364⟩,⟨Z2233,(R Z6907 u74 74),Z2233,Z2233⟩,⟨Z3392,Z7499,Z3392,Z3392⟩⟩,⟨⟨Z671,Z5353,Z671,Z671⟩,⟨(R u96 Z1548 96),Z6366,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R Z7028 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3572,(R Z7629 u119 119),Z3572,Z3572⟩⟩,⟨⟨Z1004,Z5583,Z1004,Z1004⟩,⟨(R (R Z1786 u33 33) u51 51),Z6668,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2795,(R Z7159 u119 119),Z2795,Z2795⟩,⟨Z3810,(R (R Z7845 u118 118) u119 119),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4859,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1232 96),Z5958,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z6817,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3210 u118 118),Z7319,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5117,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1400,Z6160,Z1400,Z1400⟩,⟨(R u112 Z2273 112),Z6929,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3437,(R Z7535 u119 119),Z3437,Z3437⟩⟩,⟨⟨(R u77 Z761 77),Z5412,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1599 96),Z6415,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2476 112),(R (R Z7049 u74 74) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3637,Z7704,Z3637,Z3637⟩⟩,⟨⟨Z1037,Z5679,Z1037,Z1037⟩,⟨Z1828,Z6715,Z1828,Z1828⟩,⟨(R Z2892 u118 118),(R Z7182 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1098 21),Z5749,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1866,(R Z6744 u119 119),Z1866,Z1866⟩,⟨Z3018,(R (R Z7223 u74 74) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z308,Z4927,Z308,Z308⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z6016 u119 119),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u41 Z2144 41),(R Z6870 u119 119),(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3317,(R Z7357 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z562 u67 67),Z5217,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1445 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2351 48),Z6969,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3501,(R Z7584 u119 119),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5526,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z6532,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2646,(R Z7091 u119 119),Z2646,Z2646⟩,⟨Z3697,(R Z7760 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z180,Z4751,Z180,Z180⟩,⟨Z1148,Z5813,Z1148,Z1148⟩,⟨(R u101 Z1951 101),Z6765,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z3078,(R Z7255 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4981,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1338,Z6067,Z1338,Z1338⟩,⟨(R u41 Z2191 41),Z6891,(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3339,(R Z7391 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R u77 Z645 77),Z5309,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u77 Z1508 77),(R Z6276 u118 118),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2390 112),Z7000,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3528,Z7604,Z3528,Z3528⟩⟩,⟨⟨(R u115 Z969 115),Z5558,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6584 u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2742,Z7131,Z2742,Z2742⟩,⟨Z3763,(R Z7790 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z247,Z4805,Z247,Z247⟩,⟨(R Z1199 u119 119),Z5865,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z2014 101),(R Z6802 u119 119),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3147,(R (R Z7289 u74 74) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z404,Z5057,Z404,Z404⟩,⟨Z1375,Z6120,Z1375,Z1375⟩,⟨(R Z2239 u105 105),(R (R Z6913 u74 74) u119 119),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3397,Z7516,Z3397,Z3397⟩⟩,⟨⟨(R Z695 u13 13),Z5362,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1558 96),Z6380,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2437 112),(R Z7032 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3585,Z7688,Z3585,Z3585⟩⟩,⟨⟨Z1015,Z5610,Z1015,Z1015⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6680 u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2808 u51 51),(R Z7165 u118 118),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3821⟩⟩,⟨⟨⟨Z287,Z4868,Z287,Z287⟩,⟨(R u96 Z1241 96),Z5966,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),(R Z6834 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3234,Z7326,Z3234,Z3234⟩⟩,⟨⟨Z522,Z5148,Z522,Z522⟩,⟨Z1407,Z6168,Z1407,Z1407⟩,⟨(R u112 Z2281 112),Z6948,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3454,(R Z7553 u119 119),Z3454,Z3454⟩⟩,⟨⟨(R u77 Z766 77),Z5422,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1603 96),(R Z6429 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2481 112),Z7054,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3644,(R Z7725 u118 118),Z3644,Z3644⟩⟩,⟨⟨Z1041,Z5692,Z1041,Z1041⟩,⟨Z1834,Z6721,Z1834,Z1834⟩,⟨Z2962,(R Z7186 u74 74),Z2962,Z2962⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1103 21),Z5764,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1870,(R Z6748 u74 74),Z1870,Z1870⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7238 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z315,Z4936,Z315,Z315⟩,⟨Z1309,(R Z6034 u74 74),Z1309,Z1309⟩,⟨Z2154,(R Z6875 u118 118),Z2154,Z2154⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩,⟨⟨Z568,Z5237,Z568,Z568⟩,⟨(R u96 Z1456 96),(R Z6230 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2362 48),Z6986,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3509,Z7588,Z3509,Z3509⟩⟩,⟨⟨(R Z930 u81 81),Z5534,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1650 96),Z6548,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7102 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3704,(R Z7764 u119 119),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z184,Z4763,Z184,Z184⟩,⟨(R u21 Z1160 21),Z5825,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1959 101),Z6770,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z3092,(R (R Z7261 u74 74) u119 119),Z3092,Z3092⟩⟩,⟨⟨Z357,Z4998,Z357,Z357⟩,⟨Z1351,(R Z6084 u118 118),Z1351,Z1351⟩,⟨(R u41 Z2202 41),(R Z6897 u119 119),(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3357,Z7397,Z3357,Z3357⟩⟩,⟨⟨(R u77 Z651 77),Z5330,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1523 32),Z6286,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),Z7006,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3555,Z7621,Z3555,Z3555⟩⟩,⟨⟨Z989,Z5564,Z989,Z989⟩,⟨Z1753,Z6594,Z1753,Z1753⟩,⟨Z2749,Z7135,Z2749,Z2749⟩,⟨Z3769,Z7796,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z256,Z4820,Z256,Z256⟩,⟨(R u32 Z1209 32),Z5872,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z6807,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7309,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5067,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1381,Z6132,Z1381,Z1381⟩,⟨(R u48 Z2247 48),Z6918,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3420,Z7525,Z3420,Z3420⟩⟩,⟨⟨Z724,Z5376,Z724,Z724⟩,⟨(R u32 Z1573 32),Z6394,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2462 48),Z7036,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3616,Z7694,Z3616,Z3616⟩⟩,⟨⟨Z1023,Z5652,Z1023,Z1023⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6696 u119 119),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2840,Z7170,Z2840,Z2840⟩,Z3826⟩⟩,⟨⟨⟨Z291,Z4890,Z291,Z291⟩,⟨Z1254,Z5979,Z1254,Z1254⟩,⟨(R u112 Z2074 112),Z6838,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3260,Z7330,Z3260,Z3260⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5182,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1411,(R Z6180 u74 74),Z1411,Z1411⟩,⟨Z2292,(R Z6954 u118 118),Z2292,Z2292⟩,⟨Z3462,(R (R Z7557 u118 118) u119 119),Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5473,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),(R Z6436 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2485 112),Z7059,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3651,Z7735,Z3651,Z3651⟩⟩,⟨⟨(R u21 Z1051 21),Z5697,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1845,(R Z6727 u119 119),Z1845,Z1845⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7205 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨Z159,Z4736,Z159,Z159⟩,⟨Z1133,Z5776,Z1133,Z1133⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z6754 u74 74),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z3048 u121 121),(R (R Z7244 u74 74) u119 119),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z323 u3 3),Z4952,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1316,Z6046,Z1316,Z1316⟩,⟨Z2176,(R Z6879 u119 119),Z2176,Z2176⟩,⟨Z3325,Z7369,Z3325,Z3325⟩⟩,⟨⟨Z591,Z5254,Z591,Z591⟩,⟨(R u21 Z1475 21),Z6244,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2376 112),Z6990,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3515,Z7594,Z3515,Z3515⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5539,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z6560,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2680 u114 114),Z7119,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3733,Z7768,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4772,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1167,Z5840,Z1167,Z1167⟩,⟨Z1977,Z6777,Z1977,Z1977⟩,⟨Z3105,(R (R Z7279 u74 74) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z377,Z5020,Z377,Z377⟩,⟨(R Z1358 u74 74),Z6098,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2208,(R Z6901 u74 74),Z2208,Z2208⟩,⟨Z3380,Z7495,Z3380,Z3380⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z5336,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u32 Z1534 32),Z6350,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),(R Z7023 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3561,(R Z7625 u118 118),Z3561,Z3561⟩⟩,⟨⟨Z995,Z5575,Z995,Z995⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6656 u118 118),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R Z2756 u50 50),(R Z7141 u119 119),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3793,(R Z7838 u119 119),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z263,Z4839,Z263,Z263⟩,⟨(R u32 Z1218 32),(R Z5934 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),(R Z6813 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3181,(R Z7315 u118 118),Z3181,Z3181⟩⟩,⟨⟨Z478,Z5101,Z478,Z478⟩,⟨Z1389,(R Z6150 u118 118),Z1389,Z1389⟩,⟨(R u48 Z2255 48),Z6923,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3430,Z7529,Z3430,Z3430⟩⟩,⟨⟨(R Z746 u13 13),Z5404,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1578 32),Z6408,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2472 112),(R Z7042 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3620,(R Z7700 u118 118),Z3620,Z3620⟩⟩,⟨⟨Z1029,Z5662,Z1029,Z1029⟩,⟨Z1824,Z6708,Z1824,Z1824⟩,⟨Z2865,(R Z7175 u74 74),Z2865,Z2865⟩,Z3830⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4907,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5991,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R Z6844 u119 119),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7347,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z544,Z5193,Z544,Z544⟩,⟨(R u32 Z1419 32),(R Z6193 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2319 u13 13) u37 37),Z6958,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3488,(R Z7562 u119 119),Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5505,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z6494,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u115 (R u113 Z2604 113) 115),Z7066,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3656,Z7739,Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1058 21),Z5706,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z1853,(R Z6731 u74 74),Z1853,Z1853⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7211 u74 74) u119 119),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3869,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5739,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z1859,Z6739,Z1859,Z1859⟩,⟨Z3005,(R Z7218 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z300,Z4921,Z300,Z300⟩,⟨Z1292,Z6008,Z1292,Z1292⟩,⟨(R u41 Z2138 41),(R Z6852 u119 119),(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7352,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z557,Z5204,Z557,Z557⟩,⟨(R u32 Z1432 32),(R Z6200 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u101 (R u77 Z2341 77) 101),(R Z6966 u118 118),(R u101 (R u77 Z2341 77) 101),(R u101 (R u77 Z2341 77) 101)⟩,⟨Z3496,Z7579,Z3496,Z3496⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5514,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1643 96),(R Z6520 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R u115 Z2626 115) u119 119),Z7086,(R (R u115 Z2626 115) u119 119),(R (R u115 Z2626 115) u119 119)⟩,⟨Z3677,Z7757,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4747,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5788,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1946 u37 37),(R Z6761 u74 74),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z3074,(R Z7251 u74 74),Z3074,Z3074⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4969,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1333,Z6064,Z1333,Z1333⟩,⟨(R (R Z2187 u74 74) u105 105),Z6887,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3333,(R (R Z7388 u118 118) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z614 u74 74),Z5298,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u77 Z1502 77),Z6270,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2387 112),(R Z6997 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3524,(R Z7601 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5547,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1712,Z6567,Z1712,Z1712⟩,⟨(R u49 (R u21 Z2694 21) 49),Z7126,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3759,(R (R Z7787 u118 118) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4785,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5859,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2001 u37 37),Z6797,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R Z3130 u57 57),(R (R Z7285 u74 74) u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z386,Z5053,Z386,Z386⟩,⟨Z1371,Z6114,Z1371,Z1371⟩,⟨(R Z2236 u105 105),(R Z6908 u74 74),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3393,Z7500,Z3393,Z3393⟩⟩,⟨⟨(R Z692 u13 13),Z5357,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1549 96),Z6367,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R Z7029 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3575,Z7630,Z3575,Z3575⟩⟩,⟨⟨Z1005,Z5585,Z1005,Z1005⟩,⟨(R (R Z1787 u3 3) u33 33),Z6672,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2796,Z7162,Z2796,Z2796⟩,⟨Z3813,(R Z7847 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z284,Z4861,Z284,Z284⟩,⟨(R u96 Z1235 96),Z5960,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),Z6829,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3211,Z7321,Z3211,Z3211⟩⟩,⟨⟨Z512,Z5128,Z512,Z512⟩,⟨Z1402,Z6162,Z1402,Z1402⟩,⟨(R u112 Z2275 112),Z6930,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3439,Z7536,Z3439,Z3439⟩⟩,⟨⟨(R u77 Z763 77),Z5414,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1600 96),Z6416,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2477 112),(R Z7050 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3639,(R Z7719 u119 119),Z3639,Z3639⟩⟩,⟨⟨Z1038,Z5681,Z1038,Z1038⟩,⟨Z1830,Z6717,Z1830,Z1830⟩,⟨Z2946,(R (R Z7183 u74 74) u118 118),Z2946,Z2946⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1100 21),Z5751,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1867,Z6745,Z1867,Z1867⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7224 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z309,Z4929,Z309,Z309⟩,⟨(R (R Z1305 u81 81) u121 121),Z6020,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u41 Z2145 41),Z6872,(R u41 Z2145 41),(R u41 Z2145 41)⟩,⟨Z3318,(R Z7358 u119 119),Z3318,Z3318⟩⟩,⟨⟨(R Z563 u67 67),Z5225,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1446 96),(R (R Z6220 u74 74) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2352 48),Z6970,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3503,Z7585,Z3503,Z3503⟩⟩,⟨⟨Z920,Z5528,Z920,Z920⟩,⟨(R u96 Z1647 96),Z6534,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2647,Z7094,Z2647,Z2647⟩,⟨Z3699,(R Z7761 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z181,Z4754,Z181,Z181⟩,⟨(R u21 Z1149 21),Z5815,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1954 101),Z6766,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z3080,(R Z7256 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z353,Z4984,Z353,Z353⟩,⟨Z1340,Z6078,Z1340,Z1340⟩,⟨(R u41 Z2193 41),Z6892,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3341,(R Z7393 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u77 Z647 77),Z5312,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u77 Z1511 77),(R Z6278 u119 119),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2402 48),Z7003,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3531,(R Z7618 u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u115 Z971 115),Z5560,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6588 u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2743,(R Z7132 u118 118),Z2743,Z2743⟩,⟨Z3764,(R Z7791 u119 119),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z249,Z4812,Z249,Z249⟩,⟨(R (R Z1200 u85 85) u119 119),Z5868,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u101 Z2016 101),Z6803,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7291 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z405,Z5058,Z405,Z405⟩,⟨Z1376,Z6126,Z1376,Z1376⟩,⟨Z2240,(R Z6914 u74 74),Z2240,Z2240⟩,⟨Z3399,(R Z7517 u118 118),Z3399,Z3399⟩⟩,⟨⟨Z697,Z5367,Z697,Z697⟩,⟨(R u96 Z1559 96),(R Z6384 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2453,(R Z7033 u119 119),Z2453,Z2453⟩,⟨Z3613,Z7691,Z3613,Z3613⟩⟩,⟨⟨Z1017,Z5624,Z1017,Z1017⟩,⟨(R u115 Z1797 115),(R Z6684 u118 118),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R Z2809 u51 51),(R Z7166 u118 118),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3823⟩⟩,⟨⟨⟨Z288,Z4875,Z288,Z288⟩,⟨(R u96 Z1244 96),Z5974,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),(R Z6835 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3250,(R Z7327 u118 118),Z3250,Z3250⟩⟩,⟨⟨Z531,Z5150,Z531,Z531⟩,⟨Z1408,(R Z6170 u74 74),Z1408,Z1408⟩,⟨(R u112 Z2285 112),Z6949,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3455,Z7554,Z3455,Z3455⟩⟩,⟨⟨Z775,Z5424,Z775,Z775⟩,⟨(R u96 Z1604 96),(R Z6431 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2482 112),Z7055,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3645,(R Z7728 u119 119),Z3645,Z3645⟩⟩,⟨⟨(R u21 Z1045 21),Z5693,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1842,Z6722,Z1842,Z1842⟩,⟨Z2965,(R Z7187 u74 74),Z2965,Z2965⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3883,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u21 Z1105 21),Z5767,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1899 101),(R Z6750 u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u115 Z3030 115),(R Z7239 u74 74),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z316,Z4940,Z316,Z316⟩,⟨Z1310,(R Z6036 u74 74),Z1310,Z1310⟩,⟨Z2155,(R Z6876 u118 118),Z2155,Z2155⟩,⟨Z3322,(R Z7365 u118 118),Z3322,Z3322⟩⟩,⟨⟨Z579,Z5248,Z579,Z579⟩,⟨(R u96 Z1458 96),Z6238,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2363 48),(R Z6987 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3510,Z7591,Z3510,Z3510⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5536,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1651 96),(R Z6550 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7103 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3706,(R Z7765 u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z185,Z4767,Z185,Z185⟩,⟨(R u21 Z1161 21),Z5827,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1963,Z6773,Z1963,Z1963⟩,⟨Z3094,(R Z7262 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z359,Z5001,Z359,Z359⟩,⟨(R Z1354 u74 74),(R Z6086 u119 119),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u41 Z2203 41),Z6898,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3359,Z7490,Z3359,Z3359⟩⟩,⟨⟨(R u77 Z657 77),Z5332,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u32 Z1531 32),Z6288,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),Z7007,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3557,Z7622,Z3557,Z3557⟩⟩,⟨⟨Z991,Z5565,Z991,Z991⟩,⟨Z1756,Z6596,Z1756,Z1756⟩,⟨Z2750,Z7136,Z2750,Z2750⟩,⟨Z3771,(R (R Z7833 u118 118) u119 119),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z257,Z4825,Z257,Z257⟩,⟨(R u32 Z1210 32),Z5874,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6808,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3158,Z7310,Z3158,Z3158⟩⟩,⟨⟨Z471,Z5068,Z471,Z471⟩,⟨Z1382,Z6136,Z1382,Z1382⟩,⟨(R u48 Z2248 48),Z6919,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3424,(R Z7526 u118 118),Z3424,Z3424⟩⟩,⟨⟨Z741,Z5381,Z741,Z741⟩,⟨(R u32 Z1574 32),Z6396,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2463 48),(R Z7037 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3617,Z7695,Z3617,Z3617⟩⟩,⟨⟨Z1025,Z5655,Z1025,Z1025⟩,⟨Z1818,(R Z6698 u119 119),Z1818,Z1818⟩,⟨Z2841,Z7171,Z2841,Z2841⟩,Z3827⟩⟩,⟨⟨⟨Z292,Z4900,Z292,Z292⟩,⟨Z1255,Z5986,Z1255,Z1255⟩,⟨(R u112 Z2076 112),Z6839,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3261 u119 119),Z7331,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z539,Z5189,Z539,Z539⟩,⟨Z1412,(R Z6182 u74 74),Z1412,Z1412⟩,⟨Z2295,(R Z6955 u119 119),Z2295,Z2295⟩,⟨Z3463,(R Z7559 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5480,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z6440,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2487 112),Z7062,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3652,(R Z7736 u118 118),Z3652,Z3652⟩⟩,⟨⟨(R u21 Z1052 21),Z5701,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1846,Z6728,Z1846,Z1846⟩,⟨Z2985,(R Z7206 u74 74),Z2985,Z2985⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z160,Z4737,Z160,Z160⟩,⟨Z1138,Z5777,Z1138,Z1138⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6755 u74 74),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z3052,(R Z7245 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z326 u3 3),Z4955,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1317,Z6048,Z1317,Z1317⟩,⟨Z2179,(R Z6880 u119 119),Z2179,Z2179⟩,⟨Z3326,(R Z7383 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z600,Z5271,Z600,Z600⟩,⟨(R u21 Z1477 21),Z6250,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2377 112),Z6991,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3517,Z7595,Z3517,Z3517⟩⟩,⟨⟨Z936,Z5540,Z936,Z936⟩,⟨(R u96 Z1655 96),Z6561,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2682 49),Z7122,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3735,(R Z7782 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4774,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1168,Z5842,Z1168,Z1168⟩,⟨Z1983,Z6778,Z1983,Z1983⟩,⟨Z3108,(R Z7281 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z378,Z5028,Z378,Z378⟩,⟨(R Z1359 u74 74),(R Z6102 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2209,(R Z6903 u74 74),Z2209,Z2209⟩,⟨Z3384,(R Z7496 u118 118),Z3384,Z3384⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5337,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u32 Z1535 32),Z6351,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),Z7025,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3563,(R Z7626 u118 118),Z3563,Z3563⟩⟩,⟨⟨Z997,Z5576,Z997,Z997⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6660 u119 119),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R Z2757 u50 50),Z7143,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3794,(R Z7839 u119 119),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z267,Z4843,Z267,Z267⟩,⟨(R u32 Z1219 32),(R Z5938 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),(R Z6814 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3184,(R Z7316 u119 119),Z3184,Z3184⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5105,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1390,(R Z6154 u119 119),Z1390,Z1390⟩,⟨(R u48 Z2259 48),Z6926,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3433,Z7530,Z3433,Z3433⟩⟩,⟨⟨(R Z747 u13 13),Z5405,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1579 32),Z6410,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2473 112),(R Z7043 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3632,(R Z7701 u119 119),Z3632,Z3632⟩⟩,⟨⟨Z1030,Z5668,Z1030,Z1030⟩,⟨Z1825,Z6712,Z1825,Z1825⟩,⟨Z2866,(R Z7177 u74 74),Z2866,Z2866⟩,Z3831⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4911,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5992,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z6846,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7348 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z545,Z5194,Z545,Z545⟩,⟨(R u32 Z1420 32),(R Z6194 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u101 Z2329 101),Z6960,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3489,(R Z7563 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5507,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1631 32),Z6498,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7067,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3658,Z7740,Z3658,Z3658⟩⟩,⟨⟨(R u21 Z1062 21),Z5707,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1854,Z6732,Z1854,Z1854⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7213 u74 74),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3872,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5740,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z1860,Z6742,Z1860,Z1860⟩,⟨Z3006,(R Z7221 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z302,Z4922,Z302,Z302⟩,⟨(R Z1301 u81 81),(R Z6012 u118 118),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u41 Z2141 41),Z6855,(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7353,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z559 u67 67),Z5207,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1437,(R Z6210 u74 74),Z1437,Z1437⟩,⟨(R u48 Z2349 48),(R Z6967 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3498,Z7582,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5521,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z6524,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2628,Z7089,Z2628,Z2628⟩,⟨Z3680,Z7758,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z178,Z4749,Z178,Z178⟩,⟨(R (R Z1146 u85 85) u118 118),Z5801,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1948 u37 37),(R Z6762 u74 74),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z3075,(R (R Z7252 u74 74) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4971,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1335,Z6065,Z1335,Z1335⟩,⟨(R Z2188 u74 74),Z6888,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3335,(R Z7389 u118 118),Z3335,Z3335⟩⟩,⟨⟨Z616,Z5299,Z616,Z616⟩,⟨(R u77 Z1504 77),Z6272,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2388 112),Z6998,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3525,Z7602,Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5548,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z6580,Z1723,Z1723⟩,⟨(R u49 (R u21 Z2699 21) 49),Z7127,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3760,(R Z7788 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4789,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5861,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z2004 101),Z6800,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z3131 u57 57),(R (R Z7286 u74 74) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z401,Z5055,Z401,Z401⟩,⟨Z1373,Z6116,Z1373,Z1373⟩,⟨(R Z2237 u105 105),(R Z6911 u74 74),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3394,Z7512,Z3394,Z3394⟩⟩,⟨⟨(R Z693 u13 13),Z5359,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1556 96),Z6368,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2435 112),(R Z7030 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3578,Z7631,Z3578,Z3578⟩⟩,⟨⟨Z1009,Z5586,Z1009,Z1009⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6674 u118 118) u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2797,(R (R Z7163 u118 118) u119 119),Z2797,Z2797⟩,⟨Z3816,(R Z7851 u119 119),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z285,Z4862,Z285,Z285⟩,⟨(R u96 Z1236 96),(R Z5962 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),Z6830,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3222,Z7322,Z3222,Z3222⟩⟩,⟨⟨Z518,Z5132,Z518,Z518⟩,⟨Z1403,Z6164,Z1403,Z1403⟩,⟨(R u112 Z2279 112),Z6931,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3451,Z7537,Z3451,Z3451⟩⟩,⟨⟨(R u77 Z764 77),Z5416,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1601 96),Z6426,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2479 112),(R Z7051 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3641,(R (R Z7723 u118 118) u119 119),Z3641,Z3641⟩⟩,⟨⟨Z1039,Z5684,Z1039,Z1039⟩,⟨Z1831,Z6718,Z1831,Z1831⟩,⟨Z2958,(R (R Z7184 u74 74) u119 119),Z2958,Z2958⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1101 21),Z5752,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1868,Z6746,Z1868,Z1868⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7225 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z310,Z4932,Z310,Z310⟩,⟨(R (R Z1306 u81 81) u121 121),Z6026,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u41 Z2146 41),Z6873,(R u41 Z2146 41),(R u41 Z2146 41)⟩,⟨Z3319,Z7360,Z3319,Z3319⟩⟩,⟨⟨(R Z564 u67 67),Z5229,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1451 96),(R Z6224 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2360 48),Z6982,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3505,Z7586,Z3505,Z3505⟩⟩,⟨⟨Z923,Z5529,Z923,Z923⟩,⟨(R u96 Z1648 96),Z6536,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2648,Z7097,Z2648,Z2648⟩,⟨Z3701,(R Z7762 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z182,Z4758,Z182,Z182⟩,⟨(R u21 Z1152 21),Z5816,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1955 101),Z6768,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z3081,(R Z7259 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z354,Z4992,Z354,Z354⟩,⟨Z1342,Z6080,Z1342,Z1342⟩,⟨(R u41 Z2200 41),Z6895,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3351,(R Z7394 u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u77 Z648 77),Z5313,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1514 u85 85),(R Z6280 u119 119),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2403 48),(R Z7004 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3533,(R Z7619 u119 119),Z3533,Z3533⟩⟩,⟨⟨(R u115 Z980 115),Z5562,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1749,Z6590,Z1749,Z1749⟩,⟨Z2744,(R Z7133 u119 119),Z2744,Z2744⟩,⟨Z3765,(R Z7792 u119 119),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z251,Z4816,Z251,Z251⟩,⟨(R u32 Z1203 32),Z5870,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u101 Z2018 101),Z6804,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7292 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5063,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1377,Z6128,Z1377,Z1377⟩,⟨(R Z2241 u105 105),(R Z6915 u74 74),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3412,(R Z7518 u119 119),Z3412,Z3412⟩⟩,⟨⟨(R u77 Z706 77),Z5372,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1560 96),(R Z6388 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2456 48),Z7034,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3614,(R Z7692 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z1018,Z5641,Z1018,Z1018⟩,⟨(R u115 Z1799 115),(R Z6688 u118 118),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R Z2810 u51 51),(R Z7168 u119 119),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3824⟩⟩,⟨⟨⟨Z289,Z4884,Z289,Z289⟩,⟨(R u96 Z1247 96),Z5977,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6836,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3258 u119 119),(R Z7328 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5164,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1409,(R Z6172 u74 74),Z1409,Z1409⟩,⟨(R u112 Z2286 112),Z6950,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3456,Z7555,Z3456,Z3456⟩⟩,⟨⟨Z777,Z5450,Z777,Z777⟩,⟨(R u96 Z1605 96),(R Z6432 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2483 112),Z7057,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3647,(R Z7729 u119 119),Z3647,Z3647⟩⟩,⟨⟨(R u21 Z1046 21),Z5694,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1843,Z6725,Z1843,Z1843⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7202 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1114,Z5774,Z1114,Z1114⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z6751 u74 74),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z3044,(R Z7242 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z320,Z4942,Z320,Z320⟩,⟨Z1313,Z6038,Z1313,Z1313⟩,⟨Z2156,(R Z6877 u118 118),Z2156,Z2156⟩,⟨Z3323,(R Z7366 u119 119),Z3323,Z3323⟩⟩,⟨⟨Z588,Z5252,Z588,Z588⟩,⟨Z1466,Z6240,Z1466,Z1466⟩,⟨(R u48 Z2364 48),(R Z6988 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3512,(R Z7592 u118 118),Z3512,Z3512⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5537,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),(R Z6552 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7105,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3708,Z7766,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z186,Z4768,Z186,Z186⟩,⟨(R u21 Z1163 21),Z5834,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1968,(R Z6774 u118 118),Z1968,Z1968⟩,⟨Z3103,(R Z7263 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z360,Z5014,Z360,Z360⟩,⟨(R Z1356 u74 74),Z6092,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u41 Z2204 41),Z6899,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3375,Z7491,Z3375,Z3375⟩⟩,⟨⟨(R u77 Z660 77),Z5334,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1532 32),Z6292,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),Z7008,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3559,(R (R Z7623 u118 118) u119 119),Z3559,Z3559⟩⟩,⟨⟨Z992,Z5573,Z992,Z992⟩,⟨(R (R Z1759 u97 97) u114 114),Z6598,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2754,Z7139,Z2754,Z2754⟩,⟨Z3773,(R Z7835 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z261,Z4828,Z261,Z261⟩,⟨(R u32 Z1215 32),(R Z5887 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z6809,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3163,Z7311,Z3163,Z3163⟩⟩,⟨⟨Z472,Z5074,Z472,Z472⟩,⟨Z1385,Z6146,Z1385,Z1385⟩,⟨(R u48 Z2253 48),Z6921,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3427,(R Z7527 u119 119),Z3427,Z3427⟩⟩,⟨⟨Z742,Z5389,Z742,Z742⟩,⟨(R u32 Z1575 32),Z6397,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2465 48),(R Z7039 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3618,Z7696,Z3618,Z3618⟩⟩,⟨⟨Z1027,Z5657,Z1027,Z1027⟩,⟨Z1821,(R Z6700 u119 119),Z1821,Z1821⟩,⟨Z2843,Z7172,Z2843,Z2843⟩,Z3828⟩⟩,⟨⟨⟨Z293,Z4903,Z293,Z293⟩,⟨(R (R Z1275 u9 9) u17 17),Z5989,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u41 Z2084 41),Z6842,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨(R Z3262 u119 119),Z7343,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z541,Z5191,Z541,Z541⟩,⟨(R u32 Z1414 32),(R Z6184 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u41 Z2301 41),Z6956,(R u41 Z2301 41),(R u41 Z2301 41)⟩,⟨Z3465,(R Z7560 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5493,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1627 32),Z6444,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7063 u118 118),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3653,(R Z7737 u119 119),Z3653,Z3653⟩⟩,⟨⟨(R u21 Z1056 21),Z5702,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1847,Z6729,Z1847,Z1847⟩,⟨Z2991,(R Z7209 u74 74),Z2991,Z2991⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨Z161,Z4741,Z161,Z161⟩,⟨(R Z1142 u85 85),Z5778,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1924,(R Z6758 u74 74),Z1924,Z1924⟩,⟨Z3054,(R Z7246 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z334,Z4960,Z334,Z334⟩,⟨Z1323,Z6050,Z1323,Z1323⟩,⟨(R (R Z2184 u74 74) u105 105),Z6882,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3327,(R Z7384 u119 119),Z3327,Z3327⟩⟩,⟨⟨Z601,Z5277,Z601,Z601⟩,⟨Z1479,Z6254,Z1479,Z1479⟩,⟨(R u112 Z2378 112),Z6992,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3519,Z7596,Z3519,Z3519⟩⟩,⟨⟨Z941,Z5541,Z941,Z941⟩,⟨(R u96 Z1656 96),Z6563,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2686 49),(R Z7123 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3741,(R Z7783 u119 119),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4775,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1180,Z5849,Z1180,Z1180⟩,⟨Z1994,Z6793,Z1994,Z1994⟩,⟨Z3109,(R Z7282 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z379,Z5042,Z379,Z379⟩,⟨Z1360,(R Z6104 u74 74),Z1360,Z1360⟩,⟨Z2224,(R Z6904 u74 74),Z2224,Z2224⟩,⟨Z3385,(R Z7497 u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z5339,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1546 96),Z6362,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),Z7026,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3564,(R Z7627 u119 119),Z3564,Z3564⟩⟩,⟨⟨Z999,Z5581,Z999,Z999⟩,⟨Z1765,Z6664,Z1765,Z1765⟩,⟨(R Z2759 u50 50),Z7144,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3799,(R (R Z7843 u118 118) u119 119),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4848,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1221 32),Z5954,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),Z6815,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3205 u118 118),Z7317,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5106,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1394,(R Z6156 u119 119),Z1394,Z1394⟩,⟨(R u48 Z2261 48),(R Z6927 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3434,Z7533,Z3434,Z3434⟩⟩,⟨⟨(R Z748 u13 13),Z5406,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1580 32),Z6413,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2474 112),(R Z7044 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3633,Z7702,Z3633,Z3633⟩⟩,⟨⟨Z1031,Z5669,Z1031,Z1031⟩,⟨Z1826,Z6713,Z1826,Z1826⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7178 u74 74),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3832⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4915,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1281,Z5994,Z1281,Z1281⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z6847,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7349 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z548,Z5196,Z548,Z548⟩,⟨(R u32 Z1424 32),(R Z6195 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u101 (R u77 Z2330 77) 101),Z6961,(R u101 (R u77 Z2330 77) 101),(R u101 (R u77 Z2330 77) 101)⟩,⟨Z3491,Z7565,Z3491,Z3491⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5508,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1632 32),Z6500,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u115 (R u113 Z2615 113) 115),Z7082,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3660,(R Z7754 u118 118),Z3660,Z3660⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5724,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1856,Z6734,Z1856,Z1856⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7214 u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5742,Z1095,Z1095⟩,⟨Z1865,(R Z6743 u118 118),Z1865,Z1865⟩,⟨Z3009,(R (R Z7222 u74 74) u118 118),Z3009,Z3009⟩⟩,⟨⟨Z303,Z4923,Z303,Z303⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z6014 u119 119),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u41 Z2143 41),(R Z6869 u118 118),(R u41 Z2143 41),(R u41 Z2143 41)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7356,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z560 u67 67),Z5211,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1444 96),(R Z6212 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2350 48),Z6968,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3500,(R Z7583 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5524,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z6528,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2645,(R Z7090 u118 118),Z2645,Z2645⟩,⟨Z3688,(R (R Z7759 u118 118) u119 119),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z179,Z4750,Z179,Z179⟩,⟨(R Z1147 u118 118),Z5810,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1950,(R Z6763 u74 74),Z1950,Z1950⟩,⟨Z3077,(R (R Z7253 u74 74) u119 119),Z3077,Z3077⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4974,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1337,Z6066,Z1337,Z1337⟩,⟨Z2189,Z6890,Z2189,Z2189⟩,⟨Z3337,(R Z7390 u118 118),Z3337,Z3337⟩⟩,⟨⟨(R Z617 u74 74),Z5302,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1505,(R Z6274 u118 118),Z1505,Z1505⟩,⟨(R u112 Z2389 112),Z6999,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3527,Z7603,Z3527,Z3527⟩⟩,⟨⟨Z967,Z5550,Z967,Z967⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6582 u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2736,Z7128,Z2736,Z2736⟩,⟨Z3761,(R Z7789 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4799,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5862,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 Z2007 101),(R Z6801 u118 118),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3141,(R (R Z7288 u74 74) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z403,Z5056,Z403,Z403⟩,⟨Z1374,Z6118,Z1374,Z1374⟩,⟨(R Z2238 u105 105),(R (R Z6912 u74 74) u118 118),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3395,Z7513,Z3395,Z3395⟩⟩,⟨⟨(R Z694 u13 13),Z5360,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1557 96),Z6378,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2436 112),(R Z7031 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3579,Z7632,Z3579,Z3579⟩⟩,⟨⟨Z1014,Z5597,Z1014,Z1014⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6676 u118 118) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2807,(R Z7164 u118 118),Z2807,Z2807⟩,Z3820⟩⟩,⟨⟨⟨Z286,Z4867,Z286,Z286⟩,⟨(R u96 Z1238 96),(R Z5964 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),Z6833,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3223,Z7323,Z3223,Z3223⟩⟩,⟨⟨Z519,Z5137,Z519,Z519⟩,⟨Z1406,Z6166,Z1406,Z1406⟩,⟨(R u112 Z2280 112),Z6946,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3452,Z7538,Z3452,Z3452⟩⟩,⟨⟨(R u77 Z765 77),Z5417,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1602 96),Z6428,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2480 112),(R Z7052 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3642,(R Z7724 u118 118),Z3642,Z3642⟩⟩,⟨⟨Z1040,Z5686,Z1040,Z1040⟩,⟨Z1833,Z6720,Z1833,Z1833⟩,⟨Z2959,(R Z7185 u74 74),Z2959,Z2959⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1102 21),Z5760,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1869,Z6747,Z1869,Z1869⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7226 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z314,Z4933,Z314,Z314⟩,⟨Z1307,Z6030,Z1307,Z1307⟩,⟨Z2153,(R (R Z6874 u118 118) u119 119),Z2153,Z2153⟩,⟨Z3320,Z7361,Z3320,Z3320⟩⟩,⟨⟨Z567,Z5234,Z567,Z567⟩,⟨(R u96 Z1452 96),(R Z6228 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2361 48),Z6983,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3506,Z7587,Z3506,Z3506⟩⟩,⟨⟨Z926,Z5533,Z926,Z926⟩,⟨(R u96 Z1649 96),Z6546,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7098,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3703,(R Z7763 u119 119),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z183,Z4760,Z183,Z183⟩,⟨(R u21 Z1159 21),Z5824,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u101 Z1957 101),Z6769,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z3082,(R (R Z7260 u74 74) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z356,Z4996,Z356,Z356⟩,⟨Z1348,(R Z6082 u118 118),Z1348,Z1348⟩,⟨(R u41 Z2201 41),(R Z6896 u118 118),(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3352,Z7395,Z3352,Z3352⟩⟩,⟨⟨(R u77 Z650 77),Z5329,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1520 32),Z6284,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2404 48),(R Z7005 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3553,Z7620,Z3553,Z3553⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5563,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1751,Z6592,Z1751,Z1751⟩,⟨Z2748,Z7134,Z2748,Z2748⟩,⟨Z3767,(R Z7793 u119 119),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z255,Z4817,Z255,Z255⟩,⟨(R u32 Z1206 32),Z5871,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2028 u119 119),Z6805,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7307,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u65 Z446 65),Z5065,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z6130,Z1380,Z1380⟩,⟨Z2242,(R Z6916 u74 74),Z2242,Z2242⟩,⟨Z3418,Z7522,Z3418,Z3418⟩⟩,⟨⟨(R Z723 u74 74),Z5375,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1561 96),Z6392,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2457 48),Z7035,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3615,(R Z7693 u119 119),Z3615,Z3615⟩⟩,⟨⟨Z1021,Z5649,Z1021,Z1021⟩,⟨(R u115 Z1808 115),(R Z6692 u119 119),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R Z2813 u51 51),(R Z7169 u119 119),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3825⟩⟩,⟨⟨⟨Z290,Z4889,Z290,Z290⟩,⟨Z1250,Z5978,Z1250,Z1250⟩,⟨(R u112 Z2071 112),Z6837,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3259 u119 119),Z7329,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5177,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1410,(R Z6178 u74 74),Z1410,Z1410⟩,⟨(R u112 Z2287 112),Z6953,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3460,Z7556,Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5453,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),(R Z6434 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2484 112),Z7058,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3649,Z7730,Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1050 21),Z5696,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1844,(R Z6726 u118 118),Z1844,Z1844⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7204 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨Z158,Z4733,Z158,Z158⟩,⟨Z1121,Z5775,Z1121,Z1121⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z6753 u74 74),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u115 Z3045 115),(R (R Z7243 u74 74) u118 118),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R Z321 u3 3),Z4946,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1315,Z6040,Z1315,Z1315⟩,⟨Z2162,(R Z6878 u119 119),Z2162,Z2162⟩,⟨Z3324,Z7368,Z3324,Z3324⟩⟩,⟨⟨Z590,Z5253,Z590,Z590⟩,⟨(R u21 Z1471 21),Z6242,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2375 112),Z6989,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3514,(R Z7593 u119 119),Z3514,Z3514⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5538,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),(R Z6554 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u115 Z2664 115),Z7118,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3710,Z7767,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z187,Z4769,Z187,Z187⟩,⟨(R u21 Z1164 21),Z5837,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z1976 u118 118),(R Z6775 u119 119),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3104,(R Z7264 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z366,Z5015,Z366,Z366⟩,⟨(R Z1357 u74 74),Z6094,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u41 Z2205 41),Z6900,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3378,Z7492,Z3378,Z3378⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z5335,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u32 Z1533 32),Z6349,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),(R Z7022 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3560,(R Z7624 u118 118),Z3560,Z3560⟩⟩,⟨⟨Z993,Z5574,Z993,Z993⟩,⟨(R (R Z1761 u97 97) u114 114),Z6600,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R Z2755 u50 50),(R Z7140 u118 118),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3774,(R Z7836 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z262,Z4831,Z262,Z262⟩,⟨(R u32 Z1216 32),Z5930,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),Z6812,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3180,Z7314,Z3180,Z3180⟩⟩,⟨⟨Z475,Z5078,Z475,Z475⟩,⟨Z1388,Z6148,Z1388,Z1388⟩,⟨(R u48 Z2254 48),Z6922,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3428,Z7528,Z3428,Z3428⟩⟩,⟨⟨(R Z745 u13 13),Z5391,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1577 32),Z6399,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2471 48),(R Z7040 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3619,Z7699,Z3619,Z3619⟩⟩,⟨⟨Z1028,Z5659,Z1028,Z1028⟩,⟨Z1822,Z6704,Z1822,Z1822⟩,⟨Z2844,(R Z7174 u74 74),Z2844,Z2844⟩,Z3829⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4904,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5990,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R u41 (R Z2104 u33 33) 41) u57 57),(R Z6843 u118 118),(R (R u41 (R Z2104 u33 33) 41) u57 57),(R (R u41 (R Z2104 u33 33) 41) u57 57)⟩,⟨Z3264,Z7344,Z3264,Z3264⟩⟩,⟨⟨Z542,Z5192,Z542,Z542⟩,⟨(R u32 Z1418 32),(R Z6192 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u41 Z2307 41),Z6957,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨Z3467,(R Z7561 u119 119),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5498,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z6448,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z7064 u119 119),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3654,Z7738,Z3654,Z3654⟩⟩,⟨⟨(R u21 Z1057 21),Z5704,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1848,Z6730,Z1848,Z1848⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7210 u74 74) u118 118),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4745,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5785,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1942,(R (R Z6759 u74 74) u118 118),Z1942,Z1942⟩,⟨Z3061,(R Z7247 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z335,Z4961,Z335,Z335⟩,⟨Z1327,Z6058,Z1327,Z1327⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6884 u74 74),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3328,Z7386,Z3328,Z3328⟩⟩,⟨⟨(R Z612 u74 74),Z5284,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u21 Z1484 21),Z6258,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2385 112),Z6995,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3521,Z7599,Z3521,Z3521⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5543,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z6565,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z7124 u119 119),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3756,Z7785,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4778,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1191,Z5852,Z1191,Z1191⟩,⟨Z1995,Z6795,Z1995,Z1995⟩,⟨Z3115,(R (R (R Z7283 u74 74) u118 118) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z380,Z5043,Z380,Z380⟩,⟨Z1362,Z6106,Z1362,Z1362⟩,⟨Z2225,(R Z6906 u74 74),Z2225,Z2225⟩,⟨Z3388,Z7498,Z3388,Z3388⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z5342,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1547 96),Z6365,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R (R Z7027 u118 118) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3566,(R Z7628 u119 119),Z3566,Z3566⟩⟩,⟨⟨Z1002,Z5582,Z1002,Z1002⟩,⟨Z1770,Z6665,Z1770,Z1770⟩,⟨Z2790,(R Z7158 u118 118),Z2790,Z2790⟩,⟨Z3800,(R (R Z7844 u118 118) u119 119),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4849,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1229 96),Z5956,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z6816,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3208 u118 118),Z7318,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5107,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1399,Z6158,Z1399,Z1399⟩,⟨(R u112 Z2269 112),(R Z6928 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3436,(R Z7534 u118 118),Z3436,Z3436⟩⟩,⟨⟨Z749,Z5407,Z749,Z749⟩,⟨(R u32 Z1582 32),Z6414,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2475 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3635,Z7703,Z3635,Z3635⟩⟩,⟨⟨Z1036,Z5671,Z1036,Z1036⟩,⟨Z1827,(R Z6714 u74 74),Z1827,Z1827⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7179 u74 74),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3842⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4916,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1283,Z5996,Z1283,Z1283⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z6850,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7350,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z550,Z5198,Z550,Z550⟩,⟨(R u32 Z1426 32),(R Z6196 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u101 Z2335 101),Z6962,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3493,Z7566,Z3493,Z3493⟩⟩,⟨⟨Z883,Z5511,Z883,Z883⟩,⟨(R u32 Z1633 32),Z6512,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7084,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3672,(R Z7755 u119 119),Z3672,Z3672⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5728,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1857,Z6737,Z1857,Z1857⟩,⟨(R Z2998 u114 114),(R Z7216 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32685 ok32685)
