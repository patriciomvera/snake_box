import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36771 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3457357) (lf 137452107808782) (lf 548869)) (node (lf 32439284441139) (lf 7895990173451506008088) (lf 9003074085033454960744) (lf 32439284441139)) (node (lf 1712209) (lf 7600977402648716738632) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 141302814277706) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12080873624) (lf 3473785) (lf 8707610890496253411364) (lf 12080873624)) (node (lf 1515577) (lf 7600833263271384809500) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 141296371580936) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360888) (lf 8560027915313891016712) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270365) (lf 1117004865827602499) (lf 945863685028069414) (lf 270365)) (node (lf 4228243487) (lf 7379508369780556333096) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 107762945277974) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 738672804676943884) (lf 3162371) (lf 3162371))) (node (node (lf 163831125229612) (lf 7896044212248988041232) (lf 129755526299722) (lf 163831125229612)) (node (lf 12101532535098593321030) (lf 8043681230626878980140) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1908901) (lf 1062940778772611105) (lf 1908901) (lf 1908901)) (node (lf 3162407) (lf 130849266286604) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92919001391241) (lf 3359067) (lf 1071972167417741326) (lf 92919001391241)) (node (lf 11363716799950966136868) (lf 8043600154838469885976) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432081) (lf 9371900864724097204300) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 1157560359734657128) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171548823) (lf 3441023) (lf 107763145981988) (lf 118208171548823)) (node (lf 16711622837) (lf 8855274910680699322396) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 13154656268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139654890217690) (lf 7748434226463977652232) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 99517413531813) (lf 6346364587667236257808) (lf 1071947978161864742) (lf 99517413531813)) (node (lf 516129) (lf 9297996775047603634216) (lf 516129) (lf 516129)) (node (lf 6376087583) (lf 801730902282879012) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 90164919828492) (lf 3514795) (lf 3514795))) (node (node (lf 90673421238059478307602444) (lf 8043483061248158040088) (lf 1099008064604766316) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 9372080991117006307372) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598065704) (lf 891810593559330866) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391789) (lf 1126029657402867724) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42333143932933) (lf 3309923) (lf 8781388851895389683734) (lf 42333143932933)) (node (lf 65424767508531) (lf 7600977376260437671960) (lf 65424767508531) (lf 65424767508531)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 107761266425864) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12416393353) (lf 1143993478645571600) (lf 945846087204814884) (lf 12416393353)) (node (lf 16845856947) (lf 7822176178857304195102) (lf 16845856947) (lf 16845856947)) (node (lf 14564384969) (lf 137449758998540) (lf 14564384969) (lf 14564384969)) (node (lf 139104664395965) (lf 945830694042025992) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26940786663461) (lf 9371648630159615164432) (lf 1062957276145221682) (lf 26940786663461)) (node (lf 1548449) (lf 8043744278822639026216) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 1044925280483049505) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 1098969576328445964) (lf 3457297) (lf 3457297))) (node (node (lf 4228243471) (lf 8855148807692109463576) (lf 8781596043866528170054) (lf 4228243471)) (node (lf 12249052440094493458444) (lf 9371765743541136310324) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68726792233005) (lf 13154394186) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506487) (lf 945846087204503566) (lf 3506487) (lf 3506487)))) (node (node (node (lf 44531361898509) (lf 3482023) (lf 1071964473520930838) (lf 44531361898509)) (node (lf 135802102669479) (lf 6198817663272125448220) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 141303216980001) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 1125974681820708872) (lf 2039929) (lf 2039929))) (node (node (lf 1279072875734892573) (lf 1080958476085649452) (lf 9224416962136467374116) (lf 1279072875734892573)) (node (lf 16980091067) (lf 7822320294045380313118) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 108862456250382) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889967) (lf 9076870015751124008968) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104447402149) (lf 6641602564839673528336) (lf 1125997771565383730) (lf 128104447402149)) (node (lf 116561924391109) (lf 6862999537914772619308) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105567) (lf 801731996492808225) (lf 2105567) (lf 2105567)) (node (lf 3440925) (lf 129755526299660) (lf 3440925) (lf 3440925))) (node (node (lf 3288702993) (lf 9150341748868272947224) (lf 1126015363751493706) (lf 3288702993)) (node (lf 61029271330891) (lf 9371900852629469298742) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826438094895) (lf 108862456283206) (lf 69826438094895) (lf 69826438094895)) (node (lf 3260743) (lf 1107976775717404686) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 2483134469) (lf 3490127) (lf 1071965570347876366) (lf 2483134469)) (node (lf 102816619602099) (lf 9297942723055982067736) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 9150512912042392404040) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 135250735710282) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 116560313417880) (lf 3244411) (lf 9224119724561060380708) (lf 116560313417880)) (node (lf 8120639543) (lf 7379481341585722294300) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 1157559253780561928) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 9076536749378697986056) (lf 2056315) (lf 2056315))) (node (node (lf 1319069) (lf 1080980466318344259) (lf 1098986072358944806) (lf 1319069)) (node (lf 12819325103) (lf 8043591156435308150824) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 945844442500841494) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 891795194289242124) (lf 3227907) (lf 3227907))) (node (node (lf 19998916654) (lf 9371864802941729341456) (lf 137452107808842) (lf 19998916654)) (node (lf 114912455614661) (lf 8855355984270085161004) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007237) (lf 1071947978161569825) (lf 2007237) (lf 2007237)) (node (lf 3309863) (lf 1062964968028782604) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92369178460297) (lf 3318163) (lf 1099005860212703246) (lf 92369178460297)) (node (lf 12685058227) (lf 7379535382582227583000) (lf 12685058227) (lf 12685058227)) (node (lf 1728595) (lf 9372026965513663807564) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 1157560360003092588) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 117658348617879) (lf 684626312694005776) (lf 1071964474460454948) (lf 117658348617879)) (node (lf 1531963) (lf 7600977378459460927516) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 141300532297740) (lf 1777753) (lf 1777753)) (node (lf 138555311210682) (lf 107761266933768) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1368103) (lf 6198808649475800924176) (lf 8707809049979369701414) (lf 1368103)) (node (lf 466977) (lf 7896107275837910876200) (lf 466977) (lf 466977)) (node (lf 8523604047) (lf 141300398850084) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 1071946878649925644) (lf 3211529) (lf 3211529))) (node (node (lf 1062952877965025444) (lf 6198817661073102192664) (lf 1126030761880666222) (lf 1062952877965025444)) (node (lf 8560262142083443753096) (lf 7600896323561772761134) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016073) (lf 1044932980890206258) (lf 16712016073) (lf 16712016073)) (node (lf 3359023) (lf 1126035154961088524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9887797121271134814221) (lf 3260777) (lf 7305658333195195957270) (lf 9887797121271134814221)) (node (lf 65425170161715) (lf 8855364980474223640600) (lf 65425170161715) (lf 65425170161715)) (node (lf 1531287651155116117) (lf 9150666044325327929434) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1684415537923153974) (lf 1044909887320064008) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 12550660253) (lf 756691603313459230) (lf 1098968476817113124) (lf 12550660253)) (node (lf 4094124077) (lf 7379472335485979164702) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 141297310679054) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345000124) (lf 1125974681821200392) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 26940786663433) (lf 6641539514444890226704) (lf 891810587720859698) (lf 26940786663433)) (node (lf 2105529) (lf 9371927866530652176424) (lf 2105529) (lf 2105529)) (node (lf 778273) (lf 1157554857613033508) (lf 778273) (lf 778273)) (node (lf 3227927) (lf 891810587452260364) (lf 3227927) (lf 3227927))) (node (node (lf 91277957943850287122137102) (lf 6346436649659320827928) (lf 9224416980828165046342) (lf 91277957943850287122137102)) (node (lf 120960239378628) (lf 8855355988668131672116) (lf 120960239378628) (lf 120960239378628)) (node (lf 1639378441399271468) (lf 141302815031400) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3506491) (lf 1098968476816801806) (lf 3506491) (lf 3506491)))) (node (node (node (lf 82209907429036952849072136) (lf 3277173) (lf 1044917583901966358) (lf 82209907429036952849072136)) (node (lf 135801968418983) (lf 7526983236581629083676) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587159) (lf 88519812956168) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295513) (lf 882787999463686152) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14832607389) (lf 1116988373153112110) (lf 9224434976534976888868) (lf 14832607389)) (node (lf 12684992669) (lf 7600977379558972555294) (lf 12684992669) (lf 12684992669)) (node (lf 14967070931) (lf 141302814277646) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099733975230) (lf 91262015356940) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128105521160359) (lf 7600833256674315042832) (lf 9224416969833048768562) (lf 128105521160359)) (node (lf 1468216364308684866) (lf 7822230229749414133804) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105565) (lf 107763280912422) (lf 2105565) (lf 2105565)) (node (lf 3359007) (lf 137452107808780) (lf 3359007) (lf 3359007))) (node (node (lf 7583703057) (lf 6641602569237720039448) (lf 1108013059601662026) (lf 7583703057)) (node (lf 61028197523471) (lf 7822320309438543102010) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740299874350) (lf 1044943973859000390) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3408201) (lf 97861501337614) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 22541129293829) (lf 3293523) (lf 115454224449550) (lf 22541129293829)) (node (lf 12483723443) (lf 7600869289869380583448) (lf 12483723443) (lf 12483723443)) (node (lf 5436416017) (lf 9298239987019668127816) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464107210014928) (lf 1157552661676752978) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 47832447000599) (lf 3391869) (lf 7748434241857140441124) (lf 47832447000599)) (node (lf 8120639529) (lf 8855220867485170778140) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 88520752545804) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 7748380183268449107976) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29140078370853) (lf 1117024657037197379) (lf 8560181054193896308774) (lf 29140078370853)) (node (lf 12819292319) (lf 7896026211044618059816) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1157560354231730198) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 1071939182068416524) (lf 3293443) (lf 3293443))) (node (node (lf 3020201997) (lf 6198808653873847435288) (lf 1098993770953605202) (lf 3020201997)) (node (lf 128107132035271) (lf 8855364991469339918380) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1098969579348983846) (lf 1908841) (lf 1908841)) (node (lf 3506473) (lf 1126015363751493644) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900812294652559497) (lf 3473761) (lf 6125057705276382412822) (lf 900812294652559497)) (node (lf 16443154611) (lf 7600959361861928157208) (lf 16443154611) (lf 16443154611)) (node (lf 1522266157712302146) (lf 8855392031758801862734) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16712114357) (lf 1157562559160598638) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 819734301515366416) (lf 891802891139465252) (lf 1253401)) (node (lf 8254873651) (lf 9372026939125384740892) (lf 8254873651) (lf 8254873651)) (node (lf 5973401625) (lf 127554154201100) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366109) (lf 1071964472581406728) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 161631833489447) (lf 7379400270195359711248) (lf 8781695105466144456742) (lf 161631833489447)) (node (lf 96718788214909369626001440) (lf 8855355982071061905448) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 1157533966891794468) (lf 14967070927) (lf 14967070927)) (node (lf 3293453) (lf 801731996492808204) (lf 3293453) (lf 3293453))) (node (node (lf 1062952877965025444) (lf 6715326495137909162008) (lf 1044943972181033030) (lf 1062952877965025444)) (node (lf 1486237360156401730) (lf 7822320302841473335342) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 136905372803241) (lf 1157555958064201778) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277107) (lf 82468338319374) (lf 3277107) (lf 3277107)))) (node (node (node (lf 43433863553039) (lf 3244397) (lf 8781397859094644441110) (lf 43433863553039)) (node (lf 65425170161703) (lf 7896161310237346398232) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007206611) (lf 9372063002007264231514) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672183) (lf 1107960283042775048) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14698373277) (lf 1134993975838007326) (lf 8707809048879858073636) (lf 14698373277)) (node (lf 4094074909) (lf 6715398556030482104350) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 91262015512590) (lf 16711884953) (lf 16711884953)) (node (lf 69827243729007) (lf 9076743914961557405704) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57727112224777) (lf 7526983229984559317008) (lf 9076689894855773044786) (lf 57727112224777)) (node (lf 9445588753034933305504) (lf 9372062974519473537064) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761889) (lf 1157555957124677668) (lf 761889) (lf 761889)) (node (lf 3375385) (lf 1062947375842476044) (lf 3375385) (lf 3375385))) (node (node (lf 1071961176731410598) (lf 6862945483724127797272) (lf 9076870049835984470086) (lf 1071961176731410598)) (node (lf 1062970472298815684) (lf 9372080995515052818484) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16980484301) (lf 130855038099566) (lf 16980484301) (lf 16980484301)) (node (lf 3408193) (lf 107763279904782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 114359947894920) (lf 3252619) (lf 1125982378402594838) (lf 114359947894920)) (node (lf 135802505322647) (lf 9371657643955939688476) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003847) (lf 738678858701897736) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943320) (lf 8781325793804024987656) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10551960966121102950414) (lf 927841584031490102) (lf 7305712385186817523750) (lf 10551960966121102950414)) (node (lf 1564735) (lf 7379472340983537303592) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 141303753916430) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 4966170636) (lf 1056895) (lf 1056895))) (node (node (lf 128104984289417) (lf 9150359758868735950864) (lf 1044943978355294278) (lf 128104984289417)) (node (lf 117661570236615) (lf 9150395803058917769260) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777825) (lf 91270270238758) (lf 1777825) (lf 1777825)) (node (lf 3490079) (lf 1062958370958917644) (lf 3490079) (lf 3490079))) (node (node (lf 16174686383) (lf 7895981166252251250712) (lf 1126034055449444426) (lf 16174686383)) (node (lf 131405666967751) (lf 9298059835337991585850) (lf 131405666967751) (lf 131405666967751)) (node (lf 139654084813006) (lf 1157555959406379078) (lf 139654084813006) (lf 139654084813006)) (node (lf 3539273) (lf 108864805060622) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 40134926016521) (lf 3424597) (lf 135247849668622) (lf 40134926016521)) (node (lf 64324987412517) (lf 7527091320773662916632) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 7896134317226884448332) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 1157554862176436328) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033067543) (lf 3539325) (lf 9002812838871671652388) (lf 1252047979033067543)) (node (lf 12416639129) (lf 9371765730346996776988) (lf 12416639129) (lf 12416639129)) (node (lf 122609976533143) (lf 141298250317836) (lf 122609976533143) (lf 122609976533143)) (node (lf 1702429936633724986) (lf 9076545756577952743432) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1315079681447624741) (lf 1144050653250650179) (lf 9076689888258703278118) (lf 1315079681447624741)) (node (lf 17114325151) (lf 7379535391378320605224) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 747687708901818404) (lf 1826911) (lf 1826911)) (node (lf 3375365) (lf 747687700647411724) (lf 3375365) (lf 3375365))) (node (node (lf 7315234829) (lf 7379400274593406222360) (lf 1071984267817238632) (lf 7315234829)) (node (lf 128106595147913) (lf 9150666019036560490540) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 1125991174495322145) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244331) (lf 1108013059601661964) (lf 3244331) (lf 3244331)))) (node (node (node (lf 24740957921293) (lf 3162467) (lf 738672807227195414) (lf 24740957921293)) (node (lf 16443154597) (lf 8855337958876459368472) (lf 16443154597) (lf 16443154597)) (node (lf 119861130461395) (lf 9298239990318203011150) (lf 119861130461395) (lf 119861130461395)) (node (lf 16443416757) (lf 74767730311176) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330573028833030774792) (lf 954842291477438480) (lf 8781541981979301953572) (lf 10330573028833030774792)) (node (lf 16845873339) (lf 6641584558137745408030) (lf 16845873339) (lf 16845873339)) (node (lf 8120901705) (lf 130852689133580) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245757) (lf 891787497976676360) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11678318759) (lf 7895909104260166680592) (lf 891820490304831538) (lf 11678318759)) (node (lf 1564833) (lf 8855364989270316662824) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 141298250629156) (lf 17114587351) (lf 17114587351)) (node (lf 3260687) (lf 945847186716147724) (lf 3260687) (lf 3260687))) (node (node (lf 7449485359) (lf 7600770210677578252312) (lf 1107994367903744070) (lf 7449485359)) (node (lf 59929625469003) (lf 9298086850338686091310) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 108864805806150) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 801730896981164046) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1216014783430770703) (lf 3342703) (lf 107762206457878) (lf 1216014783430770703)) (node (lf 101717107957927) (lf 9371927857734559154200) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416787) (lf 9372081028500401651824) (lf 16443416787) (lf 16443416787)) (node (lf 139654621749430) (lf 801715503818194952) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 119859250970780) (lf 918826688061136936) (lf 9224317882944665042980) (lf 119859250970780)) (node (lf 8389107741) (lf 7379535385880762466334) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 97867339808782) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457138711704186634747998) (lf 9003056017858387312648) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 89464347826477860678565896) (lf 9297870661063897497616) (lf 1062947375842672690) (lf 89464347826477860678565896)) (node (lf 117111747322053) (lf 7600842279266732589100) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194915959185433296928) (lf 1157559255659610148) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490073) (lf 108864805060620) (lf 3490073) (lf 3490073))) (node (node (lf 130854635823270) (lf 7822176175558769311768) (lf 1062964968028782666) (lf 130854635823270)) (node (lf 44535523139599) (lf 8043681236124437119030) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 141303754555510) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 1044926379994693646) (lf 3522881) (lf 3522881)))) (node (node (node (lf 12147990681) (lf 3375481) (lf 7305658340891777351716) (lf 12147990681)) (node (lf 9076653869361651925142) (lf 7895963154052764991516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907479) (lf 107762945163272) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775554793) (lf 6567779555349635563528) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14966579351) (lf 954873077803057219) (lf 8781451911086266007590) (lf 14966579351)) (node (lf 8523341883) (lf 6715398561528040243240) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 738678859641421846) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 130849265795084) (lf 2105599) (lf 2105599))) (node (node (lf 8560118005452542083208) (lf 7527055287578597376016) (lf 1107994373138595910) (lf 8560118005452542083208)) (node (lf 1646665) (lf 7600896322462261133356) (lf 1646665) (lf 1646665)) (node (lf 2900034) (lf 1044926379994693665) (lf 2900034) (lf 2900034)) (node (lf 3227941) (lf 1126008766681628684) (lf 3227941) (lf 3227941))) (node (node (lf 11879653521) (lf 7379481339386699038744) (lf 9003056058540317540434) (lf 11879653521)) (node (lf 130855844044998) (lf 9372026955618059157562) (lf 130855844044998) (lf 130855844044998)) (node (lf 139654017433774) (lf 115459526115402) (lf 139654017433774) (lf 139654017433774)) (node (lf 3260747) (lf 129755526299662) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 17314627588) (lf 3490125) (lf 108856617779214) (lf 17314627588)) (node (lf 168228903354419) (lf 8043564126041450856472) (lf 9224435013918372233320) (lf 168228903354419)) (node (lf 5436465229) (lf 8855355999663247949896) (lf 5436465229) (lf 5436465229)) (node (lf 62129722695729) (lf 141303082745930) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14228357272) (lf 3506553) (lf 8781397866791225835556) (lf 14228357272)) (node (lf 3825655861) (lf 7895981168451274506268) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 1044923633363648520) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 8707601867903835865096) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270361) (lf 1135019264605519939) (lf 1044942876830400550) (lf 270361)) (node (lf 8523341871) (lf 7600869298665473605672) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 891801246972297238) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 747680004065902604) (lf 3187075) (lf 3187075))) (node (node (lf 163831125229612) (lf 7527172381168909221904) (lf 130855037943882) (lf 163831125229612)) (node (lf 12101460473106039095304) (lf 8855337969871575646252) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2007277) (lf 1062940782329954342) (lf 2007277) (lf 2007277)) (node (lf 3211559) (lf 134148203823116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110511187435657) (lf 3440987) (lf 1126015363751493646) (lf 110511187435657)) (node (lf 12416622771) (lf 9150404799263056248856) (lf 12416622771) (lf 12416622771)) (node (lf 16174948553) (lf 8855401037858544992332) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 1157562558757945448) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118209782161559) (lf 3473791) (lf 945863684893851684) (lf 118209782161559)) (node (lf 12416524441) (lf 7527172387765978988572) (lf 12416524441) (lf 12416524441)) (node (lf 9076770979996205891734) (lf 13154394124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139654890217658) (lf 8781451894593591590920) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 11611218085) (lf 6420151563962208682000) (lf 1098969576328740902) (lf 11611218085)) (node (lf 499769) (lf 9371783751342576058408) (lf 499769) (lf 499769)) (node (lf 6376054863) (lf 107763145670689) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 945846087204503564) (lf 3547567) (lf 3547567))) (node (node (lf 130304007577765) (lf 8855139800492854706200) (lf 1108015263859523692) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 7379508373079091216430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712081641) (lf 97867340005426) (lf 16712081641) (lf 16712081641)) (node (lf 3440941) (lf 1099009158747635724) (lf 3440941) (lf 3440941)))) (node (node (node (lf 42334217674757) (lf 3342691) (lf 9076536757075279380502) (lf 42334217674757)) (node (lf 65424767508519) (lf 7822347312344609701912) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610195) (lf 9298239994716249522262) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440148023) (lf 891787497707765768) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14563877001) (lf 756688304778575896) (lf 1044925280483360804) (lf 14563877001)) (node (lf 1126004373065261234) (lf 9150341752166807830558) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885015) (lf 141304022384652) (lf 16711885015) (lf 16711885015)) (node (lf 139104127525053) (lf 1044909887320571912) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 31338833174565) (lf 6198817656675055681552) (lf 1071964475399979058) (lf 31338833174565)) (node (lf 2105533) (lf 9150548923247225389096) (lf 2105533) (lf 2105533)) (node (lf 778333) (lf 1044925284308811812) (lf 778333) (lf 778333)) (node (lf 3490065) (lf 1107976775717404684) (lf 3490065) (lf 3490065))) (node (node (lf 7449600047) (lf 9150296712871999160344) (lf 9002956972751445442630) (lf 7449600047)) (node (lf 12249124504285802504204) (lf 7822320306140008218676) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1639378441600868428) (lf 17248583754) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3359035) (lf 1044925280483049486) (lf 3359035) (lf 3359035)))) (node (node (node (lf 26939175854089) (lf 3506545) (lf 1107993270539960342) (lf 26939175854089)) (node (lf 135802102669463) (lf 6346391615862070296604) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 74769005379592) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440393833) (lf 6051207670890045292552) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164998020239958028) (lf 1116987273641484332) (lf 8781713118765142343716) (lf 10478164998020239958028)) (node (lf 12685058221) (lf 7896107270340352737310) (lf 12685058221) (lf 12685058221)) (node (lf 14832853203) (lf 10805133326) (lf 14832853203) (lf 14832853203)) (node (lf 140204578824415) (lf 9224479997138087886856) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 97318121824393) (lf 6862963493724590800912) (lf 8560235103986494619698) (lf 97318121824393)) (node (lf 1630279) (lf 7379508371979579588652) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 801732003941990438) (lf 1826977) (lf 1826977)) (node (lf 3473693) (lf 130855037943820) (lf 3473693) (lf 3473693))) (node (node (lf 7583703085) (lf 9297915701458217795608) (lf 1062977062656868426) (lf 7583703085)) (node (lf 52232104534031) (lf 9372026953419035902006) (lf 52232104534031) (lf 52232104534031)) (node (lf 1648386740367253582) (lf 141300532330566) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3293511) (lf 1125991174495322126) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1170955695131000837) (lf 3195219) (lf 1098987168514752526) (lf 1170955695131000837)) (node (lf 102266796671155) (lf 9371729699350954491928) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436448841) (lf 9150539933640156676168) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279994892218925104) (lf 141303753916490) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1237015) (lf 3277179) (lf 882803394505752612) (lf 1237015)) (node (lf 3825639465) (lf 7527055294175667142684) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 1157560353292206088) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 9224110701968642834440) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319065) (lf 1117009263874179139) (lf 1107993271613702182) (lf 1319065)) (node (lf 12819325087) (lf 7379517376979811090472) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 1157552657650221078) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 82468338319372) (lf 3252619) (lf 3252619))) (node (node (lf 1417261) (lf 9372026932528314974224) (lf 1044950575425060946) (lf 1417261)) (node (lf 119310502125765) (lf 9150503889449974857772) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007205) (lf 1071947979437228070) (lf 2007205) (lf 2007205)) (node (lf 3326247) (lf 1071972167417741324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 109961364504713) (lf 3375457) (lf 1126027458379579406) (lf 109961364504713)) (node (lf 134702859460787) (lf 7600896311467144855576) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 9298276018015710412876) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980582645) (lf 1157562559026380908) (lf 16980582645) (lf 16980582645))) (node (node (lf 117659959230615) (lf 702640711203520528) (lf 1098986072224727076) (lf 117659959230615)) (node (lf 4094124083) (lf 9150503880653881835548) (lf 4094124083) (lf 4094124083)) (node (lf 5973401685) (lf 10805133324) (lf 5973401685) (lf 5973401685)) (node (lf 139654822838458) (lf 945863683014803464) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 30239724216359) (lf 6346382602065745772560) (lf 8781596026274342125606) (lf 30239724216359)) (node (lf 1056825) (lf 9150485872852442087464) (lf 1056825) (lf 1056825)) (node (lf 6375989279) (lf 891802890870751265) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 1098968476816801804) (lf 3293449) (lf 3293449))) (node (node (lf 129754184655012) (lf 6346391613663047041048) (lf 1126034060415549556) (lf 129754184655012)) (node (lf 50033081294923) (lf 7896044228741662457902) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016041) (lf 1157552659529269298) (lf 16712016041) (lf 16712016041)) (node (lf 3457327) (lf 738672804676943886) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9887797121271134789636) (lf 3309929) (lf 747680006481952790) (lf 9887797121271134789636)) (node (lf 30239992635415) (lf 9150512885654113337368) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 9298239996915272777818) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684412239320891446) (lf 1062924286097981448) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14698143901) (lf 774706001822973982) (lf 1107975676206071844) (lf 14698143901)) (node (lf 4094124061) (lf 7527046288075924013086) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 90162369667086) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513899808129212) (lf 8560235080896750436360) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31338833174537) (lf 6715326490739862650896) (lf 8560181060790966075442) (lf 31338833174537)) (node (lf 1450145) (lf 9150666016837537234984) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 1071946878649925665) (lf 761945) (lf 761945)) (node (lf 3277079) (lf 97861501337612) (lf 3277079) (lf 3277079))) (node (node (lf 131403519221927) (lf 6420223625954293252120) (lf 8781713137456840015942) (lf 131403519221927)) (node (lf 129756332400836) (lf 9371864822732938641460) (lf 129756332400836) (lf 129756332400836)) (node (lf 16980517101) (lf 129755526733932) (lf 16980517101) (lf 16980517101)) (node (lf 3522875) (lf 1107975676205760526) (lf 3522875) (lf 3522875)))) (node (node (node (lf 82209907429036952849055752) (lf 3309941) (lf 1071939182068842518) (lf 82209907429036952849055752)) (node (lf 135801968418967) (lf 7600770212876601507868) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 141296371089416) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295481) (lf 7305586267904576503816) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1302559) (lf 1080962874132160564) (lf 9003083054849314373668) (lf 1302559)) (node (lf 16980091053) (lf 9372026940224896368670) (lf 16980091053) (lf 16980091053)) (node (lf 16846119123) (lf 141303082745870) (lf 16846119123) (lf 16846119123)) (node (lf 9445881521099197104318) (lf 97859890429964) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128104447402121) (lf 7895981161854204739600) (lf 8781713126461723738162) (lf 128104447402121)) (node (lf 1468220762355195970) (lf 7896017206044386557996) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1810593) (lf 141300398866470) (lf 1810593) (lf 1810593)) (node (lf 3408159) (lf 108856617779212) (lf 3408159) (lf 3408159))) (node (node (lf 11879702701) (lf 7379472332187444281368) (lf 1126027458379579466) (lf 11879702701)) (node (lf 100949364644900102929465414) (lf 7896107285733515526202) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735759) (lf 1157552660871446598) (lf 140203907735759) (lf 140203907735759)) (node (lf 3424585) (lf 945853783786012686) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 40133315338245) (lf 3342675) (lf 127550328750094) (lf 40133315338245)) (node (lf 12483739827) (lf 7896017195049270280216) (lf 12483739827) (lf 12483739827)) (node (lf 7583965201) (lf 9372026963314640552008) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107209818288) (lf 1157554860700041298) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832447049751) (lf 3416479) (lf 8560090981101837107236) (lf 47832447049751)) (node (lf 8120639513) (lf 9371729701549977747484) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 141297310679052) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936701104218) (lf 8560036922513145774088) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 24741763391493) (lf 1135039055815114819) (lf 8707755006783841157158) (lf 24741763391493)) (node (lf 17114325175) (lf 8043600163634562908200) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1125982378402258966) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 1098960780235292684) (lf 3318163) (lf 3318163))) (node (node (lf 7315234853) (lf 6346382606463792283672) (lf 1108000970208362578) (lf 7315234853)) (node (lf 114912455614601) (lf 9298086849239174463532) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 1098969577201500198) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522857) (lf 1062977062656868364) (lf 3522857) (lf 3522857)))) (node (node (node (lf 15944059559941) (lf 3490145) (lf 6567779563046216957974) (lf 15944059559941)) (node (lf 16443187381) (lf 7822320290746845429784) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157846519874) (lf 9150548944137946316878) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641074869) (lf 1157560360539963508) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 48929945346057) (lf 900799095143686160) (lf 7748524313849688014884) (lf 48929945346057)) (node (lf 11585104751533025091634) (lf 9372080982320913285148) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973385289) (lf 141302814277644) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 1098986070345678856) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 161631833538599) (lf 7526974222785304559632) (lf 8781713119864653971494) (lf 161631833538599)) (node (lf 1564861) (lf 9298077839840896450600) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 90164919828513) (lf 17114587355) (lf 17114587355)) (node (lf 3162383) (lf 107763279904780) (lf 3162383) (lf 3162383))) (node (node (lf 1433647) (lf 6862900447727854010392) (lf 1062958370958950470) (lf 1433647)) (node (lf 1486237360290619458) (lf 7896107279136445759534) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 132506789159081) (lf 1157560356110778418) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309875) (lf 945838390622994446) (lf 3309875) (lf 3309875)))) (node (node (node (lf 43433863667727) (lf 3211631) (lf 882803393566228502) (lf 43433863667727)) (node (lf 65425170161687) (lf 8043744270026546003992) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832804051) (lf 9372081016405773746266) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 1125974681820692488) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1532063) (lf 1144001175226966046) (lf 8781596025174830497828) (lf 1532063)) (node (lf 8389107765) (lf 7379481342685233922078) (lf 8389107765) (lf 8389107765)) (node (lf 9150562459341049888920) (lf 91270269943822) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243728991) (lf 9224317867551502254088) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 57728185999369) (lf 7822131135164449013776) (lf 9224263847445717893170) (lf 57728185999369)) (node (lf 581699) (lf 9372080988917983051816) (lf 581699) (lf 581699)) (node (lf 1056857) (lf 1098968476816801825) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 1071954575231434764) (lf 3408153) (lf 3408153))) (node (node (lf 130853696299174) (lf 7379454317788934766616) (lf 9224444002425929318470) (lf 130853696299174)) (node (lf 1695823) (lf 7379535399074901999670) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 141303217684590) (lf 16980484269) (lf 16980484269)) (node (lf 3440961) (lf 891803990382395406) (lf 3440961) (lf 3440961)))) (node (node (node (lf 114361021759633) (lf 3277175) (lf 8560235088593331830806) (lf 114361021759633)) (node (lf 135801968320663) (lf 6420223628153316507676) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 747686057956655112) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 9076473698983914684424) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10551960982613844549654) (lf 1116992771199623222) (lf 801731998103519270) (lf 10551960982613844549654)) (node (lf 4228341815) (lf 7600833269868454576168) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 137449758998542) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 115454223958028) (lf 1056893) (lf 1056893))) (node (node (lf 6789194545579406164104) (lf 9371720687753653223440) (lf 1062958376864809030) (lf 6789194545579406164104)) (node (lf 13826064583) (lf 9371756731943835041836) (lf 13826064583) (lf 13826064583)) (node (lf 2105553) (lf 141298384846886) (lf 2105553) (lf 2105553)) (node (lf 3522847) (lf 1071965570347876364) (lf 3522847) (lf 3522847))) (node (node (lf 11879686313) (lf 6641611576436974796824) (lf 1126035154961088586) (lf 11879686313)) (node (lf 131406606491847) (lf 8855419042361449857082) (lf 131406606491847) (lf 131406606491847)) (node (lf 139654084812974) (lf 1126008769299300422) (lf 139654084812974) (lf 139654084812974)) (node (lf 3162443) (lf 13153943566) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 40134926082057) (lf 3490133) (lf 137447141359630) (lf 40134926082057)) (node (lf 64325524299813) (lf 7600878297068635340824) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448465) (lf 8855365009061525962828) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 1071984262045827105) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10256777044239291973655) (lf 3359103) (lf 9076599815166644076580) (lf 10256777044239291973655)) (node (lf 16711622839) (lf 7379535384781250838556) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 91270269943820) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140443) (lf 9224119709167897591816) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1315075283132653572) (lf 5756068777307456864272) (lf 9224263840848648126502) (lf 1315075283132653572)) (node (lf 516157) (lf 7822257249148155150376) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 747687706754334756) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 801730896981164044) (lf 3416479) (lf 3416479))) (node (node (lf 59927477723173) (lf 7526974227183351070744) (lf 1108013064836268136) (lf 59927477723173)) (node (lf 128107132035269) (lf 9298239971626505338924) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098120) (lf 1157562554328760358) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260715) (lf 1126027458379579404) (lf 3260715) (lf 3260715)))) (node (node (node (lf 42333143965709) (lf 3195235) (lf 7748371183765775745046) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 9150485864056349065240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14363033811) (lf 9372081009808703979598) (lf 14363033811) (lf 14363033811)) (node (lf 1135043461982617780) (lf 738665108095467528) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10268893321) (lf 1080943082922860560) (lf 9002902910864219226148) (lf 10268893321)) (node (lf 12819325107) (lf 6715371534432717832222) (lf 12819325107) (lf 12819325107)) (node (lf 5973286937) (lf 141303216979980) (lf 5973286937) (lf 5973286937)) (node (lf 139105067180253) (lf 8707754990291166740488) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12215189671) (lf 8043483056850111528976) (lf 107764085506098) (lf 12215189671)) (node (lf 2105535) (lf 9150512894450206359592) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 945846087204503585) (lf 14967038111) (lf 14967038111)) (node (lf 3293455) (lf 1044926379994693644) (lf 3293455) (lf 3293455))) (node (node (lf 4228243495) (lf 7822131139562495524888) (lf 1126008766681661510) (lf 4228243495)) (node (lf 59928551710733) (lf 9371873826633658515502) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 141300533329990) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424565) (lf 107763145670670) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187857) (lf 3375473) (lf 945863683954327574) (lf 1187857)) (node (lf 101717107957911) (lf 9372026936926361485336) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368581) (lf 9372081032898448162936) (lf 14564368581) (lf 14564368581)) (node (lf 136356019486902) (lf 107761266442248) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1286173) (lf 1080956277062393896) (lf 8707908128071660404772) (lf 1286173)) (node (lf 12685107381) (lf 7896044219945569435678) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 141299189956622) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 9076842994153359736840) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318121824421) (lf 6346436645261274316816) (lf 1071954575231631410) (lf 97318121824421)) (node (lf 13758963909) (lf 8855220876281263800364) (lf 13758963909) (lf 13758963909)) (node (lf 1827037) (lf 1157560355171254308) (lf 1827037) (lf 1827037)) (node (lf 3522841) (lf 13153943564) (lf 3522841) (lf 3522841))) (node (node (lf 3288719405) (lf 7895963151853741735960) (lf 1071972167417741386) (lf 3288719405)) (node (lf 52232104534087) (lf 9150485880549023481910) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574799) (lf 137452108128378) (lf 69826572574799) (lf 69826572574799)) (node (lf 3547567) (lf 1062940778772611086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 14295474329) (lf 3408249) (lf 747687703063347236) (lf 14295474329)) (node (lf 9076626847213796245654) (lf 6420241642551826022428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 141300398620680) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456473) (lf 882795696045195272) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 999903581619609750) (lf 1080973869248479299) (lf 9002812839971183280166) (lf 999903581619609750)) (node (lf 4228309039) (lf 7379481348182792060968) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1157516373765963798) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 134148203331596) (lf 2105597) (lf 2105597))) (node (node (lf 8560118009301034123400) (lf 7600842263873569800208) (lf 1126008771648110662) (lf 8560118009301034123400)) (node (lf 57729796874311) (lf 7527172396562072010796) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941737) (lf 1044926383820439590) (lf 1941737) (lf 1941737)) (node (lf 3260709) (lf 115454224449548) (lf 3260709) (lf 3260709))) (node (node (lf 16174686377) (lf 7527055291976643887128) (lf 9224416987425234813010) (lf 16174686377)) (node (lf 130856783577295) (lf 9298276008120105762874) (lf 130856783577295) (lf 130856783577295)) (node (lf 1974385) (lf 115457378631754) (lf 1974385) (lf 1974385)) (node (lf 3293515) (lf 130855037943822) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 872488965) (lf 3359055) (lf 1044943972181000206) (lf 872488965)) (node (lf 168229171789875) (lf 8855220865286147522584) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465225) (lf 9371864833728054919240) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991999184976) (lf 141303216980042) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14228553880) (lf 3187075) (lf 9002758795676143108132) (lf 14228553880)) (node (lf 3825655849) (lf 8855211860285916020764) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 1157552656710696968) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302006923448) (lf 8781388844198808289288) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270353) (lf 1117005965339246659) (lf 1062957275339915302) (lf 270353)) (node (lf 8523341855) (lf 7822230227550390878248) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 88520752971798) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 801723200399654924) (lf 3195139) (lf 3195139))) (node (node (lf 19998818348) (lf 7600977371862391160848) (lf 134153572876362) (lf 19998818348)) (node (lf 99135754527527676485877768) (lf 9150485875051465343020) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941701) (lf 1062940780182470694) (lf 1941701) (lf 1941701)) (node (lf 3227943) (lf 137447141359628) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110512261177481) (lf 3490139) (lf 1062977062656868366) (lf 110512261177481)) (node (lf 134702591025331) (lf 9297978751853001097240) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027399313) (lf 9150666036628746534988) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768820) (lf 1157555961956515948) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 118209782210711) (lf 3506559) (lf 1044942876696182820) (lf 118209782210711)) (node (lf 16711622825) (lf 7896107269240841109532) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 17248583692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663316666) (lf 9224173752363426136072) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12148088997) (lf 7526956208386795044880) (lf 1125991174495617062) (lf 12148088997)) (node (lf 499745) (lf 7600959370658021179432) (lf 499745) (lf 499745)) (node (lf 8523604055) (lf 107763146694692) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 1044925280483049484) (lf 3383707) (lf 3383707))) (node (node (lf 130304812884133) (lf 9150287705672744402968) (lf 1126029662369038444) (lf 130304812884133)) (node (lf 7969930299079227113608) (lf 7600878309163263246382) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145161) (lf 141299190153266) (lf 16175145161) (lf 16175145161)) (node (lf 3457325) (lf 1108016358136594444) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42334217805837) (lf 3178857) (lf 9224110709665224228886) (lf 42334217805837)) (node (lf 65424767508503) (lf 7896134288639582126104) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327672045651) (lf 9372026971011221946454) (lf 64327672045651) (lf 64327672045651)) (node (lf 69826975031351) (lf 74771756843016) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7969822190145161576584) (lf 774702703288090648) (lf 1062939679261278244) (lf 7969822190145161576584)) (node (lf 1548349) (lf 6420241643651337650206) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 82465586855950) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131228) (lf 1098953083654324232) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 22542605918217) (lf 6346391609265000529936) (lf 1107993272419008562) (lf 22542605918217)) (node (lf 1515697) (lf 8855419032465845207080) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 1044925282161328164) (lf 778329) (lf 778329)) (node (lf 3162391) (lf 1125991174495322124) (lf 3162391) (lf 3162391))) (node (node (lf 7449468943) (lf 9297870665461944008728) (lf 8707908146763358076998) (lf 7449468943)) (node (lf 130306155323589) (lf 7896107282434980642868) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639378441600868396) (lf 141301338636370) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3391803) (lf 1062939679260966926) (lf 3391803) (lf 3391803)))) (node (node (node (lf 44531361898505) (lf 3539313) (lf 1126007669049475094) (lf 44531361898505)) (node (lf 105015642841255) (lf 6420178592157042720796) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 88519812939784) (lf 1761367) (lf 1761367)) (node (lf 66528440393817) (lf 6124994647185017716744) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1548445) (lf 1135001672419401772) (lf 9003074047650059616292) (lf 1548445)) (node (lf 12685058205) (lf 8043681222930297585694) (lf 12685058205) (lf 12685058205)) (node (lf 16846135515) (lf 115459526115342) (lf 16846135515) (lf 16846135515)) (node (lf 140204310388927) (lf 82464848592908) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128104984289447) (lf 7379472327789397770256) (lf 8781596032871411892274) (lf 128104984289447)) (node (lf 47834058006599) (lf 7527082324569524437036) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 1157522971909570598) (lf 1810649) (lf 1810649)) (node (lf 3490077) (lf 134153572876300) (lf 3490077) (lf 3490077))) (node (node (lf 3288670225) (lf 9371702677753190219800) (lf 1071984262045827146) (lf 3288670225)) (node (lf 61028197556239) (lf 9372062982216054931510) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740367253550) (lf 945864784204152902) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3342663) (lf 107764085309454) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1122313) (lf 3227987) (lf 1107994367903711246) (lf 1122313)) (node (lf 102266796671155) (lf 6715425574329711493144) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965261) (lf 9150548940839411433544) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107217) (lf 141304022384714) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 30238650343447) (lf 3309947) (lf 7305712384087305895972) (lf 30238650343447)) (node (lf 3825639449) (lf 7600842270470639566876) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 2214707212) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 882796795556839432) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319057) (lf 1135023662652096579) (lf 1126007670123216934) (lf 1319057)) (node (lf 17114325179) (lf 7600878305864728363048) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 1157554856673509398) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 1044917583901540364) (lf 3260675) (lf 3260675))) (node (node (lf 3288702989) (lf 9372080975723843518480) (lf 1062964973934575698) (lf 3288702989)) (node (lf 128106595147973) (lf 9298077842039919706156) (lf 128106595147973) (lf 128106595147973)) (node (lf 1613989) (lf 1157555957258895398) (lf 1613989) (lf 1613989)) (node (lf 3424553) (lf 1098993765584617484) (lf 3424553) (lf 3424553)))) (node (node (node (lf 109962438246537) (lf 3408225) (lf 1126029657402867726) (lf 109962438246537)) (node (lf 12148170917) (lf 7896044216647034552344) (lf 12148170917) (lf 12148170917)) (node (lf 12470404365078758056002) (lf 9372062994310682837068) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139104933028053) (lf 1099009158747635745) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870386419859607) (lf 711647910458277904) (lf 1107993271479484452) (lf 963870386419859607)) (node (lf 8254890043) (lf 9298077833243826683932) (lf 8254890043) (lf 8254890043)) (node (lf 5973401673) (lf 17247584268) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 1044942874817134600) (lf 2072701) (lf 2072701))) (node (node (lf 1324087980348211239) (lf 6420169578360718196752) (lf 9002956955159259398182) (lf 1324087980348211239)) (node (lf 401441) (lf 9298059825442386935848) (lf 401441) (lf 401441)) (node (lf 8523603999) (lf 891802896977936420) (lf 8523603999) (lf 8523603999)) (node (lf 3178765) (lf 1107975676205760524) (lf 3178765) (lf 3178765))) (node (node (lf 129754989985965) (lf 6420178589958019465240) (lf 1126035159927177334) (lf 129754989985965)) (node (lf 12175256455500821782594) (lf 7527172397661583638574) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15638012073) (lf 1062947379399721010) (lf 15638012073) (lf 15638012073)) (node (lf 3162419) (lf 747680004065902606) (lf 3162419) (lf 3162419)))) (node (node (node (lf 25840603766799) (lf 3342697) (lf 8560036930209727168534) (lf 25840603766799)) (node (lf 65424633258023) (lf 9298086838244058185752) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368595) (lf 9372026973210245202010) (lf 14564368595) (lf 14564368595)) (node (lf 1684415537855774774) (lf 1071931485486940168) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1532061) (lf 819741998096760862) (lf 1125990074983989284) (lf 1532061)) (node (lf 8389107771) (lf 7600833264370896437278) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 90170758299662) (lf 16711885001) (lf 16711885001)) (node (lf 9445872510601273245884) (lf 8707809033486695284744) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 57727112241161) (lf 6862900443329807499280) (lf 8707755013380910923826) (lf 57727112241161)) (node (lf 2105521) (lf 9298239969427482083368) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 1071946882073083940) (lf 761937) (lf 761937)) (node (lf 3293463) (lf 945853783786012684) (lf 3293463) (lf 3293463))) (node (node (lf 131404458746023) (lf 6641584554839210524696) (lf 9224434995226674561094) (lf 131404458746023)) (node (lf 129757137731789) (lf 8855364995867386429492) (lf 129757137731789) (lf 129757137731789)) (node (lf 139104396091597) (lf 141303083466860) (lf 139104396091597) (lf 139104396091597)) (node (lf 3350935) (lf 1125990074983677966) (lf 3350935) (lf 3350935)))) (node (node (node (lf 114910844559497) (lf 3162487) (lf 1098960780235718678) (lf 114910844559497)) (node (lf 105015642742935) (lf 7895918118056491204636) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907539) (lf 725162012505718792) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528306077785) (lf 675614715862499336) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 34636696838159) (lf 1116991671687995444) (lf 9224480012531250675748) (lf 34636696838159)) (node (lf 16980091037) (lf 9372080983420424912926) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967399051474) (lf 141303216979982) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881518900173848766) (lf 13153452044) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 128104984289445) (lf 8043555114444149587984) (lf 108864805093446) (lf 128104984289445)) (node (lf 1468220762757849154) (lf 8043591158634331406380) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1777873) (lf 891803990382395425) (lf 1777873) (lf 1777873)) (node (lf 3440927) (lf 945864778902454284) (lf 3440927) (lf 3440927))) (node (node (lf 11879702697) (lf 7527046284777389129752) (lf 1099009158747635786) (lf 11879702697)) (node (lf 100949364644900102929465358) (lf 8043681238323460374586) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191861423) (lf 1157554859894734918) (lf 132507191861423) (lf 132507191861423)) (node (lf 3457353) (lf 1044932977064558606) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 22541666230281) (lf 3375445) (lf 129749620441102) (lf 22541666230281)) (node (lf 1482805) (lf 6863008534118911098904) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 9372062992111659581512) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464106941382832) (lf 1157555960211685458) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1252030385236410391) (lf 3441021) (lf 8707664933691781955620) (lf 1252030385236410391)) (node (lf 12416639157) (lf 7527082315773431414812) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 90162369667084) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702429936701104186) (lf 8707610875103090622472) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 29139809902597) (lf 1144046255204073539) (lf 8781541983078813581350) (lf 29139809902597)) (node (lf 12819226783) (lf 9150404808059149271080) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 1157562553255018518) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 1107967979624251404) (lf 3326211) (lf 3326211))) (node (node (lf 4094009357) (lf 6420169582758764707864) (lf 1126015368717877330) (lf 4094009357)) (node (lf 128107668906183) (lf 9371873825534146887724) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 1157559255793827878) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 1071984262045827084) (lf 3162411) (lf 3162411)))) (node (node (node (lf 24740152582149) (lf 3514795) (lf 882795696984719382) (lf 24740152582149)) (node (lf 12685058213) (lf 7896107267041817853976) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 8855419053356566134862) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549845) (lf 1157562559563251828) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330573028833030774806) (lf 918813493921603600) (lf 8560181053094384680996) (lf 10330573028833030774806)) (node (lf 12685107379) (lf 6346436652957855711262) (lf 12685107379) (lf 12685107379)) (node (lf 8120901717) (lf 141303082745868) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792886373586534460) (lf 1107993269600436232) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100617059377319) (lf 7600761199080276983824) (lf 9003074048749571244070) (lf 100617059377319)) (node (lf 1564857) (lf 9371864816135868874792) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 90170758610980) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 891803990382395404) (lf 3211535) (lf 3211535))) (node (node (lf 3288719399) (lf 7379409281792660979736) (lf 1071965570347909190) (lf 3288719399)) (node (lf 1679437) (lf 9150485876150976970798) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 1157562555134066738) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326259) (lf 1062931982679457806) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1215997190170869775) (lf 3244399) (lf 801723202010497046) (lf 1215997190170869775)) (node (lf 65424633159703) (lf 9150548914451132366872) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 9298276037806919712880) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 738665108095483912) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1794207) (lf 774711499381112872) (lf 9002956954059747770404) (lf 1794207)) (node (lf 4094009373) (lf 7379508364282998194206) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 91268122460174) (lf 1794139) (lf 1794139)) (node (lf 69826975227999) (lf 8707908112678497615880) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 89462576903014139050622984) (lf 8043492064049366286352) (lf 945853783786209330) (lf 89462576903014139050622984)) (node (lf 614467) (lf 6641611587432091074604) (lf 614467) (lf 614467)) (node (lf 729121) (lf 1098968479837356068) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 1107983372787269644) (lf 3424537) (lf 3424537))) (node (node (lf 130854635831471) (lf 7527028270378879615000) (lf 9224471024023693590598) (lf 130854635831471)) (node (lf 44535523139655) (lf 7822320307239519846454) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906480301) (lf 134153573245044) (lf 15906480301) (lf 15906480301)) (node (lf 3473729) (lf 91264431472654) (lf 3473729) (lf 3473729)))) (node (node (node (lf 936845490254913672) (lf 3309943) (lf 6567788577942053109796) (lf 936845490254913672)) (node (lf 7010591510958326464662) (lf 7379454319987958022172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 1157516372826439688) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 9224047651573859532808) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10551960982613844549646) (lf 1135007169977540662) (lf 8560090982201348735014) (lf 10551960982613844549646)) (node (lf 4228341807) (lf 8855211866882985787432) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 141304022384654) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 127550328258572) (lf 1056889) (lf 1056889))) (node (node (lf 8560118009301034123428) (lf 6715398548333900709904) (lf 1071965576119566406) (lf 8560118009301034123428)) (node (lf 14362935495) (lf 9371765739143089799212) (lf 14362935495) (lf 14362935495)) (node (lf 1712289) (lf 945847192018108454) (lf 1712289) (lf 1712289)) (node (lf 3178789) (lf 1098987168514752524) (lf 3178789) (lf 3178789))) (node (node (lf 11879686289) (lf 6715398552731947221016) (lf 8707908153360427843666) (lf 11879686289)) (node (lf 1071978771065200838) (lf 9150566947541339553850) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 131957436039342) (lf 1157562556476244038) (lf 131957436039342) (lf 131957436039342)) (node (lf 3195211) (lf 115461874925582) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 9740205143287027277828) (lf 3359063) (lf 1044950569250865166) (lf 9740205143287027277828)) (node (lf 11363464596172608782372) (lf 7822239225953552613400) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027432137) (lf 9298086866831360507980) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 1157555961688080488) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033116695) (lf 3383707) (lf 9224173767756588924964) (lf 1252047979033116695)) (node (lf 12416622761) (lf 7600896313666168111132) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 97867339808780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067032763) (lf 882803392626704392) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1315079681179164676) (lf 5829855753602429288464) (lf 945847186716442662) (lf 1315079681179164676)) (node (lf 516153) (lf 7896044225443127574568) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 801730896981164065) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 107763145670668) (lf 3449251) (lf 3449251))) (node (node (lf 59926403915789) (lf 7600761203478323494936) (lf 1126027463345782888) (lf 59926403915789)) (node (lf 114912455598217) (lf 9372026947921477763116) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098088) (lf 107764086218802) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3309867) (lf 1099008059235991564) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217707533) (lf 3228003) (lf 8560027923010472411158) (lf 42334217707533)) (node (lf 1499191) (lf 9298059816646293913624) (lf 1499191) (lf 1499191)) (node (lf 14631469267) (lf 9371927890719907987540) (lf 14631469267) (lf 14631469267)) (node (lf 2023543) (lf 747672307484426248) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 1116971880478695440) (lf 9076689887159191650340) (lf 12416393367)) (node (lf 138001528610995) (lf 6862945487022662680606) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901657) (lf 141303619682316) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180221) (lf 9076689871766028861448) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12215238823) (lf 8855139796094808195088) (lf 945863685833375794) (lf 12215238823)) (node (lf 1548473) (lf 7896161319033439420456) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 945846092506480676) (lf 17114587343) (lf 17114587343)) (node (lf 3326223) (lf 1062940778772611084) (lf 3326223) (lf 3326223))) (node (node (lf 3154436111) (lf 7895918115857467949080) (lf 8560235114981610897478) (lf 3154436111)) (node (lf 59929625468941) (lf 9372080992216517935150) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930605) (lf 13153943585) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506485) (lf 891802890870751246) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9346855575561) (lf 3441009) (lf 1044942875756658710) (lf 9346855575561)) (node (lf 135802102669491) (lf 9372062965723380514840) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832804037) (lf 10805583886) (lf 14832804037) (lf 14832804037)) (node (lf 1144050661371592886) (lf 1044909887320080392) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1279055281669775372) (lf 1116985074618228776) (lf 8781695104366632828964) (lf 1279055281669775372)) (node (lf 12685107373) (lf 7527172388865490616350) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844770185298) (lf 13154656270) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457138711704186097745982) (lf 9224416946743304585224) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101716168335525) (lf 6420223621556246741008) (lf 1098976173398507570) (lf 101716168335525)) (node (lf 14295834821) (lf 9371729710346070769708) (lf 14295834821) (lf 14295834821)) (node (lf 1827033) (lf 1125990077601628196) (lf 1827033) (lf 1827033)) (node (lf 3375389) (lf 115461874925580) (lf 3375389) (lf 3375389))) (node (node (lf 3288719401) (lf 8043537104443686584344) (lf 1098993765584617546) (lf 3288719401)) (node (lf 61028197556295) (lf 9371846809433940754486) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574767) (lf 141304022990970) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211591) (lf 1071947978161569806) (lf 3211591) (lf 3211591)))) (node (node (node (lf 14295670937) (lf 3424633) (lf 7748380198661611896868) (lf 14295670937)) (node (lf 9076653869361651826838) (lf 6641602571436743295004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 74771757015048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238745) (lf 738665110645800968) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1318945) (lf 1117002666804314179) (lf 891820489499525158) (lf 1318945)) (node (lf 4228309023) (lf 9150368779262130241576) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 801729254424723478) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 135247849177100) (lf 2105593) (lf 2105593))) (node (node (lf 8560118009301034107016) (lf 7600878292670588829712) (lf 115461874925642) (lf 8560118009301034107016)) (node (lf 57730333745223) (lf 7822320301741961707564) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007273) (lf 1044926381672955942) (lf 2007273) (lf 2007273)) (node (lf 3309861) (lf 127550328750092) (lf 3309861) (lf 3309861))) (node (node (lf 16174686353) (lf 7600842268271616311320) (lf 9003074072938827055186) (lf 16174686353)) (node (lf 1071978771065200838) (lf 9372062984415078187066) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 62129856946281) (lf 141301337702474) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342667) (lf 134153572876302) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 2483101701) (lf 3457359) (lf 1062958370958917646) (lf 2483101701)) (node (lf 168229171806259) (lf 9150368770466037219352) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965263) (lf 8855365006862502707272) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 141303619682378) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14228553884) (lf 3219847) (lf 9076545771971115532324) (lf 14228553884)) (node (lf 3825655833) (lf 9371720694350722990108) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 1157554855733985288) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 9002749773083725561864) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319071) (lf 1135020364117164099) (lf 1071964474594672678) (lf 1319071)) (node (lf 12819325111) (lf 7896017203845363302440) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 141297311105046) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 107762206031884) (lf 3219847) (lf 3219847))) (node (node (lf 19998916652) (lf 7896125277042280857616) (lf 135253084520522) (lf 19998916652)) (node (lf 12101532535098593320968) (lf 7600977387255553949740) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1941669) (lf 1157554857747251238) (lf 1941669) (lf 1941669)) (node (lf 3260711) (lf 1044950569250865164) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110512261243017) (lf 3539291) (lf 1071984262045827086) (lf 110512261243017)) (node (lf 103915996995749) (lf 9371765728147973521432) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948497) (lf 9298239989218691383372) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 1157559260491448428) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 100066162573463) (lf 3539327) (lf 1062957275205697572) (lf 100066162573463)) (node (lf 16711622809) (lf 9150485866255372320796) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 108862456250380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144052860663316666) (lf 891820487486259208) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 98967590600869) (lf 5829873768000938803216) (lf 8560235097389424853030) (lf 98967590600869)) (node (lf 466993) (lf 7822320299542938452008) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 107763146432548) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 1062939679260966924) (lf 3178761) (lf 3178761))) (node (node (lf 103365905588388) (lf 9371648634557661675544) (lf 1099009164116394094) (lf 103365905588388)) (node (lf 8560262142083443769480) (lf 9150404811357684154414) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145129) (lf 1044932977064558625) (lf 16175145129) (lf 16175145129)) (node (lf 3506477) (lf 1108019656671526924) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9887797121270329483268) (lf 3211625) (lf 882796796496363542) (lf 9887797121270329483268)) (node (lf 34638307680279) (lf 8043708241229526974488) (lf 34638307680279) (lf 34638307680279)) (node (lf 1531274456747122770) (lf 9372081014206750490710) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1684415537923154006) (lf 945830694041518088) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1302685) (lf 711654507528044572) (lf 1071946878650236964) (lf 1302685)) (node (lf 4094124085) (lf 6641602572536254922782) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 88520752545806) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345131196) (lf 1107960283043282952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112241189) (lf 6420178585559972954128) (lf 1126007670928523314) (lf 57727112241189)) (node (lf 1515681) (lf 9298140890235679752232) (lf 1515681) (lf 1515681)) (node (lf 1056863) (lf 1157552658589745188) (lf 1056863) (lf 1056863)) (node (lf 3211543) (lf 107764085309452) (lf 3211543) (lf 3211543))) (node (node (lf 61026049777679) (lf 9371657641756916432920) (lf 9003056051943247773766) (lf 61026049777679)) (node (lf 1062970472298815684) (lf 8043681235024925491252) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1639371844329504812) (lf 127556503478376) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3440955) (lf 1071946878649925646) (lf 3440955) (lf 3440955)))) (node (node (node (lf 82209907429036952849072140) (lf 3178869) (lf 891795194558070806) (lf 82209907429036952849072140)) (node (lf 100617327796375) (lf 7379409283991684235292) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254355) (lf 141296371073032) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393785) (lf 6567716504954852261896) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1810589) (lf 819750794189783086) (lf 9076861023945032040484) (lf 1810589)) (node (lf 16980091061) (lf 9150485867354883948574) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 127550328414222) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099734106334) (lf 90162369511436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101716168335497) (lf 7527046280379342618640) (lf 8707908135768241799218) (lf 101716168335497)) (node (lf 12027664488512367419458) (lf 7600869300864496861228) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810641) (lf 107763279904801) (lf 1810641) (lf 1810641)) (node (lf 3522845) (lf 135253084520460) (lf 3522845) (lf 3522845))) (node (node (lf 7583703081) (lf 6420241640352802766872) (lf 1099005860212703306) (lf 7583703081)) (node (lf 52232104501263) (lf 9372080996614564446262) (lf 52232104501263) (lf 52232104501263)) (node (lf 1648379043718479918) (lf 1044943972181000225) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3375433) (lf 891810587452260366) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 13745036271621) (lf 3277139) (lf 1126008766681628686) (lf 13745036271621)) (node (lf 12215287987) (lf 7379508360984463310872) (lf 12215287987) (lf 12215287987)) (node (lf 7583965257) (lf 8855419050058031251528) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 1044950573076250706) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47830836387863) (lf 3375485) (lf 801730898591891492) (lf 47830836387863)) (node (lf 8120639541) (lf 7895990175650529263644) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 10804641804) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727731871803) (lf 7305658325498614562824) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1351717) (lf 1135026961187029059) (lf 891803990651093030) (lf 1351717)) (node (lf 12819292335) (lf 7822239234749645635624) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1157559254720086038) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 1062931982679457804) (lf 3285391) (lf 3285391))) (node (node (lf 7315267629) (lf 5829873772398985314328) (lf 1071972173189333074) (lf 7315267629)) (node (lf 110514274869385) (lf 9371864818334892130348) (lf 110514274869385) (lf 110514274869385)) (node (lf 1099008067021340836) (lf 1098969576328445985) (lf 1099008067021340836) (lf 1099008067021340836)) (node (lf 3457321) (lf 1108000964973576204) (lf 3457321) (lf 3457321)))) (node (node (node (lf 109962438312073) (lf 3440993) (lf 1126030756914511886) (lf 109962438312073)) (node (lf 134702322573477) (lf 7527172385566955733016) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522263958689046594) (lf 9372081008709192351820) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028021) (lf 1157559260625666158) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959279767) (lf 756683906732064784) (lf 1126007669988999204) (lf 117659959279767)) (node (lf 4228341811) (lf 9371864809538799108124) (lf 4228341811) (lf 4228341811)) (node (lf 8120901719) (lf 115459526115340) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084845) (lf 1062957273326649352) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 161631296618535) (lf 6862891436130552741904) (lf 8707908129171172032550) (lf 161631296618535)) (node (lf 1056817) (lf 9371846801737359360040) (lf 1056817) (lf 1056817)) (node (lf 14967070935) (lf 891802894830452772) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 1125990074983677964) (lf 3244301) (lf 3244301))) (node (node (lf 129754989961380) (lf 6641539518842936737816) (lf 945864778902487110) (lf 129754989961380)) (node (lf 1486230763086635074) (lf 7600959373956556062766) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 136905372803273) (lf 1157554858552557618) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195187) (lf 107762206031886) (lf 3195187) (lf 3195187)))) (node (node (node (lf 43432789811215) (lf 3178861) (lf 8707610882799672016918) (lf 43432789811215)) (node (lf 65424633258007) (lf 9371873814539030609944) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330785989) (lf 9298276025712291807322) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672215) (lf 1098953083653816328) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1794205) (lf 1080950779504255006) (lf 8560235096289913225252) (lf 1794205)) (node (lf 4094074925) (lf 8855211861385427648542) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 141298250317838) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 9002956938666584981512) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999397) (lf 7379409277394614468624) (lf 9002902918560800620594) (lf 57728185999397)) (node (lf 2105505) (lf 9372026945722454507560) (lf 2105505) (lf 2105505)) (node (lf 1056861) (lf 1071946879925600292) (lf 1056861) (lf 1056861)) (node (lf 3326231) (lf 1044932977064558604) (lf 3326231) (lf 3326231))) (node (node (lf 104465417232550) (lf 6715371531134182948888) (lf 9003083073541012045894) (lf 104465417232550)) (node (lf 129757137707204) (lf 9372026952319524274228) (lf 129757137707204) (lf 129757137707204)) (node (lf 132507057627309) (lf 130855037943841) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375425) (lf 801731996492808206) (lf 3375425) (lf 3375425)))) (node (node (node (lf 96767761850504) (lf 3211639) (lf 1107967979624677398) (lf 96767761850504)) (node (lf 135802505322663) (lf 8855148809891132719132) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 1157507576733286408) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528306077753) (lf 8707538817509052563464) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 52228882882575) (lf 1135006070465912884) (lf 882803394639970342) (lf 52228882882575)) (node (lf 9298010295745849426076) (lf 6641602578033813061672) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1810525) (lf 141303619682318) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 108856348885004) (lf 2105473) (lf 2105473))) (node (node (lf 128104447385737) (lf 8855211853688846254096) (lf 945864786552963142) (lf 128104447385737)) (node (lf 118211393167559) (lf 8855247897879028072492) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 891803994342080550) (lf 2105561) (lf 2105561)) (node (lf 3473695) (lf 1044943972181000204) (lf 3473695) (lf 3473695))) (node (node (lf 11879702673) (lf 7600833261072361553944) (lf 1108016358136594506) (lf 11879702673)) (node (lf 100949364644900102929432590) (lf 9150485882748046737466) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773255855) (lf 1071965570347876385) (lf 140203773255855) (lf 140203773255855)) (node (lf 3490121) (lf 1062947375842476046) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 40133852274697) (lf 3391829) (lf 134148203823118) (lf 40133852274697)) (node (lf 31339638579237) (lf 7379517368183718068248) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 9372081006510169096264) (lf 14027448521) (lf 14027448521)) (node (lf 9445818463007429755056) (lf 1157559258746617938) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1252047977422454807) (lf 3506557) (lf 8781451909986754379812) (lf 1252047977422454807)) (node (lf 12416639145) (lf 7379517370382741323804) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 90170758299660) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702428837122097210) (lf 8781397851398063046664) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 29140078338053) (lf 1135043453861691459) (lf 9002902911963730853926) (lf 29140078338053)) (node (lf 17114325167) (lf 9371765736944066543656) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 747687700647411745) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 1125982378402168844) (lf 3350935) (lf 3350935))) (node (node (lf 7315365933) (lf 6862891440528599253016) (lf 1062977068562481256) (lf 7315365933)) (node (lf 119310502125705) (lf 8855419034664868462636) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 1157560355305472038) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195179) (lf 1099005860212703244) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42332338626565) (lf 3539297) (lf 7305649325995941199894) (lf 42332338626565)) (node (lf 16443220149) (lf 8043681219631762702360) (lf 16443220149) (lf 16443220149)) (node (lf 119861130461395) (lf 9150666037728258162766) (lf 119861130461395) (lf 119861130461395)) (node (lf 16980549813) (lf 1157562559697469558) (lf 16980549813) (lf 16980549813))) (node (node (lf 84628054252200188107210760) (lf 927820693310562320) (lf 8707755005684329529380) (lf 84628054252200188107210760)) (node (lf 138001394393267) (lf 6420223629252828135454) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 130849265950732) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245789) (lf 1126007668109950984) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 100067236446375) (lf 7822122127965194256400) (lf 9003083055948826001446) (lf 100067236446375)) (node (lf 1564849) (lf 7822347321140702724136) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 90168611127332) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 91264431472652) (lf 3244303) (lf 3244303))) (node (node (lf 3288719375) (lf 7526983234382605828120) (lf 1098987168514785350) (lf 3288719375)) (node (lf 59928820162635) (lf 9298059828740921819182) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117024664621220008) (lf 108864805060641) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3375413) (lf 747687700647411726) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1216014783430656015) (lf 3285391) (lf 891820488425783318) (lf 1216014783430656015)) (node (lf 93694038668630720082395158) (lf 9371909843336049639448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916741) (lf 9372063014101892137072) (lf 14295916741) (lf 14295916741)) (node (lf 139654621749462) (lf 747672307484442632) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 1794235) (lf 900812289283219496) (lf 9076743930354720194596) (lf 1794235)) (node (lf 8389107757) (lf 7600878300367170224158) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278219) (lf 141298384551950) (lf 51133398278219) (lf 51133398278219)) (node (lf 69826975227967) (lf 8781695088973470040072) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 89464347826477860678582280) (lf 8855148803294062952464) (lf 1044932977064755250) (lf 89464347826477860678582280)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 663585) (lf 1098968477689872420) (lf 663585) (lf 663585)) (node (lf 3473689) (lf 1125997771565187084) (lf 3473689) (lf 3473689))) (node (node (lf 1071961176731410598) (lf 7600815246673852039192) (lf 1044950569250865226) (lf 1071961176731410598)) (node (lf 61028331806795) (lf 7896107283534492270646) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135039063399170220) (lf 141303620337780) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3506497) (lf 945847186716147726) (lf 3506497) (lf 3506497)))) (node (node (node (lf 936845490254913672) (lf 3342711) (lf 882796797435887652) (lf 936845490254913672)) (node (lf 9076653869361651925158) (lf 7600815248872875294748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907527) (lf 801729253485199368) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955257345633878072) (lf 6125057697579801018376) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86441664369572614550765582) (lf 1144014369366499382) (lf 8707664934791293583398) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 6641611585233067819048) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 738672804677034006) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 129749619949580) (lf 1056881) (lf 1056881))) (node (node (lf 8560081976655523119240) (lf 7379481334988652527632) (lf 1098987173883838534) (lf 8560081976655523119240)) (node (lf 14362984647) (lf 7379535393577343860780) (lf 14362984647) (lf 14362984647)) (node (lf 9445732885817342951584) (lf 1157540564095877158) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195173) (lf 1107994367903711244) (lf 3195173) (lf 3195173))) (node (node (lf 16174686381) (lf 6862972505321892069400) (lf 8781695129655400267858) (lf 16174686381)) (node (lf 122059751022790) (lf 9298239979323086733370) (lf 122059751022790) (lf 122059751022790)) (node (lf 1144046262788145326) (lf 115454224449569) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3244363) (lf 127556503011342) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 9740205152083120300036) (lf 3424599) (lf 1062964968028782606) (lf 9740205152083120300036)) (node (lf 11363716799950966136882) (lf 7896026202248525037592) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948557) (lf 8855392030659290234956) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 1157559260223012968) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615985504407) (lf 3408255) (lf 891820489365307428) (lf 100615985504407)) (node (lf 12416622745) (lf 7896044218846057807900) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 13153607692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 801715505429102600) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1315079681447600132) (lf 6198790635077291409424) (lf 1044926379994988582) (lf 1315079681447600132)) (node (lf 516145) (lf 8043618178033072422952) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 801730904430362660) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 891802890870751244) (lf 3482023) (lf 3482023))) (node (node (lf 59927477723149) (lf 7895909108658213191704) (lf 1071986466840494188) (lf 59927477723149)) (node (lf 119310502109321) (lf 9298276000423524368428) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551554600) (lf 141300398964786) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3326251) (lf 1108015258624950284) (lf 3326251) (lf 3326251)))) (node (node (node (lf 24740957888517) (lf 3260771) (lf 8707601875600417259542) (lf 24740957888517)) (node (lf 31339772796951) (lf 9371846792941266337816) (lf 31339772796951) (lf 31339772796951)) (node (lf 14631485651) (lf 9372026969911710318676) (lf 14631485651) (lf 14631485651)) (node (lf 69827109511255) (lf 801715503818178568) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14563877015) (lf 1134986279256612880) (lf 9224263839749136498724) (lf 14563877015)) (node (lf 16845889723) (lf 7379454321087469649950) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 141303753916428) (lf 14564384981) (lf 14564384981)) (node (lf 139105067049149) (lf 9224263824355973709832) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1384489) (lf 9150287701274697891856) (lf 1044942877635706930) (lf 1384489)) (node (lf 1548465) (lf 8855392010868080934952) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 945846090358997028) (lf 14966972575) (lf 14966972575)) (node (lf 3440913) (lf 1071947978161569804) (lf 3440913) (lf 3440913))) (node (node (lf 7449468967) (lf 8043492068447412797464) (lf 8707809067571555745862) (lf 7449468967)) (node (lf 12249124504285802504266) (lf 7379517383576880857140) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129722466349) (lf 13154656330) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359031) (lf 90164919828494) (lf 3359031) (lf 3359031)))) (node (node (node (lf 26939175854093) (lf 3457393) (lf 1062957274266173462) (lf 26939175854093)) (node (lf 101717107859607) (lf 9372080980121890029592) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482325) (lf 141302814277665) (lf 16443482325) (lf 16443482325)) (node (lf 139654554370230) (lf 1098953083653832712) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1279072873855819788) (lf 1134999473396146216) (lf 9003056033251550101540) (lf 1279072873855819788)) (node (lf 12685107357) (lf 7600959365160463040542) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844770185290) (lf 108856349040654) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 115457138711701987074490430) (lf 9076861008551869251592) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 92919941079177) (lf 6420241635954756255760) (lf 1107983372787466290) (lf 92919941079177)) (node (lf 14295867589) (lf 6715425585324827770924) (lf 14295867589) (lf 14295867589)) (node (lf 1827025) (lf 1157562554194542628) (lf 1827025) (lf 1827025)) (node (lf 3391773) (lf 127556503011340) (lf 3391773) (lf 3391773))) (node (node (lf 7583703087) (lf 8855193843688383250456) (lf 1108000964973576266) (lf 7583703087)) (node (lf 43435743043599) (lf 9371864823832450269238) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856700463) (lf 108856617779233) (lf 62129856700463) (lf 62129856700463)) (node (lf 3227975) (lf 1098969576328445966) (lf 3227975) (lf 3227975)))) (node (node (node (lf 14295670941) (lf 3449251) (lf 8560036937906308562980) (lf 14295670941)) (node (lf 9076653868811560468630) (lf 7379472334386467536924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 88519813447688) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812360920) (lf 7748371176069194350600) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270367) (lf 1135017065582231619) (lf 107763280199718) (lf 270367)) (node (lf 8523341879) (lf 6715425583125804515368) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1157522970835828758) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 137447140868108) (lf 2105585) (lf 2105585))) (node (node (lf 3959808045) (lf 9371765723749927010320) (lf 127556503011402) (lf 3959808045)) (node (lf 57729259986953) (lf 7896107278036934131756) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908933) (lf 1157552658723962918) (lf 1908933) (lf 1908933)) (node (lf 3326245) (lf 129749620441100) (lf 3326245) (lf 3326245))) (node (node (lf 1466419) (lf 7822203197156533583896) (lf 9003083080138081812562) (lf 1466419)) (node (lf 130856783569094) (lf 9372080998813587701818) (lf 130856783569094) (lf 130856783569094)) (node (lf 62129856946257) (lf 127554154201162) (lf 62129856946257) (lf 62129856946257)) (node (lf 3391821) (lf 135253084520462) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p36771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c449868b09178e0b5406e875d0ebe1c9438d889b0fa22f5498782090cae09e25eac2ff26264b1419881c50512281a5e3c9e700a227ba52ec6f10dea29725e1c723106d2df60658080963b18b43644b1b8de20872588c13504e92c262da8b0586ee0e9a10eca17141e4ccc51440cb820e022c009801100c601940828005000e00340658281066a0d1414f82a305320a9c07d85350a7614fc2a08b7d043a032403d8b0516124ccc5898b11154a2c3a584cb1d163e2a9458d4b0596122c145528b06843b00445be8063000a001c10e8bb78276073a5bec6f10dea2d4257cc5d903a92a9e38e887c8647037c123c5590ebe224c416421d820a0c8c55382d101ba1d7c3b0871b0e3a1f443dd8331043a091c58b830315f12a9e53b805114e50c8e57b80511605032e083808b25a612a42ae85650ade132c26784d1098a03ec178830b06220c5418c8323019601e45538b1916fa1bc437a8c1496fb2df42789331178a4c245eb4b7d978e4c245ec4b1998162f0c5ea86f526112a9e5f786f517d22fac5f68aa589e24cc2191c2f106462c645958b0b14ea0b2c37a8289152f4ba406e4323810e0cdc1918a89152e2a945538a9b0c862df4090817f14fd2df60be857f0cba42b2191c33706660c8c06e875f0ec21d8c38d871d0e3e20b440c87a5262a048411c8b7d09fa111c224933717e206842dc817f0d9a2ed430d8bb697e32dfc5f88b84a66f2fac5f78bf18dea11a25becb7d17d205fc5d84323866e0ccc19182cb05b20b545f48beb17de2fc45bb84fd08f2048430c817304760af4364533589de142c28889bf13764cc628d9330a6670bcc98442538dea08843dc871b0fa221ec19882530ce54cc6255842b0ab2111c997c82d265b224c40b48338e4220cc2ac532b861226cc178830f062e26c44e393298de24c223d3c4f90b7e1e9a401c55d07ed1e8e37d86fd0dfe27144e189c109f60b5c30d84b50b7a11240d0881910fe1e8a3d3c1a107861e9c41a8802a64f0a0c322932586624b14991c7cf2643227444d531f910e1d1a98ec6ef0df21bec37e89c7138a270c181931b85a60a3c98cc61d26154c5e4fc805114614c5609e8172a62719043228a54a6130b1c141820106624c2410e531194160144527530f93ea014450d530d932a01444ce530b84420cc4984c7b911261f4223cc6f50892205c38d882d10f6156423c8672838307cc0f68ac925be0b3c11087b90e361f440e08330a60f34a46928350a60b069c981c58703594c0616a845d06b226dc28080e30ec61c7c3d281a10b72170436689c4a5a34b443a342bd857a099410945d5866e0ccc0908f1d036217541b052ff8b6a1a1a97ec1f305c6048497dcc99192e0d426afc1f305c604840d34d5d9aba357c1a852f982164b4c2b78350a5ef038c110876125eb21fc3dd52f385c608ea978c29d01014bbe17181f306a14bb62c3858d078d4bae515805113ed2af655e82a313654ba63b283310e421f5a973c5130d994b964f192d516594b8e083810b13514b8637081d4a5b3020496c8086a5bf2b4c96a89aca5bb215c3cd52db8316061296cc4cb25a54b5e1168080a4770ebc91d8186a5ab042c26780c4a5a7042c06247358e6a4b4644387f4a5034a043c152cf8fee2032966c05925971f7c237c8710e6d11a623784690ab14b26370865ea58f22743e1474b84aa1d2a36fc6f10a521b7a962c6f10dbd4b0e449875ea5831bdc30492bf8662217c43087d4a57b1bcc37b85c4a577115c21e474b812a1c3e3a5870f0f0e04c295cc87111114ade11682311e554ad644e881ca5672274402484f910a213a958d23b07614abe934812ea55b20ec2bc52ab90ae1d2a954c6ff0df61be461d85dd18714a9e2b9834f069a01ca952d28906d11f8e41487e2a54749041d947098e12000a950c3b32476062238bc78b08661c5c409529f837a062294ed24f0f014a6e1a9921a8f3f1c5c3cf52998f3a4a5e00187138e261c4294ac7170f154a4e3c5836d25231c5c3f2528f86ae4a12946c8870e694a2e1a983df2479496e92d8132a5131f8c4148788a50f1bfc37c85f0a50b0db421992838fba4a06443880a8fef21c43fb47018e02000a93fc009023d49f63cc811b0e161de23bfc7170efd49ee90b8182a4f30d5c2185277a49e1e52914c0032452047a93ac6010b3549ce09f859ca4e320a4408526f90ae203a936c1bf030949ae09692698af21e0c443883aa4cf10c4932c80f0e1e494a931c3570866081c40888290f6549860e38132a4bf051c098525d849a49162bc9245040d496e3c187070f5e081a92cd20f0f5d495e3d787070f0604c292ac24b1a21494e41f8578a4a31eb4927c8850ee9493692592450af1492e10c82048e5b2214396523586aa48d2924d2130fed491e2bc8205248b20fc921c8570f61490600187f710e21c2291fd217030d0ec61aa83b0a47b48cc1d9523b8f3a48e641487faa46f34e40a38e00a46b0ec4919d21d0fed48c611e8132a45f488c3fa522d8dfa1be42488656a4570d542bc52298eea221438052278af20db4912c83b2447221c3ee52218af248540c4521f90e21e6290ec70b243720f42bc5219892610fa90bc579242b1e64909c871107948463cb920f910e1e0a906c35306aa378a216c3570859482e20781e70b2e1822904c34d0692481e09a8174a40b15cc2b7836f0745) (ReplayFast.packedGroup 6 0x29d414f82a701da2c0458d8b2a956f0a0414e82a3054a283c4da899916fa28ea122c0df068a0cd414080cb001e00440318105000a091455b89a913220134076804f1396275c57b8a9705a2273414a8bb695ef105c1a483450de21bd437b89e513c2277c2f785af8b5e185255bc281053e0a641538ab7068a0cd45db4ab7820a2adc02680ed15ee29cc58d8afc956f298455c8ac315762adc16886f505f62a5a5bec0ed16370b4437a8a968647014402789ac848b037c15192f081bf032c0458013001e00440328105000a003406f824513a62afc53a92d301de12a426584d1164e2cac27e86f50645091606f80cb0116003c0088005000e003496a89a9009e09144eb474786120d42122c41701164b5404184c7047e3c742c083a8847f0d74041416d83d606b206fc0cb0026003c0318105000a001c06f816d136a013407680ef009e27e45188999010208fc199833b062e0c241878b1a847f091497e89ea82db05b419d833901be032c009800f000a003404184c70e8e0c2406c8505047e105c52cc5310aed08fe06f8083019605b40068005001e004c5ea8747061203642828d5f098e0cec19c83370666018c082800716fa05f478e839b071a115c2308a590aee3c7c791804f0a5e08fa5bec12517a929664c7930113551d1e263833b0672022c38384170e8e036429885050aed1d1e19b82bb060e0c344fa93150e8e16cc0b08a591e8e092c7994a59882e0e342f983f88e0f2df44fe416d97aa037c0658013001e0014003800d010605b452c80d90a0a1c1c041850503da131c0928c99192e05f478e92fb07362fc45ecc52f0aed29660f6800517b1185e37f84230c2d05b6041808b16fa27f40b680d90a0a1c1e29881251932325c3d28f1c82db020c26382db01ae2f641a5834d02da3c74790845708ba118479187a504764bfc29e853704120b0432e89f51e5e3cb426d931314b105b61a6834b082e131c0458239045a056c0b692ff04ea0ea41d389f508ba0dbc3d2853d0cba1c1c12782551e612f6616d835d17af3284652835097ab037c0404bc78a62105c19d83390a0e15dc1fd83f7072a07340bd4baf8dfe185a5bec051009e4b7a582c31706120c3c58249fd937201344fe4b1d8fa20cc2584c579242a0612569c5fd0bcd0b560498a1a848b07b416a80dd0eba1d7c392871b11361f440e781d5026a17642f78a17147e1bc4962824506611e9620b87a50aed27d64d8804d13e908fe2398a4481bf022c0028007001a4b4c26580df010e0cdc092823e81bf003404592d3098a133c2b6855d0196004c002800715a607b456f80de95a74b4c2658ad295bf0dd41fb4ad3a5f2021c11a823f82fa15fc78e40df81be01440278ad281bf2b7c0268bae8197003c0088065000a032c11f80c701bd1d2e36d8469a6460cc206fc08b020e0cd407d85410a7614d42ad851906920cf408292f1132227944ee89db0de213dc55280df13b21d743af87250e362084416855908d212bc26e89e10d121a2c58e89e28d4b04840be423f818e08fa185c1251e5908fe3528319062a0c44185833b05e2032c0838013001e00440318105000a1d2c4e9899113ca27444e789cb0de20b2c02880dd13ae1d743af853f082e1c9438d87c30fa20cc4144823f13c20acc26686910d1a15dc4ee850913c51d2e3528319062a0c44185833b066e0ccc17880cb01d6004c0078063020a00140068b7d16362c2429f874a96130c6418a831106160cec19b82f116112c6e4cc8a3f1452285c37882cb01ba1d743af87250e361f0c3e88331051208fc51d82b30d121a443468a37147a18bc28486c88e9700343a584170e8e0fdc2da836f0cb91d2e20b800f00220014006874707ee0e3409e8f670e963cca584c105261e4c5c98892eb261a1bc416580dd0ebe1c6c3e8833105122c242da817d099a08e497f4b09949601445034b05963628fa3d2c38b07ed1d1e09e817a8d4b031c35247079eaa3cb4125815b1e851a96045810701f6150429d85350ac2156c28c80cb001e00440328105000a2df4352899113ca27744ed86f109ee2a9406f89d90eba1d7c392871b104220b42ac8469095e13744f086890d221a2c31989d113c60b6c36446a58116041c07d85410a7e14ec2af855d0196004c007800d0d4a1bc452e8b09147d1a96045810701f615845be85410a7e14ec29a85190196004c0078063020a00140068bd70d4a4c5c5f78bd88d4b2fb40068007000a018c00780130116032c5be8bd7020e03ec2b092ef0a8214fc29d85350abe15742ad851901d604145ea823d012a1d143a387030e0e219c4058c0b03da4c449868bc705aa03743b1871f0f4a068419f800d160a020c22086a4960b09d40b28b048d4b16e410a8005000e000495b8231045a10fc3668f230d4a3cbc314868b0861302e0028007001a302a5ead2ef020a302c0f69311261a2f1c98782d501ba1d743af87250e36226c3e88bd498170d445f8c083046a05f478e8f21071a115c78f8f2308e60f7c5224bed801a0014031800f0026022c0658b7d17ae041c07d85610a8214fc29d85350abe157428c810517da2c2498b8bef83da2c44114835097db2f645f4c5b50cbe1a125ecca35133228dc51f8a29142e191427b82f90d22037c36d93210eb92f5e08380fb0a8214fc29d85610abe157428c810505b60d440f981ed262e)) (q (ReplayFast.packedGroup 6 0x26d402680ed01de013c4fc8a3103da091417282d706a20b5418b8309061e12a451f8a29142e024c51a84bf098628cc51d864113ee033c51b42d78dde1bec37e8a3d147601fc3838a3285ab0b940f6810906a20c241878a17012628d429b8a2905ca04241a8807f1466039c2bb8419082a28e451782d50baa27aa16ac2c90f4d09160f68109141e2c1412283510dde1bec37e8a3d263628ea122cb0503da0b7c1768a3d0de62b5410e4097801a001c002806500c6003c00980cb01be0344084808b012e0b9412282d50ade130426684c705ae07b41a88317061e19743198a1f14ae4c4c1854633862e0c3c32e8093144e288c31f830a85af01340828a01140e27fc37a8aa5019e280a16ac04f01de03b408282d705aa1bbc37d86fd00fe18cc5708a4b149a290c383c4b50e9518ce4f386fd0df219743198a1f14ae4c4c65f46338dfa1be40498a271416288a181ca1d0126294216ac1ed05ca04241a8831706120c3c1818a5d05aa2b845278a2b1436292c320828900fe290c25a89f7148e142c2978577083a108c5208a4909f21564415882d105e1c9438d871d11361ffc43e92c50e6e0f0a16ac2e5021207b41a8831706120c3c1818a5d05aa105c3a3807f0c5e287c52a8a57145a294452984b5262627da317c093143a2a9451043038b6a4bfc3198be90d0a18643178ae10c7a29345278a2b14861bcc18142d781de013404581050e0e2b84500807f13fe12ac16b86ef0df61bf45048a070e97186c27d82f18ab24cbc22442d7882e1d1c5018aa50de61bd45048a070c5e4bfa122c1050f4627cc4f389b105ae26e457089bd048a270c32187a10e9626f216bc9e7136207b417886ef0df21bec37e86ff138e27144e189c10a520bfc14486410bb64b1444d87250f9e216c198860905ae164435289aa85e3279c4d881ed05ca04241a882f1062e0c244e389b30a52223c50289c30c8201fc4dd84b5136e27dc4df850b17b127de37884f10d2215644fb86da940b1bc42da92ff0c661a1430c862f137618f44e28303859a1a3427d8302911f0b9408481ed06a20c5c4e386f1137a01fc44789ba936f14a4378841d084626dc4e084f90bb627ee2ac92c513ef4c8441547a3820a1c1c3d189f38982133426389bd138626ec37a888f954a033c4df47a3882e2b844de888f13861bd403f89bb154a26fc3a3833b0f464bf44d5488f882e1bf497f86330e8e18bc4dd89bf138a1bcc55247a18df2197465f474b93861bd420b8747137e2a9403f89ba8e8f04244fd42458dfa18c497f4097801a001c002806500c6003c00980cb01be0344082809701da03bc02782450e9612a42b784c1099a131c4f982d513ce07b408487a1143e295452882830dea187c9998253145a0b143a347a183da04240498a23143a1bd4147888f0c3e2a941a88479144213e45e38a1885ab29144f382d48e9707b44fb87a1082e1d2c57089e70212281450f8a550dea4ccc51682df06120d4437c865d14ae190465f4a058126288c4478a050df2289c32e8a0b8c7e32fa502c10906a20c5c1848a27142a18fc2348a2113f7142c52c488f851e1bd416282ed066228943e8861d0e361ee63dc82208f4307b408489e714360a0c4fd888f14961bd49998a2b05be0d4437d87a1149927ee18b8309149e4ca451549f794222b844f9ca13012628344f3c30f15c51d2e0f6888e848b0134084808b020a1c1c4f98417048a12a42ae85650ade130426684c71402281c4ff828f0c3e11e427c89fb0e931e941e44245882e013407780ed020a091450386f5051e2b84500809313ea1d2c3a486fb14121e8616993188e9304243a485768e97142c2888a03154a27fa3a4c4af051e1bd4298853d1406282c31f846913ee2b940f981fb13ce281416781a186621f3c3e887d30e4a1c6c38e889b0f4221f496281a10e6f17f433a4469851e1bd43a54245882e1bf42da92ff0b120ea204bc00d000e0194031800f0026032c06f80d1020a26bc12281b303da4cac57189b1012e270c266888e812f037c08480cb001e018c08280070dea0a3c99984691366016416f873706a21c2c37d8749138a025c169861d095e094a571c1ed15ab04d40e74469851e1bd4084933313660b7c1a886f90df61bfc4e389c513820bfc32082d30bb611a436f488f8dfa16d497f858b02f9091604581050e0e091496f43038db61acc44d889d111d091612284c70109091608489af263a09144e186f5082e2b844de8ad506064cd42bb4303851e1bd428c85310a7a26fc4e3863f06062b8c57289b30e970b1c348874a95cb042416f830706a12b8e181828f0dea07cc0fd89ab13820b3c2ee932495c3105c1b785ad074d2b564d7931d048a270c37a89b126662ade06689b2848b105c26685b525fe0ea4230808481a3022c08292d325aa01e403d84a90aca15b426884c501a20134076824503da2b8456c8ab715aa0a0c1478bda95b30c3c1088b1095ab2adc56a8ad90dea30340498bda95c30b7c18492f895b34c2458c82c717b6187c9854ad597a6024c5f54ab7977e024c5e24245820a2ec45d98ba3176a187c147847909f22eb40e0c3cd0b0a0f22068c08b25a61314268807b00f24b545718ae115aa2b9c30f80e5051e1bd40e08aa525f22b9417880d115b20b1c98540df8196004c007801100c6041400280df0502091455b89d3157e) (q (ReplayFast.packedGroup 6 0x1ee41a686f90dfe30a437d8c2f1c3216f40d68b8e901f20e42bc47ff8af249241d747b98b0e1bec37f878b0bad1e9e03f8aae8f471c7c42f478b869a0d0c0d3474b869a0d0c0d447078b7a00e465a46659102174643087ec85a71bfc37e86fb0df21bbc5f38be317ca19945ee840f0972164c1698a2702060a4c3a58b7503c616f4305885d0e3a1d542e880b88c5f1c8c3c945d18df20b4c513866517ba003400b870712fd0b4e31786f90dfe2f8c37e8be50cca2f742c984b90ba21bec5f386ef069a0d0c3c587a300fa2f04169828f0cee21ec0d8871b021e1ee23d1c62f0df21bf45f286fb0f462f9a3c5c78b0c5e1be437f8be30dfa2f942e886fb17ce2dd42de8e270f4718743d1478b8afa1be437f8be30dfa2f943328bdd0b26174437d8be70ae615a470c85bb17be1e2c1e847a380fa2f023c5c4610c5f1be437f8be30dfa2f943328bdd0b261bec5f38be10c3618bc3a3c57f0b12387a317c5690ae6174437c86fb17ce1bfc5f1862f0b763732332c6f90e8e2f7c332800d0ae60d3c1a680770f1625fa3a5c5d1069a0d0c0d646658df21bf45f286ff17c615cc2b7834d069219942c88595162e1d2c1d487a18b1a05f23a5c6f90dfe2f8c37e8be50cca165458b802512fe1d2c5ef878b8df21bfc5f186fb17ce16ec2e8834d068632d401e81ad16e91d2e2e885730ad20f323a4c06b0e7e1c743aa80b88ccb1be437d8be70dfe2f8c33285bb17be1d1e2e887378ae615a41ad83d08ccb17446438e1907423732317c3d117bd174637c86fd17ca1bec5f3862f0af6160c32c8c5f1c42387c333861b0c3a19945f08bc100fe01f454c8a270a060b642e8872781721c9c3a945d18df21bec5f386fd17ca15ec31785831c3e186c5f0861d178216142b7807d144e161c2b9834d069200342e847278e361d7c070472583d2104c305470b91262242383c573069e0d3403b4633a53a04c2317c6f90dfe2f8c37e8be50b262f742ca8b170b2216e437785730ade0d341a4833b0b0a161c1d48175001a0094013813d12fe289c08281e908260a4c25e80b90eaa1c7442e8af90c0d1756391875a8ba30ea40be8bdd00362c5a2d8ccb5032235222d7c68f0d4e38d227dc2c1042511e61aa83ae88d338940df8d86864737d41ee8e30861710cc181c003101e215c38642f1910a1c9a16bd26902650b5637d86f909d61a82140c78b25220daa129c24b24b5091e2498376848b1e64385883d2455087637c853d0aed06862d8868681bf13dc28d809681a312bc37a828905f6190c065c3310cea2a9c3e94097848e038a049cad700a22b42008c1bd1e65003e009800f0022018c0328105000e003406580df0212025c140834901a206844d489d3009a03b4077804f1396275c57b8417043a276416b84a90aba159426084cd13b6278404989cf052a0c2c4e6421d882e0d240848511098e15dc3a3853d0a6e27744f289db0126273c14d829513c2273431f8469019a27420d0c0d1020a0a7414b82a5048a068407680ef009e094c51d86f5019a0872129c2a5052e0a741a48281064611e427d82d50606287c5098a55096a187c12982cf13e20d1419e833505e113ee1528297053a0d1419e83350502284450d8a4b148612d430f8253059e0bc44f744798212119404983031436283451184b50c3e11e420b86f509de13e43178a190a621d22191c2a5052e0a74263832309f62b8450f8a1314aa1bd499980cd145913ee1528297053a284450d8a4b0dea4ccc0668a2a8647131c28882a5052e0a741a481090126286c5068a23082e1d1c2bb8a210a7a289c31f8469019a28520d0c2a5052e0a7408289af034226c2178c1cf02ba069a122c29701a20c8c4fa89fd048a013404989f914020b562608ae0848b034414b89f5054a0a7408289af0343270c37a9333019a2af2068c345067a0a04082829f05460a6415380d101de013c0d08b0116162cac03d8b27096a187c12982cf260a2bc20d0c2a705320a8c14f83490502133c03d81a1082e1d1c12282d5160e2d0c59e8b410dea12d430f84f105e109160498b1315fe2c3c58a84f1096a187c23c41a1868a0cf41408b3b16062c3459b84b50c3e094c167930515e50346153829905460a7c1a2833d05022ae455d8ac300f62b0425a861f04a60b3c9828ab4812f037c065808b0026003c008806300ca04140028007001a025c06889a913a6013407680ef009e272c4eb81a1048a1bbc37d86fd25ca278403f870713b10916122807f13b20b5c26089db154a033c4ee41a1811627340d086ef0df61bf4972931b13c106864e689d3082e042412281a113b20b5c254855d0aca130426689db13c20a3c185c61f08f213ec27c89e313aa1e942e883c685af276420b874705aa277455289da8343274c26381a0848b1bd412289e085ab105c1b783a70afe0e92122c4170de21bdc4f289df0bde07c42d741a1939a274c20b81090a2215dc29e853713ca276c3788093139e0c3c072835103d607c409389c913be0b3c12289e1051e18fc25781a0848b3c7423084570d0e3c8c1c684731e3d0346084808b020a4b4c96a807900f612a42ae856d0ade13442628abf16022c9c5958b29009a013c30f828f01262bec5928479161613ec1878b2d05da0d441fd85ef0396195c13e409781be04240658013001e018c0328105000a001c00680d1012e) (ReplayFast.packedGroup 6 0x15842ec83e907fa30ea4f2c5730ac20d3419d89e493eb02c44ec472593b21bec37c856106760d3c07d8aed01fe017c60b840f001a1bfc37e86ef136e16dc0b5816f004226340f489f500d21d0c41a886313ee16e439249f7999e1bec37c874b1742064c67549f58df61be41a6833b009a073c5de49b78df61be42b0857319d226dc6f549e587fa075c4c549c583ae2ef24dbce0107ee0f7c61d498b8df61be461d805f177a177c37d86f918761bfc5de85f700a233b24b9c863106a1d0a44bc6fd0df2195a448c98d11222d4a3e8c29105262d4c3ddc02714bd1e9e05d8a5e8ecb2f9c32e80908ebf013c576472780be1bec37c85730ade0d341a4817d074e2d4c4e28c168e47064c6a34721892602a2048c6fb0df226ec0488c468e3b20d43b2471b871e00ba048c0911a2119de391877281e31bfc37d81210bae26a407845af8b2a0a4495f860a8a070e3c016431f80be1bf437c8bfd0b2a2c8a078c6f9069a0d0c65a81ad01e22504022897281e300ec01e8a8680ef0e3c015405f8ad2017c4db85730e820f3202fc6f90dfe017c55880770df6316406680cf17f216bc62640778df21bfc02f8ab10df6316437e8c570c3618744fb405f8df61be437f8c590dfa315c2b9834f069a0d241a1833b00be022c078807725f2262c52d81c1024200ec6338015169e26dc65e861d179e357c2eb89a9196907062b9856903810b4e2c283cc81e31bec37c86ff18b20b6428186fd18ae003418f8c3f01e2296c25e82d281ef040439340f18df61be437f8c5905b2140c08086fd18ae1bbc2b98569069a0d0c4fa807d179e03843b087650e3a1c843dd889701e21ad408785b9036203da18fc6f90dfa1bfc62b84b50df6316430d82d90a06040407087610e3a2064224431d896a0b4e08082930e4d07862dc85730ad20d341a181ad01ef0f344d4812081e31874147822080bf017c38d875f0df21bfc37d8c5905b2140c032c10101c1018e08080e280bf1be437f81010dfa315c3a9805f14b612f414980b480bf017c4fa8d0f00c326dc2c489e480bf1be437f8573069e0d3402f898b017601da02fc6f90dfa1bfc62b805f188a12bc416876b0df6316428181010dde018c18e828905a6027c05d8aeb0a4e156407b806500c2319a031c87b0df21bfc37e8c5700be3114257882d0ed61bec62c850302021bbc4fa80bb0ce6190c169809f15d6149c2ac8a0101e20194633405f8df21bfc02f8bcf10f61f4437d8c5905b2040437e8c570dde15cc1a7834d0142028c57582d305120bf419889f5017601f403b8c3f131612d40f281e10cee2d3c5ce859113d5017e3e8876b0ea61bec37c86ff18b20b6408086fd18ae1bbc2b9834f069a187414789ff14b61e9c2a284af096a12e46228c3f18260c7c05080a315d60b4c17e833100e6262c02f8062863f280c687405f8dfe1be42b78349063e079402f8b4f01ee009c57580a125a5018e37c86ff0dfa315c3d384b9182612bc62285450ea627fc52d828f0fa21dac37d8c5905b204043778c930142028c57582d305fa0cc407b81e500c62d3c0138c66940320b43b586fb0df21bfc62c850302021bf462b86ef0ae60d3c1a6864305a6027c57585270ab203c4030807313151e9e37c86fd0dfe315c14786fb18b21874377887b0cee1d4c4ff8a5b0f4e1bec37c86ff18b21bf462b861d042a2804687863b140726dc23089e49403164437c86fd0dfe315c14786fb18b2187410a82d90a06040406d8573069e0d341a480bb00ee262c01d8121140227340be810f04421eec38e876101c128062b9856f07520d6404347a78b221be437e86ff18ae0a3c37d8c590c3a0b64281834d0692324c3d380bb021e319c0be8151169d27fe1478101097a02d24fec6fd0df209a432c478f8eae21843c749f990fe1d523a4c1030e9127de61f807f179d206e390881a93eb1bec37c86ff18b21bf462b861b0c3a30fc03e8bce93e707146c649f1906a1d624f7c3c90bad27162cb89c4939f31ec6dd837f1b91273637f86f9139a164c4e749cd8dfe1be44e68c1293d70d341a486a49123165444847b98882020a3a0c58513ca1ee238fc71f0e81209e391882693cb15cc2b483c88ed322743b447038e061dd24f1c7af13c3221c43749df818e029a4eec23d0c99276e06380a88e071c0c40749d98ae60d3c1a680730055275637e86f913a91c36386800293af34346d78349067609e4714824f05a5275624d865693a702ec05549b78b1604842c48583136e26a46e649b78b061d2a4d4c6ff0df61be44d489b718b127463a58ba0939f16645a749cd8b2a2cba4e2c019190926f637d86f90dfa316c37f8c590ae615bc1d48c170b26005c64249bb8dfa1bec37c8c5b0c86311a4dbc5bf174126c637d86f90dfe31642b9834f069a0d0c03b81b1131a2e8401e85bf196926a637f86f9135126be6d992551b2d26a62dd85c117392626139865c82430d3409086f90f721bec61786ff18520d0c0d88b8f0b7a16c24bfc1451afd224600a8c8490fb48942bc47a782024bda090c7b9069a0d0c0d681208e0f12f405c412182421be437f8c290f721bec6178b8f0b7a162c71341218df21bf461686ff185221f42c98c050b2a2cd444889890f721bec617861d0c362f2c6108121171e1c1c3d348918ae60d3c1a6802500ed21f62c0887c911f0934169487d8686)))) (q (q (ReplayFast.packedGroup 6 0x1a40cf86fb0df20d341a48267027605f40cd87ba833f018470f8d470df61be41a48343047636ac10c8bd081e303c4076419b833603c600680f0833701a437d86f90dfa316c02f834f0ae60d341a4807502fa2242078c3fd190a0e3c6e440ed87fa0d8c37d86f90dfa316c02f8c17081e164c25c80f1070a1fb443087570336317c0768a5f052602e2076c6f90df603b45e8805f0dfa316c60b859301e2066c62f8c85081e12e41fe8363070a1fac43f882f0dde0d3c2b0833b017601f403c80fb1a1631045598aed01de13f42ac40ed81e2017c37d86f90dfa316c60b8593033632140348c5f00c2387c6a3840f09720ff41b183850fda21843ab87ef106a1f5c377834f0ae615841a6833b051e086c05c8a5f017603ec6858aed01da01cc19881e91319066e37e86ff07fa15ec37d86f906e60dd42db805f182e103c62d84b906c6164c1c287ed10c21d5c3f7883510c61f5c4418061069e15bc2b083490676075c07d8aed01fe1cfc248819b191203146458a5f0cce02e20cdc6fb0df2158419d834f01f62bb407f80690dfa316c02f86ef069205ac3a5827d17422f9c0f1828905fa182c198819f0336326239fc6fb0df21bf462d805f0dde15cc2b78561094218f433a83270cdf18242ec83fa83af15fc63d80bb13b103c637d86f9182e01a41a78573069a0d240068075131a017400c8b5302fa15fc65240698df61be437e8c5b00be0d3c2b9834d00d201d44c681d701e2305c2c085930cdd03c62c080f10df61be40eb8573069a0d3c0348075131a1bf462d805f069205ec5a985950cdf1e4467440f181e21bec37c866f03ae017c2b9834d069e01a403a898d082604141fe80610dfa316c37785810e860dbc62384af0e92031c069809f01aa2acc5ff865d18a60b2c39f805d01bd1d262c086fb0df219bc0eb8573069a0d3c0348075131a018437e8c5b00be2bb405782730e7e01740268bbd026a2d4c2ca8cb28e8716041fe80f10cde1be437d8573069a0d3c0348075131a018437e8c5b18760ddc050849b15da013c39fccef19d2198c67840f18df61be433781d70ae60d341a7806900ea26341fe8a5f002e005460b8b530e7e05844de874306de262c09a89df01e11d0e2b9834d069e01d44ed80f1810602041ac89eb01e11cfe37c86fb0ae60d341a7806900ea2634082866f01161bf462d84bd052602d43ac883510c6075c00a8b5300be104c0f486ef069205ec2c881e10c1519be0eb86f90df615cc1a6834f00d201d44c6810507fa0d8c2b7856106920cec06280fb14be2bb400b8015182e2d4c337836f1876262c0278cc9011a2b545f3466f8df61be437e8c5b097a0a4c0308c47011e149c68780b50ea2227440e847f0cc6160468541d780d20ff437d86f9069e15bc1a4866f018a075c52f466f8b0219ba393d26902611c1e42185788cdf018464486fb0df21bf462d805f069a0d2464285950cc62d4c645817b093626220ebc05f0df21bec2b9834d069e01a403a898d03d20cec05887430bb2075463586f90df61c9a034c10f0df61be437e8c5b00be00343af87a700d200940118b5314be165414887d1020612f43c780b880d31d7c4fa87a7001a018437d86f90dfa316c02f86ef069a0cec4c681050e0e16545a9802702be297c0348d95052612f405c8cef0eb2078441a88630e92181a034c6f90df61d7c37e8c5b00be1c1c2ca8b53004e297c0af898d020a27d43d3800d0dde0d3419d866f0cda02e43ac8755106a21fc431873f00d2078430385d903ae1c9e0e28bbc8e0f1be437d898d020a1d7c4fa87a7001a043c37e8c5b00be1bbc39385d90c12217c43288610fb61d5c3c987d116a6009c52f82930e0d1f4614881588e4f0ff43af8399069a0cec393815f03aa04e2393ce1d19d21bec37c834d06761c9c6bf475f801a0ff41b186fb0df21bf462d805f0dde0d3419d8c17081e164c25c83850fde20d4431858119d24a9c4c6802d03d2057c3048d7f0e931764393c1c713890ff63a486f90df615cc1a6834f07fa01d44c6875f0afe1c9a3c8c05d19651d7e2c687498df21bec2b9834d069e0ff403a898d0ade0e943a48c170b02273a3a4c5730df61be42b487270af60f444d88c2e8e4b1f6c3f843fd8df61be437e8c5b00be00341fe85930b2a305c5a987a7004e009452f898d052612f420987490df21bec02f86fd18b60ff42c98c170b2a2d4c012898d004e1e9c006872502be27942ec874380be104c37d86f90dfa316c52f84bd0526040c37780b90eb220d443181e10c0d1c9602f86f90df61bf462d83fd0b26305c2ca8b53004a2634209802714be12f414981030ae615bc2c883a30f4e00342b080b90eaa21fc39f80690e4a020c1fb80c70ebe30ea392c6fb0df20d341a18359185e00f40d38ba087fb1bec37c86fd18b61c943e887250f4e26dc1d089f50df21bec953898d020a00343c888350e8601a403583fd10ca1f6c3c987590dfa316c4fb8b53004e1c1c52f43fd80be1bbc30483fd1b7527de37d86f90ae615a41a6834302b2043c2bd83d1036230bc01e8ba08f231be437d92a7131a1c944db89f50f4e003437e8c5b00be1bbc3c888630c1217644f2812902d62d4c148815693eb1bec37c805f069e15cc1a6841300e626323d3c05f0df61be40f381e916a600944c647258df61be439289f50f4d0ff637d86f90ae6) (ReplayFast.packedGroup 6 0x65c4fbc7cf0661002e0058a1113ed284e0a3926a94230d5412689f4941f0cc43ed87d8941b09340a3872693ef09341aa89f705ad282e103818914034b743d849f7837a3f12005c24d06aa27dc50085791076221c3c1800b026606f47e04a0987763c8a005c3550af220ec4438783049a49740058a0782fe04ca005c35524ba0aa41268579107a21c43cc89f7030a06f47e383550af220f44388799030a06cc428883b110e21bc3c1800b09aa2014367864902621654502c5c514071ab435448058d4e1ab42e287198bf617ca005c1bd06aa15e4420882910221fec388883b110e1e0c21983b1076611b4238840307760fbc402889d0e3204c4001814d0015280612689f706aa15e492e883b108220fc15582af110e20a442b87830e221ec4101813306aa06d40988d411a8a0a2c00183310fa621fc3c6815913ff001479249f786aa27d62bc883b108220fc443882910ae1e0c38887b10262080c08a800293e70d541d8843307662154201846d08e20fbc959881490ab0d541d8843308620ee4233844887ff0d4c23889f287f315e4909885483b30ffc2af83f883a7074c19b81d881230d4c04849f389b64a124f7c35310f927ae368888893cb488c3d749df8432046239ec7cd0e791cee414873a93b711ec1b649d98ae615bc1ae83a2912f1bec37c8ba917762ee45d2868d112e366a4e8cdf10bfa37b24e7c6630c951e9e37f87a7139e16642ca8c06939f1bfc37e8c370b2e30223f0c35306da192c3f0887390ae21ca445c85711151e9e37f86fd0f4d27360de89f2938b0d4c1b692230f2d1f7644387dd06d30d4c1b449bd8dfa1be402f8c510b2a2d2240ec81d19e926ee37f86fb00be312c3468bf2936f262c3ef49b18c362cfa4d7c6af0af21a5c95c883c8ecb0d4c3b2498d86a64a94099498b90e221524c4c8850eea046a4bfc5bb0241222634c921d111125e637f86fd181e31242cc8b448e27000c3898788912f36d41258d1491231b4443888550bd1223e2bc80030e26210242fc4730fd9214e1e981b30bed1f463e88cfb135e093c6b2475f8dfe1bf437d875e8f271bf437c805f139a1e4c2cb8c1490870d5c16b482788f6489a40ec33b069209dc6768cd719e2336c368888e8fdb0d4c1b687eb80061f7444387048faf499421947d1935e093412a8cfe8f7f0d5437d86f917762ee4346868b25411eee15882528f4f2ce459d859316491e4e37e86f9139a2d423c8c6d10bd11e3e94c81888ee7221c4294765a52604ca3afcc55169a1664608475b8d221a3c03047599c4a0f746f6475796b6176c5ac4755877606643a1475199760eec712474999860eec7154743a562061a39fc5e10bbe017a392c355246519be4bc898500a6254232ec6fb0df21a8c06b86a08c13048437f86fb1836176c5c385bd183912c605c83850e4a1d6a1fec6f703ce165c30543c383ea01ca1a7c0c101090c6e21381fd00e90b4e17686ca85a310541fb42cb883a141c2bb42818dee1822050c10b014203ea10dc42500e5078e0ef860683c307d40d641d78ab6157c1e6419f898214dc20b85768337102c1e140f18dea12d42ac40e182020b2c07040ed81e61374413877281c712c404780b481bb041401d850101c5031622c843c81230a04098406985a60d82030c6fb0df21bf462d805f069a0d241fe806900c202442bf8ce90b26165460b8b53071e05f2048c06103c233ac03486ff0df615cc2b4834d0686069c4f7406187fa1bec37c86fd069e15cc2b7834d069203b4078839900ea263404880c500c2028404f8be70cba26ec645805d197d01861fe80ed01e20e641a786f90df615cc1a68075131a0cec576804d177a073c37d86f915da03b41fe8573069a0d3c078839900ea26340278c3b06de311c29386fd18b612bc034838d069215bc04880c5015e01345de805f0826041403086ef0ad20d0c133813504762d4c5e8857b01ba01ec3a58ab317420b4401c8097078e140461740dd80d21be437d80610dfa316c620861f1ab204444e840918df21bec2b9834d069e0ff407680f1073201d44c6838d00d201842b785690ac20d241a1833b14be066c63d8463002a02145a9823b02e627f406e80fb09422bb4048804d17ce04d45de40dd80d20d241a683fd01da03c41cc86f90df6297c2b9834f00ea26341c6819b18f600545a98173025201841a185690ade118c042823b03fe017437e8c5b097a0a4c082808b04ce02d45f380a70ea21d5444e887f0f7e1d8412b831b05e603745ff80c91565066e37d86f90dfa316c52f84bd05260ff407680f10732017c2b9834d069e01d44c6841303d204142c886ef0ac2066c0458247016a1d6441a88630cdd066e37c86fb0ae60d341a783fd01da03c41cc8075131a15841a4833b01f62bb4026804f177a30ec1b78c47112e023c0488c6f17ce005413e813516a503c6076806907fa1bec37c86fd18b6017c1a78561069a0d2419d80f10b2a2d4c0be8025004e263452f819b01f62bb4026804f177a30ec904836f0ec9066e02f8069069a0d240be83fd0df21bec012898d0f4e27d400686fd18b6009c52f84bd05260784377810501721d6441a88630c0e17640ba806106860cec0cd920904ce262c11d836f13b602020cdc1d5027903c607680690df61be41a7856f069a0d246a3819b14be03c464280c502fa067c4bf8b52833f)) (q (ReplayFast.packedGroup 6 0x210c3ec4847830a21160c88f3c8fb319343ec84329087360c6c3846508e2444c1bb837507a60fcc1d984d50d521adc3d29104842f0d5c0c9821716111f4e08c811f027e001c8818e930f6302ec38d4217842e0904124824f03260d5c0d992ad0af2486c407883713c248e4938921f107a493c4188187257a0aa410082ab0232047c0ee80070f621f4c21984d509b2210c218864690874af434486cf0dba20144538d89141d10c695e85950cc619a421885c68fa708f4232847108ce11b432187d3075e3a3c4e99048875f11943db83d3075d085e0c983570d12085c584484189aa280a38bc3570e2d20d617f9326896312ec25840ed81fe03b22d7c1e70b5d025e08080969053040454b40df8202037a412c29715b10c7627e831c83c71bdc0f144f986aa48ea071c10301c5066e27c819a83431bf40d047db853a4bba379c297162119d637a86748ce31bd433846db8de21b6a36ec6f10db91b6637886d88ce71bd4339436786a60d9a1b5c35306d501ae082806a80cf041403346058dee1812305c6f70c1502e608180b8816b040c05a40b7820602da359c6f30d651ad637986b4875b0d541d643b386aa0eca303c6f70c0d1f2e3ed87ca8ecf1f6c3b34809906a20923f7c83510111f3641a87ee8ee320d43b840038f9a000a3dac7cd0f691d3e3e6874e8e9b20a43a6473190521cc2395c8290e55201e43088069003218440047ab90c21eaa40fc87f103d206643f88188f8b224c3e24821913a208241fc85710d120f643888508e5f21c43974837910e211a394c8870e5120c64428866905f22144224579908215e22acc8370ab120b64188558905720bc2ac47d5905a156238ac82b0ab10cc63ea833080071c5400147058e0a000a217c357085d10ce1ab843281e703fc07940f581fe03d21b6c35306d90ff620783fc814314ec05042d18a620b42169c6fb05a50f0e08683c28437043410d483b85ba05b2070c4f701c1205e37d92e690231cfc9544071821a01c2037c10d00dd01d6086807480e7043403940fb820e03ea30ac6ff0c29184e37f86128c231bfc30847fb8dee482a366c6fb0d991a1e37e86868ddb1be437646858dfa1a12341c6fd0d051a0637e86808cff1bf433f46eb8df21baa374c6f90dd11b9e37c86e68d971bec36546c98df61b22363c6fb0d8d1b1637d86c48637043418d47d3a0a2274c74b43af86aa0ecc1d7842b0c4e10c23dbc5f506e217ec1bc859a8f6335e46be815706621f4c3c6c87f0f191c461038a01030d10c61dc8816842f06cc0c983550af2491441d8841107a20fc15482ab055e221c414887110ae21bc3fd881110a21ec4101821704321edc3e1871108ca11b423884671afa44447ec843106ee06dc26b83d3102e0eba3dbc3550af220f44388851108220a440887fb1076221c4379245055e0aac15487b70c9a10cc3ecc6cf09aa1aaa3dbcd8b1b1211b4233843109ae3f740db8331102e1f642e487db11321aca218c35508620ec44f984f9036e205a388c3550af220f44388851108220a440887fb1076221c43782a90366064c3e1846508da11c4233871109aa135c40286f90d9e1b8c32486f50f6e06dc40b85c7075e20e62fd83d30be9205e1db87cf0fd30cc42ac8bc30fb11f3e6b385891b1d1ede7ef8cd31fa60dd435483770d6e1e947e8471186aa15e4420882910221fec388883b110e211c0d983b1076621541db83d3102e000c4498007022a1fa41c1859f0f3317ec2fa40f186aa41fc83e9075210215e441e88710f3203c40c287a983323c62078c3550af2210441488110ff620ec443886f108e420c68b8d1b0f6e09241208843031e065c19887cf0fb222743ed889b0f5220dc0e48839085e10cc27884d90dba191c07883d9076e0eba421c24104920d542bc883d10e221443cc8841105220443fd883b110e21bc4238d171a36061c1558fb7036e0cc43e787d9113a1f6c44d8837113220e4217843309e2136436e86470cc603c435983b70b9120e668b8d1b06aa1194236847108ce190c83c837706ea0f4c1bc83b324ea135c2ac47b783660d542bc883d10e22144420882910221fec41d888710de4914154817f0f861194238907906ee0f4c1d7878387763c623bac7b7108645548ab908f22b20d5c0a381930af220ec4208839110e20a4442878310221dd492f811b023208f412a8007042a415474f80bb015602142328441085d210e12689f5142a210c8ec91d70326051c509812d0002285e4c48780942b27d41268843218127d61268a1513ea47648eb8193028e28340008633023527d6126835713e928560de8fbe8f87193421986cf09aa20123dbc35500161edc8b39095028e4abc0de8fee8f6f0d543db91632122051c0c98579107222143ba811b00123d323dbc3550f6e1f0c3f3c19316111f0e1aa8d1d1a4215e441e88710f3206140c4818f032e1f0c128824314311f0e1aa82d68f6f0d540dd8a15032615e441d8841107a20e4443882910e222143c1884710de1c4440887990eea061c50b82430256046c08c8009000e3d3c16383550fce10cc26c82b30f961f0c3ed889d114e1edc10f86630b3a191c37b86dc8fcf11c423386430b42167420783830fce22743e182b2942f497c50b800294330cc415992c70f9d285e0048f4e942b06f47dc4a118d9e135426c86ab0dba0aa444d8187113a) (q (ReplayFast.packedGroup 6 0x6cc0c382a9101e493c41e857924724ab44f08861027a04e4367823d027e193408d846508ea28b450c8a30947f11944424a3d80123e5251dc7090e02487c9278a39830e047c15484f2946f0e3c1b04a35827e04e2519c7310f3928c60048f0d11363d3a513c589238e08645138a14945f061423c88398b8e06cc41c4a2d80123d7a515c3bb1ebd288611e813d027606cc09f8a20945306cc0c24a2780123dba512c37914470f4c1b94a21a4fa061235bc6b70d51287e41e8799830a171c0d98798943b0ed4220836093e700244f94a1b80ba0014384872f008d224e94b877d0f3a224a50cc19306ea1f041c783bb13e603c410c8a158406494408f4a1384ce04f2508c267042527d681e889b212527ce0038e489137099c27d489382360614443c13f10df06cc09c47c186ee0dd41e983f308f21fcc3fc87fd249e490c3cf8203042a1f0410c8d471a8642943d280e708ba021a3e0c0f1033206140d98139027e053c852858921bd053e004811a81e33d7c2c48f968093053c02480f121010926331822fa55a085e4f0864a81e316348824049842e012407841c98d12192c32382490482284206dc603031e171a024c357255a278443781c9009243e43e087cb047a08bc3258663226d01260e4886f06ae486c90f857924e248e439892ad13c20124828824f0c96198c2c59136809310bc2208f3f1126066423c81851fba01440238049000a036c74b887f8176020a218c83311490cc62c69108859f0aa43ec41c990de0d5c90d883d0af248e495689e1106e07241678887066211e41ef8fcf086213ec33187ab847a192a218cfcf1fbe08bc3e5433186ae15e493892ad244621fa167c58b11260ec423c84d507a60dcc1bc88990cc643ec7a082c1140621c20e4c86f06ae494c921921b243e15e49389239085e10cc26c84d70862224c23c889b040e08140c3818904920904167818f03920f7c1ec8d6f1ada27cc50784430ab1072666a8cd103921eac19849f38b16445a44dc3570af248e423c9271243620f495689e105520aac157889a913b1ab4353489b8866135c26c84d5113a0f7c1ea8cd519a2226a44ec43309ae136426a8d6f1ada3f4c1ec889b8d521aac3ec86ad0d9e09042e186470c0619a43f4487f88660eac1b6887e88630d5c2bc92710866135c90d883d243e48e495689e1106e162c449847907a60dcc1bc88990cc63d040cc8871030e0b3415482af08612266323859b0d9e17ec2f8443186ae486c41e921f0af249c495689e10d12364c7a08fdf1b1e06640c28431036609043e1489387761634799488587a60dda437c47106ae203c418857924724ab441b888510de221e3e790f0910b0d5c40788312436487c2bc9239255a20dc4428187033211c44378f34910b0aa42388357101e20c42bc9239255a278441b886f0b16445c331887f0762135421586230c4e1ab410086a70d9e192243fc3bb1e6921c60cc83bb0b9121be232858b06ee0dd41e98379076611e421583bb1e8221a633186230b76166a078c3570af249c491c92ad13c2053c214868901e20b0427d823d0fb2119423890791e32215e1dd884786ee1f4e1e984788f9f08b43e5c2c10421095e938842e842f44bc12b821722220d5c956922310aa3f6210bc3570af21c1c91c821684af0d5c232847122220ddc1ba83d304ad1c2e3108204842f000c10b83731e760f4c359c3bb08f110c60c281b7163a1c2c35985c884af085c920847907763cea10bcf3b000a440c1c78e92829f0d5c10b814f21ee4ab42bc880f13c248e4938883104ae0ebe16084fb05f708f43ec425788ca11c4889837707a60ecc26a842b0582084435482150d5a18dc3149134829f085c1ab8193075e08f495685792436203c41b89e1247249c490f883d249e20c40c28187257a06cc17d814f04ae1f0415481b30d12218421886cf0c8d1f0627d90f88863198c33587c108611f1e27d8d60886319ac08c81dd0866136421847c1858e0acc3e392f5043d095e27d90f4829f0aa411e835708e2119c23a846d0c861f4c42b814f042643e20a7c4650f6e0f4c3e583b308f2046426b842b076e053c31387cf10661f0412b47d38fa643d21d7c193042e0d5c95685792436203c4f09271243e20f49278185030e06cc1548847075e192c33187c321f244dc433c2310421218640285f90f6313541e983b2875f064c1ab921b243e061c154880f249e11c423a8857075e414487c8211042a48a408c8007027e441c3d88e9690af43c41088215245221460048f34875f11b4233846503260d5c90d921f030a061c17a81b3107a4af44078831249e15e491c92ad13c220dc34487cb023207740a784310f6e19241d783d3064a28441d944318862165416685c48f970aa43448215058e08446b0837707a60ecc23c84d7076e0acc3e58558908f0d5c89890f50fa61f0a421c215023d1f4e2388475222241343e984f3842a0842206d2390765085e1ab8217226644bc90d921f1086211c127904f06ae203c927921b243e15e491c92ad106e488c206885109e6444c7ed885587be0db2428c845030d13ce100817f023204fc0a88e950f624412206c1b31b023614899846508e2119c236864322261edc1e98375076611e47ed837909e606dc2cd840d0c0e1e8c416484386ae494c921857924e248e495689e1248a080c1548219226a) (ReplayFast.packedGroup 6 0x10c436e4afba2ea10cc1d5836c95ef11c48ba4af3817600ba578c58d055d2bb61bf836a95d7061c2e482a914052b9e3ea8ae3a5860382560c3570af248e42c68ae1243620f490f92ad13c220dc56883b108f2136426b83d306e60de42c58ac095c311941bb8ad987a611e4568c3bb1ec52b0655e819914ba198c7d14abd81b64af40c281870b8e17240d982f50c020b3409c813f0b42198c334866b1c5a1fa23ecc2cd0fb12a660db83572436487c2bc9239255a278441b9223055e2af454b81b3030a2b0454c86630b1a162c5684a998c962a6456bc23d15ab04fc09d4ad1a2ee21547fe4ac186ae486c90f92ad13c22a5c0d981850af248e441b8a5d0cc606642c6858b1ec92af655e847106ae486c41e921f0af248e42c68799958211e41e9879903323d62561c15f024d2b061dd8f58957f0854313c6630c4d2af62328357101e20c42bc9239255a20dc2c5837506ee0de41e983b308f210ac1dd88690b1a3d9212bc2570af128c61ef8479245e0db21ecd283085d06de15781b706ae486c90f83d902b63e54514c139033228a21eccf9503320d5c8138abd1462075418783d9027528c61ab8a30957b0eec7ca4a3182720f660af8ed714363e5215bc2b7042106de1578a31036e28c41ab92ad244616341ec836d22e10f6655f9170836f0d5c238846708da37a46f38abd0af2486c91a9239243e20f47b784d708f240140cc83d9030a171c41681b70f460a0255fc3df1fed2abe15c8abe94871fd43fe89e10f3e28a454b4a319462290c232837707a60d5c5578578957f0afc1a84abd87763dba518c19914612aee15481869573072c0ad81389567057c558c215024d2abe91c8479077628c62c68f5e8c07001402e8046855f0abc301481583262922301ca31102a2a943014a5b86f20daa301c357102a180c85c921b243e4ab44f08185036611c409e823d14b5180e40a8603154b06647944603902a0d5c90d921f0af248e495689e1106e061c0c281b305ea04f409c823d027e180c52dc64b0cc643ac2c490a88c07352c6a7846508ce11d4236837506ee41041bc83d304ce16842cf83b3212e19ac301860109ae0aac3f4481586ae203c927921b107a487c2bc927124724ab44f088370d12064c95e8187030a06cc17a8a5b154a04f411e8814954b06cc0c98471150f04e409f814f1ee5296e09e8139047a04fc0a78119058e296c40ac64d0c9610bc21986630cd2136426b84490dba4c8440a4a5b88ca119c236837506ee0de41e985a10b3e0ecc33586030c02135c65b87e894630d5c86e81932436203c90f924f030a06cc51e89a9946a046a17dc47108ea40da157c2fb14620d5c40788312436487c2bc927124724ab44f08837244626a41578a87152e06cc0c482cf047a0bcc09d813f153219ac33481970332063c52d84330dea136426b909f1a463eec3f483df06f60d9a54cc6470b3a1b3c2fd85bf0fa617c254bc13d027208f432686cf0bf217cc52ac41914a92a1e4d48a4294bf0f4c3268a598d9e17e2157c35705f615e493889a91462486c41e921f24724ab44f08837251a293452c81b3055e062252ec64b047a04ec09f85a10b3a0de42df87d306e50abe0cb8199031e1a2415787d9047a13ec78d47d98c9a192c37882f90cd60acc96387c513ee227c2a486dc855f0aa40cb818f055e10cc26c84d7086613543ec823d048204ec09f86ab03661b3c2f7864706e61bd433483790b3e18043f480ff020a01546654a5b94a2198c325823d09f604ec78d813f040216742de862494b304f409c823d0c9a1b3c2fc85f307e229560fd8bae949b061c0c282a9036629324d4ca3106ae486c90f92ad13c220dc23889a914aa295e0cc8f1e94ab06140d9813d027208f409f8a4b0cc642ec529c589213d26a6236847508ce11945188357243620f490f857924724ab44f0883706ea0ddc1bc83d307e20fcc1d9847909ae10ac1dd83b714a6062c2df85c10b36167c331863f027e26a409c85ef0bda30fc62c84c70a1e18d46aa857694a7061c0c292bd055206cc17a813d0272218411e813f0d9e19242cf86630cd6180c5298a512116099c81a4a538556294469187e894a316247954a319462293e0c98a42949b218409e89dd8d9e2772518c357101e493c0c9921b243e061c0c282f5036620f42bc9239255a278441b8a30949719242ce86cf0e3128c62388a31148929260a88a47800e046a522c139027e053c08c82150f963d6452282191e9129162c48f74946311b4233846505524af41ba886106ee04f409c83790d9e0f4c11e813f0c920ecc23c859f0236053c08c86630cd6135c1db8603000e0b1c50c8c9f0fd128662c4838f1c9d0bee50c82fb216a11c45188a4386ae4ab42bc921b13c249c490f883d030e061415481b30f861f0611e813c85f728641ab92ad0af2278493887c1212627d427d82c108ea0bea3e0ca190f8228c60cc8f248f830d5c50c921b107a487c2bc9239255a27840c38185055206cc430813d0d9e08f432684650f820eec7924a2785f604f250cc19306ae486c90f81850366061c154880f249e20f42bc9271255a278450c8a271461290611e84fa94630d5c09e8139047a04fc08c82150f861f2c238914a944f0aa41ab81370f86289c2389170826f08f41008137027e0462513c357144e11c43e14a1983260d5c90d921f030a))))) (q (q (q (ReplayFast.packedGroup 6 0x45d20a9c19302960d5490d921f030a06fc00581dd15a1052e0059077001607741aa8193220e15e490d9239243e20f40c28a3701b70eec799400b83ba054c335800b01b6052c1458b0d86aa15e491c847907ba2baa0a5c0db08e2052c575c3550af248e423c83e51f7922761aa85fd255a15e490d87732472487c41e85e5076206242e186cf09aa0aa444e414b88e234bc695846d08ce0e0c2bf90b482930d54956921b255e483c90f8149030a065c0a5438386aa4ab490d88370ee6487c41e8382948f1e7c0c24a3d85261fa242bc38906e5036e06d81bf06aa4ab42bc921b0ee648e490f883d03120aa4145847907620f4c1f284d50bfe17f47e187d9871a0dca2ffc5c30bca1ab436786a6851706fc1aa921b243e06142bc9271255a1dcc2df828b0bcd036e23281bf06aa4ab42bc921b241e1dcc91c921f030a063c0cb8b1308da119c06d86f70bfa17fc2df8d4116220ec206dc5e50c8a04ca005c66b001642e42388355255a488c1b683df1f8d002e42b866b085215fc1aa921b107a487c95689e10b721a2486e8775001613ec11e8f2903320eec438818701b61f6242bc66b06aa11942bc923910ae3ca2502c145148d19ae214857f03260d5490d921f030a06fc407924f255a483c2dc86890eea2c1451e8aea89ff07140c2415383ba2814841815320f20f741aa857924721e0c23c415383ba281484184ff06c6054c1ebc57f20fd054e0ee908306aa15e491c86d724e2486c41e921f255a1dcc41b8d1b1a2e17f40e1866b03720e0c0c7819708f20ec41eb84d702a51b5e26c83e1076519ae334859b096610ba27fc3631a36345c1aa846508ce11b4589907f255a15e490d88370ee648e490f883d09fe0e0e2fe81b90386063c0cb838289ff11e41f28fb687070ee41c141c383861b5c2f241b98bfa061c0c285c50b8e0bd40dc84ff059a0e0e1db81538fd220b433585d10b3616740a98382940b2c5c502857f03260d5490d921f030a20f42bc92390b72012451b819306aa486c90f81850b7201240e292ad24460ed45868441164d2ca61ee836c964f0d841bc8fd307ba0d9a502cb170afe064c1aa921b243e061441e8579247216e40248a05146f11e42ef85c6940b16e4024819306aa486c90f8187055220f42bc9271076a10bc219844109aa2c7451b8a04963b001c94b4a059d2617f45024a0f8326283a58bc47103260d5458b91152436487c0c281c51fa52c5e23281930b720d54589837500920e3c90d880f243e493c0c281c51fb2205472b43e386aa486c90f81bd07c64a7a588c4d7163204ca503c25502650bfe1268a0683bb0bfc0ee8b11164e2ca40cb818f162e0d54344921b243e06241aa92ad241e04cc126825104860acc9638d271a4627da1f1c355255a2784907928d05fa04cc1f1824d04a2090c15987c90f8a1dc444f80f30dba015432381050dea2c72593cb17164d1f0e1aa92ad0af2486c4f09271243e20f455d87c296532c5c1aa8b09164f06f47dd4a07a55a49149078a06964b48bc1d94a5fa446278452f836c96472a9c45042fd86aa4ab42bc928d241e48e402c813307660bf4126825509b20acc07987710f912c6e0de813282970ee41db8b19026604c40dd814b0fd12c6612882430fd12c5e1aa8193255a15e490d870713c248e490f883d030e061415481b3037a2c5c2bf88610d9e193411e824d09f63f9258bc193030a06f423284710afe3fc41ba83550732396c0038002962b201c4164b13871a0dd2588c57f05fd2c361aa82568f8f0db487e428b875610ca0eec28b05fe07742bf907683bb0d540c992ad0af2486c40789e12472487c41e924f030e061495e82a903662184367864d0c8e0a240ee80090afe3cca0eec23d05ea1a2408f811b058e08040ee82b30f8e2c32587c4c30d052c363e28b1c85170bfc238846708da0a2c2bf90fc851711941ba837707320e341e983550af2486c40790772472487c41e924f032629441d98479030e061495e811f0236135c1db8d67058e0bd40ee828b0fd129460038e8c9433086410142ff8bb216e402485d90b7210a4344877506aa0bfc95685792436203c90789e1247249c490f883d249e2af45828a19075e11942388f1f0b720ddc1e9858f076613543e582c10c6e1aa250cc355255a483c90d921f101e493c5828579247220f455e89e114322942585c64b0b3204c2528c4fb047a273c5284a1986aa4ab4907921b243e203c9278b050af248e441e8abd106220dc2388a191e3d2c1e154823d04252c160a3819324be04640c3823d16070854154820c943311941ba837706f20f4c1d98479085621a4528881514310bfe17f85d90b7210a4344877516060d54956857913c249c41d74b0386aa11c42bc921b2472487c41e8abd1edd0bfe2ec85b908521a243ba8355101e493c17f90a5032628b4575c8430f950bfe2ec85b908521a243ba83550af248e4407924f24e24ab44f082ff075d2af60cc83bb141f2bac26a83b085ff11941ba8377071e0f4c23c83bb05fd1eae0de818485ff1f2c7928215032627cc08f424186ae203c418921b107a487c95689e1106e1a242c591a70cc6036c3d581970c96191c11e86f105fe1b7409e813b113e229c0d9813f0f8a06242ce82b30b7a09041008a0f0c4a38b23d5c1850b8e2af40d985930f5604f2580c64b0c8e2bfe37882ff15fb) (ReplayFast.packedGroup 6 0x486c3fb81930b7218f40c382a90c8a208c506838f06e60f4c23c83b3076a13541b08589089e1aac52ec6a90d9a0ccc3764a0d832628147388ed704aa497a411d131102a3a5c1c7837307a628320e1c35524364ab4407921f241e493c0e146b786aa485c0dc81490d6e0dcc2609287032616e41aa8187030a0aa40d985f50bf217ec30b84230d9e1b8c1a585771046138435486ad0b8a293e427880e9047002c2dc83550d124ab440789e1249e193411e82130eea44041c79127102a3a4235bc355242e0fc429b836f07a6064c1aa8187030a0aa40d988230902124c527921b255a1fdc41e89e110c21b3c32686470d6e06f412a8fae8d6f440c33186b6949f1c94506c479076a277622b83609047064c0c281b3030e0aa400585b906aa1a243d2921b255a203c3fb883d241e278443086cf0c8e208c0de8775203a493c5824823a24e198c2c4912c8373064c005835506ee0dd420b81b91626208a0dcc37506ee0f4c0a4835524364ab4407921f0fee483c92783b309aa06e40e1864510d3115c21b41b987a60d5490d87f7076613540c9921f030a06cc0c382a9101e493c95689e1107a20143678647087e0aa400581b90cc640740de91268293064c005835508ca0524589837706ea105c411c3950732211c90b8355030e06141548822908f441c75887031409208e1f987a5104635a46b5857709c210dc28786a8904706f44078e5b249e281235bd1091ad235ac2bb84e10d6d1e9688081bd1fe90526232835524361fdc0a488468c8b0d548839199160a450c8838a0d2331070e00585b90d1244ac8fb8b050ee906e61e983b309aa06cc0c9886107e61be40e18a05037a06e47fe838f1cbd06e62c486a903723fd20e1c1c31b2244b48848437089e1e920e1c5890d5244040dcc635086d052634483550016119490d87f706ee0f4c1d9851b0326487c0c283b909ba208c40c837506f20eec4078831255a20dc0a481b910d212ac22341b99dea06f479d414986aa486c0c9921f030a05242c4801180223bb20a4cf41037a3bea005c1490372002c4ee864503863c72522c3df14571f8c1b649f582d2097c09d49f386aa223a4eec471029206e484f864508ca0ddc36bc3d30ccf1c9423c464583720524236c3bb1e39070e0cc81dc829315fc0dc8149038611b4322800b06aa077490d92ad03321fdc4f08f2508f222742f081b30f821932322c3bb037205240e1846d00160d5490d8579255a1ffc4c59271106e16fc79283b5085e10cc22083ab0bce06cc09c813f055e0de41b0446d88e2119c23690b51a5634bc1c18aea838719140cc81c3001605240dc835524361fdc23c83d306e60de47928355255a20dc2fe889d110e167a322c6450386077400541c38c8a002c0a481b906aa486c2bc92ad0ffe1fdc4c59271106e27840c781970b7e1b5c0e186670b122772333c6d70b7e0edc1dc86668fd3198c52e4667885e10cc22183ab0bc6179c37881b3027a08f432586670cc635043f449dd86c626a486f866914b91ffe1aa921b255a487c3fb883d13c206140c381b3055204f411e864d0d9e17842ee89f3076519161aa846506ee0f4c3ff800b08ca0dd41bc837707a611d40a481b906aa27742df921b255a262c41b85e70bc605fc322863f248a166c4fa49dd88ca0dd41bc835524364ab490f8837030a06cc0e281391f8604fc15749a9a1be354c6ab83828cd71f8c1b541dd86aa4ab42bc921b13c248e490f883d076206140c385c909aa06cc15486ad027a277435341b980160d540c981dd255a15e490d880f13c248e4938921f107a493c0c28187036607141548a37077626a40dc8a2b08ca11c43358ff08373064c1aa85792472486c41e921f030a26a40c382a924e24ab44f08837037228ae0d9813d047a293a0dcc193030a28dc0d992bd0dae11942388467145636dc0dc917094570dd409c8379027e0abc51549a98afe26a2513c0071c8526a60c98355255a27842bc92712436487c0c28187055206cc513819306aa486c90f8187101e493c0c281b3255a20dc4f0857924e220f415489a908e229124d4c1b3027204f409f823d023626a42328a4f8c9a10cc36785dd13e7135435386ad0b8926a61ba8379071e27cc157c5fd0b3d07760c9800b0b720d54157814903ba486c407921f249e06140d98193149e04e409f816b0236001c75841658396059409c41dd83260d54232847108ea486c407921f249e06140d981dd0cd604e409f814e83bb415c0ee89a88cd70dd409c8399027e046c145c0071c8107760038ea702d602ec09c80a9005206cc075805b030a3fc402a81538e761e720a5c24f1431052600585b90afe0aba005c00b0296054c34481dd0cd606fc0a48355255a15e490d877313c248e490f883d076211e40c2818909aa063c0cc8197055217fc37b85db0c9a0934128824305664b1c64a89f6829311941aa8579161a48e4423400b8296077400581530cd60a2c6918d27037e1194238846708da427c1c190a506ea0e640a48e7a8cd70d5490d921f0cd62a940c2466b837a3f1a0a9c14b001607741aa868903264ab42bc921b13c248e490f883d030a061c95e81bf037606d415481530762172426a86ad059a1a9c367866b0c9a093412182b3258e373c4fb466b82960d542bc923902a611e490d819307a6487c0c281bf00160774232847106ee)) (q (ReplayFast.packedGroup 6 0x64c2dc835524364ab490f89e1030a06cc54b84650292163c22c843a8293115c0a4477587a60fc41b783b30752135426384368e4b0fc43ba821d0df61a8209bc04b00160d5409b90d32436487c3fb883d0f6109fe1bb837507a60de423c85bf0b3504de13f918f04fe16248ff819306aa203c927921b243e06140d981870552494c921813722ca04e409f8211042a0462155cb1d0ef909fe13f83552436487c3fb883d08de3d7213fc19306aa09fc90d92ad101e494c90f883713c2493c9218187030a0aa40d98725026e1edc2bf82aa8f6f198c09c813d027e08f452542aba2c628441099073047a0aaa09bc219026e080a392c58906aa486c90f87f7107a11bc7c6427f83260d542bf827f0e4a13543db91bd0cc6486c956921f0fee20dc0c283b303660f4c2fa85fb24e604e23dbc4d503260d54449866324364ab490f87f7107a20dc4f08185076629340d983d308ca1eda449c4d50afe064c2dc8893071e0dcc1ba83d308ca290c1d947258afe09fc0c98725141e22648de4a0f8afe064c44c8e0f1c22224c1c7882306e60dd425f83f107e611742bb4a01a43e061a44cc3550cc6486c956921f13c2061c0c282a903661aac09e86cf047a1922449c57f03263b2c003886186aa224a411c38f06e60f4c23c84f5876a0d82166c1871402081213fc58903260d548e191f924364ab4407921f0fee20f44f0924f149a20542328ecf04f70e3c1ba41b584fe0cd413d404b80962182076c4650771012e411804b01da226485c8d4b1a9e0d5495689e10af21f8c90d883d0fee487c7948199077621c40c3818508f20ec435684f5059a0aa40da83d507b61354353843f0d9e1194323836b0c9a12e458c4899809622641aa921b243e1fdc41e846f0af21f8c0dc8ee6913303b402583552436487c3fb883d08de3c7a430c355243620f43fb921f0096002c86987b19e4611be0cc83bb145d0ee6275843e81db208c02580ec85ab1ec421f40ed941e0d5490d92ad0fee483c07690a905aa0dcc123838d071e410486e88611d090b566a88d4d07a611e41da872e81db0d5495689e1241e002c34482d501da091c1bb903508ca0954099864d03662962076c355255a483c90d87f708de0f4c7dd8479076606f41dc813300b2094412a852101d90b561aa921b0fee487c41e8abd255a483c2bf82d508f20f4c1b98247071e3c947808e3b10c30954322c14d02610b561aa921b0afe0b54956920f08de0ed450f864506e60dd41e9849310c206f4957813300ae04fc0a6825500b6140c7314861999a1dd2322c35524361fdc2bf83b5143e4ab44f0883706f20e3c322837708ca226433188610b7e167c0a685891d0d21861aa92ad13c220dc90d883d0fee487c0c38185055206cc43086cf0bea17ec326812b0b3d19161e9836f0c8a0eca50fc2d51a861cba507c00b2146002c869835524364ab43fb883713c2283c23c83d306e60ddc1bc838d08ca433c44c86630b124352507c00b1411208e025882293bb110421e484788a610f2411c35524361fdc90f883d157a3c623bac37307e60d841b9844f08960fc42bb472f88ae10ec21e836109020e2427342f587a6287a155c47b14bd070e26a92ba83730f7c945880506d90526232843a80970d54381800b029206e40e1819306aa0aac90d872f243e1fdc41e8187030a0bd40da804b0afe1dd47b1480588ca191626a843e86cf13ac21e42ab801606e40e1859103260d542bf91071ace486c956921f0fee20f44f08187030a283c15481b305ea0edc275843f100a1aa423286cf0d5a191c32685c5051208f40ef821325820aac87741c383260d5490d880f0e5e487c3fb883d249e061c0c282f50afe44040da804b1eb906e60a483550372070c90d92ad101e487c907924f06ce191416cc4eb2575012e0c983bb0012012c0238871029e11e42e3810105b210240a3814325810d9e0c983552436487c0c28187055215e43f1883d0fee283c55e83b506ce1dd62758355243620f490f8193030a06cc0c382a9255a27842bc87e3100a1aa436786ad0b8a17ec0d985f507a610fc232864d047a0934109836d22710d9e16a81b30b720d9c26a83b307a617d44ee861708460d2c273844b0dc7130421d43678d521ab42e285fb05aa06cc2fa89dd07a60de421f841708ca13041b38ca70dc5070e0dc835524364ab4407921f0fee483c92781c30c8a115c21e84d507620eec79f44e789c2139c2bb46e38d5610fc29c85770d6f113c21e41c386aa052490d921f107a1fdc0dc8abd1e660d5490d87f7243e20f450783b513ba0d5490d883d243e1fdc0c98187030a06cc15481c30bea17ec2e286ad09d61aa20e1c1b307a6105c1d984d5100a1b8c1fb41b986aa002c90d921f101e493c956920f107a1fdc0e185b90d1206e43ba8b05157a3e1a0dcc3550326486c90f883d0fee28bc1dd8f38829306e40a4819300160d5435b88230afe211c1cc921b06e61fdc56c482386aa208c90b849303260d540c38185055206cc552921b255a203c3fb883d13c2493c43086cf0c9a08f412a812b049a046410a820d0afe414a552c2a909161204575837307e215fc6b48d6b15492bae245848106de0e441c692871ad22a962bb84e10d522836287843c90470d5490b8193030a15fc3d246b783720d5435b81c30916124c90d921f06aa203c92792ad241e) (q (ReplayFast.packedGroup 6 0xeec7a347d9821615ac084857108c6020a3e3c227056d1f0e2dc8a9900910906005858104811ede43987868bff3aac1bf83688bc704fc11e81308483178c12083550bfe470490d87f71f1640843d8c3bb075f0f7c23c424188d60ebc2dc87b10482012426bc1bd1ff509061aa857924e21f8c90d87f7001616e40db8afb0762136426b82408f6311ac1d78af68f0702ec01543af86aa486c90f87f7107a4ab44f0857924e211ac2dc8a99009206f40d987830f620ebc7f247b186aa093417f87c28f0711bc0de87828f5311c41b5478388e23bba2f1c3830bc51c9620c83728dab058409c45e38bc617fc235918e8bff06cc00585ff025216343d245ff86aa002c2c592ad13c220dc235910123161edc8c845e38b7217fc2f18669801616e456081b68bff16e454c85e3809206f42358ffb08db0d542bc921b2472487c41e846f1dd911ae2c6800a87c307ec30b43838b02002a0a4c199008d04de1bc846506e9037e52387fc809711941b6400b80960d5490d898b0fee487c09b80df001606140cc8149048b11e42df85e68017012c1aa921b107a1fdc09b80df001611e451b83dd14ad002e1dd804b06aa15e43f1921b0fee04dc00580df08d63c7a0a4c3dd1e3d04de09b814901be0d5490d921f030a066478e4137826e06cc09e823d00960d5490d92ad0fee2784122814901be11b20a4c0df00960d5490d921f0fee05240c28199070611e444e83d30fb23c921c1c04b06aa486c90f8149030a066495689e1106e262c3fb813706c6037c2df85e707a60f843ec837306ee0de42328f250b361fa43348589135105260258355255a278490d87f7026e06cc09e823d0292091623c83d30bc20ddc232864c8293002c09b804b06aa486c3fb81b3027204fc956883713160d8c06f83bb029216442fe82af0b3a0de425c866306e60f4c1d985e309aa1b5421e8455135105262bf8f24826f002c06f804b06aa486c956921f0fee20f44c589e1070604dc23c83b109aa05240c482a90bfe176c83b843f08ca124c326823d04aa0934109903282930d5490d87f7107a06fc0a441378706012c1aa92ad241e486c4c5921f0016037c83b8d251a5206fc0c285bf0bce0f4c1f08245214a04dc5039034848b348c6938355255a20dc1b182448707012c1aa92ad241e486c3fb921f01be1c940c482a9070611e444e83d30fb241fc099823d049a084c849438380960d5490d921f0e4a06140cc898b0b7e179c2f283d307c21bc43ec80df1e4a037c0058c99192a325c0258363070612a442b8a4b089e224a392c04b06aa486c41e87f701be06fc3c181498f5228da005c0df0096002c0a482c721650b563cf8858858f0f741aa921b0fee282423c414981be002c851804b06aa4ab441b921b1316037c00583631a7634fc0a4857f219e17f444e85e707a60f84122c37307060de4334859a8293012c1aa92ad13c220dc90d87f701be002c0a4907d06c634ec69f81b3027204f409f823d048a1194325864d0bc21b5423c857f219e19a41c1424596260dd48678379055d052606f800b009606fc122818503323c8a06fc04b01be0524163819301da1ffa163c2c706aa486c0c9921f030a06fc2bc87e321fa13ac1ee843f08ca1f1a163c35524361fdc0c9883d243e061451b83bb037e0b54799414981be012c163835524361fdc41e85790fc6064c90f81850e4a05243ff472f88ae10ea392c193146e0eec0df8f3508d70f741d983b789aa10fc2328b28858f037c025835524361fdc0c9883d243e061451b83b5037e203c92782c705ab1ffc23282d506ed0b1e2bf82c7102a115c21e843b10460d84270848118ea31cc1c48892858f35fc6bd872e81bf012c1aa921b0fee064c41e921f030a28dc1dd800b1eba012c1aa921b0fee064c41e921f030a28dc1dd81c5037e002c3928fd71eda0d5490d87f707ba0ecc26a8193107a487c0c28a37076e0eec1da81b3030e0aa495e880f249e15e43f185d90b721ffc09c846b027e04641b482c706f2162406f83610d52143c36682ed03b20bac540472580960d5490d87f7032620f490f8185146e0eec0df81b3255a20dc0058f390ffe04e44308465027e001c589837506f20e3c1578eca80971ec40258725215104de249824706ea105c543404b809604dc3d8872506aa15e43f1909f03723eea392c13708ae0d9c09b404b826e1ec4392804b1132297c526404b8b72012c09b87250b1e0d5495689e124361fdc90f83670c6a2214354843f055211940c481b3152d1c9609b83552436487c3fb883d08de1ec4552844f08960d7c1ae888506e6325c3924aa5948610f426a83b307a64a1c64b8a4a94bf22642bf8a5e950f0dd421f839509cd297e229844d1a4a34a4449470da4861c32526cd251a52292e21e843b0902139a521c3f110ad224e2738577091610fa3d8c7b1026e012c1aa88930af2290c94b80091ec5290e22b819306aa486c90f81850366203c92785790fc610ec23281dd076a0d8452d8a8691271ec40c9813700960d5490d88610fee001c0048f6308ae208c72647b180961ec42be857f03260d5490d880f10c2487c9278892945f1aac35082e10d99287e09a85b694230b9c366488589aa10d444283b2941f0a6c341489987e20e441b94893800e061c0c282a9036604e409f816b02323acc10a821904223a723d8c04b026e) (ReplayFast.packedGroup 6 0x374a44ec3550af11f9e927811e8e471d043918e188eb71be437e865708ca1d6a3ebd21b032628023adc3570fad1bbe93492608db311d43eb415382a60162358c3550d620f7439f86d90b1a36ea36cc7e71a611ac62ec85730ac20fd41aa85fd0b221d0430c86ff0dfa1bec1a68343187230dc30d861d1862486c5e689d913161e9c5698125036606a42c7875706be170460d443193522c221edc3b50ccd0c8e1ed8323077632a21edc34d06861d040d683db07ba1d6c30443db869a0d0c3a081ad0dfa1bec3778cbb0ea23184333819902420f541ed8b8d17161abc35886630cda10c436c475b8dfe1bec2fe83dd1872170490d898b166e2b4a191c7410dfe1bec4e88df1184e306c357873f113a0c8a353c6fb0df2486c429921f09aa061c154875b0d4e377259bc741069a0d0c0d689a8961b0ac4922482793fa099c70588271a0d288e37d86f9161911ae37f86fd0bfa288c488921b255a262c41b89e106ea2b4c2ce8465036604fc3258139025611ac6b9422f849e08ba59ac741069a0d241a1833b1c56064c6ae45b18b62064c0cc8c98965f21e499086da965b057c017485386aa1c1c2bc879f247206141d988530e7e374a33bc6770ab12cae23284328c8f1b443234a4f949e17224bec3550e0e486c3cf87f712fa214e37f86f9030a214c1d94b2787a617da590c831101d2c6637d86f916312c7e0a3812e96331a8435184d505522b6258bc23d162308541074b0d85821a8a06fc0df08f126ee3318e0a863f26ec18f875b137926ee37f86fd0df626ec3ad868b17ee2fec2ca8b2093771bec4dd8b0d0b2a2d1c3468b1e961b1bf437d8c4f0d1a2fd2582c34d067604ec0e84afb8b12381a1ecc3d906d92bde331864695e31f8c1b44aeba4c6367a570d21f0fee062439f83b295a31a345684ad995820622568c1890d162b06206879c954b119411e8aa5158237f46b9835705ad2b061aa8ac11b360b5e0df82d695830d543839253252a49bc55e8d77037e04ca55ec4db08652a967028e311c2a2a661aa8a9789b61f5a324c649150f21cc929497d8eb6061a4bad2650859252e4ba897d00a6252a52fc663255a20dc2d047dd88f21f743fa47578dfe1be43ab4a4d800a4a5a523c1bf161128260048861832221824f2c7a311451d5e4d4875716b926a639f86ff0df22e442ee8b9491330644383877f029d224e1588710910b0a6c342485983de01ca411c169027520260e981d503da04ea3f7c5fd149e171a3f5c3e50fd30714122446b8016160402483552436487c005846b0fd2062415481850332062c9568837241e262c2dc87eb1ebe17f42f286cf0fde04fc093858b032d1fbe09686410b391fae024846b0fd2440c06d889c8fd30d5490d883d0fee06fc06d8a3703323cca3e4c7eb06d11f06331859c848b0d5490d921f0fee262c1224799855213e23bac1b30f8119a6235804906aa486c90f883d0fee2af41678eec8bff0f7423c446f827e049a1f7c47106d90f8e4f2820287c30a5413c4383861e09e217fc475085d0b3e4c587f7243e0f940e28245848a061213fc23d0275094694c8186848704ec0d9823d1415090612a813083bb110421d41b78566137440487c880930d5490d921f036e012423584eb087e3fec7b1846503320eec0c281dd037a441a106c22d042106de0058581036e01241aa820d2436487c0c4800b0b160aa41aa921b0fee487c41e846f101e20c495689e108d63d9433184eb0d561aa436786ad0c8e188c2328441086d06de02481b7037a0d5490d87f7243e20f4237846b1dd906de235835524361fdc90f883d08de06dc77641b982be04e20dbc1b308d606dc1aa921b0fee487c41e846f0af21f8c0dc8f58836f0d5490d87f7243e20f423792ad13c211ac00585b9036e3cca106c46b06aa486c90f87f7107a11bc7af41b782722a5c0af81b708ca1dd41ba41c9849e081a0dbc5f507c20dca0c7c2e303d60d42024c04908d6063c1aa921b243e09040c482a9255a483c099823d049a084c89e418f8016160423580490482002c1aa81b72436487c0c2910102be063c1aa857923161f8c8b785ff07be3fd20c7c355255a278441b921b0fee162c8c5818f232106de23580490482002c1aa921b243e06140c4818b05520d5495689e10b72049c2c59101027608f48c581970d9e19243319190832f1aac35185091421063e3f4866308ca09fa024c241001609442c0846b00920d5490d921f030a06643fb824303123dcc0cb818f255a2784907883d0d122b8456883b108f2135426c83ef140e0f8a024c00b0b0216e41aa804915e206dc334921b243e06140c4818f05520d5490d800b0af22bdc93892ad13c21f8c90f858b059e08f409d8125041a072217ec6630b4107266e78dd1234e450c57d8663039248d2128c00b0b020bf41c18241048711c41aa8689243615e495692af243e1f8c90789e1030a06243d4836d0266063c0cb82ff05520f6c11e825104860acc96387c5113e1b7432386f50b3227dc1098da688db4a640c242fd88d60d5490d82fd243e1fdc41e879885fb09041c1846b06aa1a2490d921f030a063c0cb82fd08d90fbe15486890d561aa436786ad0c9a170c128824d080e0acc1f787ef0f910bf61aa921b243e0624956920f05fa04cc1e9825506ee11941f146258cc618923e1c41f175d0e0e1c187c28fff)))) (q (q (ReplayFast.packedGroup 6 0x3804235c57f1b850e063a087368383017c391860906c61bfc37e86fb0df2315461c8b4d052211ac31e865706de30443af84b90cea22042e883810382309a1c0c40b070111ae37d86ff00be1c8c61c86fd18aa018430484690ea211ac2c4857d1bb218fc62192050ebe3722235c7410dfe1bec1a683430382309c2e0846b077606c469c819d1735170637d86fd0dfe315403087410b1e37642db863f06de310a235c6fb0dfe2d3437e8c5500c215fc235838f06de310c659863f1ab60544645446b8afe1d7c659405f8e4618242348751063e1d0437f86fd0ae615a423583c70e8e1a2c2c785b70e7e017c3a585c1184a306c1b78c230c7e38cc35787931c6d1d2e37f86fd0df215bc2b48657245a0dbc2318c371862186c6eb473f8b7a16ec2b985690e821cfa345c31f08d21a2c39187470b7a16ec2b985690e8211ac39fc3c70242177406f468b8d161be437d86a109aa1d1c235872308d21cfc2e0c5c10d4f0d54353473f86aa1cfa345c05f08d61c8c304831f0d1637743688dd88d1715f46e485690ac248b427686f90dfa195c02f874b0d1637723a5c6ff186a0dbc4bc47479b8611ae30484690ea20c7c37f86fd0afe16243a5875b1a72380470386af1c1a1efc705866316961d1c23547bf8df21bec35182a90d42135437e86570cb248b4232823d1bfa288c9318da48eb71d2c02f85890c120c7c3df875b0f2638d23adc6d10d1638cc916875b1c2d1efe18f84690e960d543578793243620f43a884690e822cd43a485c68f271be437d86a305521a8426a835515c2486a3a5c5890afe1c8c234831f0df61be42fe85bb1c02387c1aa86af1c461a8426a873fa4660eb2391c60908d20c7c1e9879310221cfc391835b06e51cfe40887930b1215fc39f83d30c1211a43a8837306b60d741c788270e96387c65983bb0fad1d2e3a086ff0e961efc2d883bb1711209e3a086ff166217043a58af490231e4c2bf831f0e7e0f4c30484690ea21bfc37d80610bb62d341b9835b071e309c1dd8cb30f7f32640a88c668f270c7c3a086ff0df615cc2b483c70f7e04843c985db184d1efe39f8469069a0d241a1833b0f4f0eec5eb4793863e11a42b985690e820f1c3918751069a0d241a1833b260e15cc2b48741078e1bfc1a683430352064c5c44759954e20aa39fc31f07a618243a886ff0df634e439f80610bb62d341b98dc30e8f15fc1c78e0102a2320239fc7511a720f4c3048469063e1bfc37e8dc30afe16247008e070bfa0dcc1ae838f190205444d88b4a8e47176c4bf460988d21d4418f86fb0df248343a386a30552182439f8723032649ea391cd3907ba34c2304c75106860d343a081a90ae615841fa8469063e1bfc37d85690c122e4c61c85fd0b7e30741e3857f0e4518263a88343069a1d040d485730ac20fd4234831f0ad21d642e08609078e0d6c2bf87a70e451d663a88343069a1d040d485730ac20fd4234831f0dfe15a45c885bb079a18223a3c75106860d343a081a90ae615841fa920d08d20c7c37d86f906761d1c69c8de31c1a064c3ab8b0503a21d645c98b95104e1a341618b788eb311a43a387511a72064c7068343069a1d040d4831f0eb21abc70385891b851d6637f86fb0f251d1e3a88469063e1d1c39f83dd1a62064c0c2921f0eb11e4e03085db17351d66906921a8e8f1d441a1834d0e8206a42b9856107ea11a418f85690eb226a44088b350b821abc30483c706b61e9c3a3475988d2091418f44698e820c7c2b98561069a0cec70183550f260fd43ac8469163238ac3df8b0503a208f41fc8e2913fa2c346d743f987f21e42234c741036604e423447938e820c7c3c98e2b0e82380c1aa8a8724351e4e3a0831f13a238a43c98e030df215bc2b485610d121b4403089d713d62a5c27689bd1c3215fc2be84631c4e186c61e4a978e8210ec22b8dcc93d71d0426a84db087e384a4ebc741063e27447148e0306aa494c43986d108ca193411e89d709b6384c2498d0d04aa361c582813893af1d047148e0306aa494c43986d108ca193411e926f13d60aa42198e130926084c4eb49d18e82380c1aa86fd0df2195c32c922d08ca08f470989d1152e38aa4e8c7411c261bec37c86a10d46288c26a82a924c636ba3c9c7410ea235247018355063e1bf437d86f913b215fc70c9253243649bc3c989d11c52195c91684651c2610cc26a84db0d4238aa4e8c741150e27423c9c7410dfa1be45a8879302a20e3c6434a878e82380c37d86f90d421a8c26a82a915c1191e543864695d7494c500d243040527663a08dcc8ea31d042c687511b9927463688e2a8ea316343a88dc290a716346e147518b02163418f8dc90b16163437f86fd0df615a42b085fd0ea2375c358885318aa198c6ec922d13a237146ee84ed09b6312a429c58d0b16375c37d86f90b821abc6ee86a109aa214a4e8c6f90df61a8c15486a109aa1bf432b8659245a119411e8dc514462baa3a8c5fd0ae615a497685810b16163437f86fd0ade1d446128b310b32300c1d18dd70dfe1bf4612856f0ad2198c3eb8463245a376218fc31f0b1a374a3ebc6ff0dfa309430d8c1e8ea31bfc37e86fb184e2ccc2ca8c2a863f1d047128d51032627446a887d71c6238743a08e0506aa276418f84d50ea248d24ecc2a9247d1f5e37c87411c4a38141aa86fb0d460aa43eb49d18afe) (ReplayFast.packedGroup 6 0x21aa533c101020a03fc493802314cd2cce297849e966307142f34b2d895a148c2ac4b2b86ea105c1bb4b19a4ee047a584c3c30836109c2fb4b0585d607ac0d3415382a6062257dc50707992bd62a086e895cb084414a821295c3486c4c58ad295a30d5c933414f833a053a049c347020e0ce408580a7012602a255dc6e10be12abe086810b00552a969448368952f0de40154a87849604ca390c10702161c82527c6af149d29563868206949708540444a33809a323a018c16711c200c2511c41b10b127f614e8295027527ae1a882b504f1277e1cc8372835f00a40178425078506ae0d5833f035d1fb61ef87ec93b30d1419e82952606049a4ebc02f0052130421284f8894f07a420982808947129c2ae84a293ab130424e49d18a8203ea4e6c35522d926f626384bf06e906962ad856707f5068e0d281a306a126ee18985390caa1bb2392c6170e4a2eba4d8c37306ee13041d449a9898619fa4bfc26d027925f6239842e92f31064308494b912e238614c813a912f00a410d8b2c90d70ea41ba48538a121b2a29ec53d06261ba2425c5f1104f17e440ec1f1175d20461b983770f1714bc3c547db899a1a1a3ebc49b01550f3e20a83fa87970f3c2b383ca8fa3196432f84c30d0d1cce00f82f10e651efe15180a68f4f198c39185a08ebf136c3af479382d604e23c5c4c105951d7e1d9875ba59e10ca3abc29b0b061a1a3a8c311014a14ec07d474b862214fc0ec83fb01f6105c05283748e6b1cd402c474986de0fda3a3c10d02161d1a0e0c107021607023a3c15f00511d06084810b25ad1cfe084810b01051cde20c85ed03e21852391c7e310951bfe21186108dfb1b8432b46fb8be617e452a81388df30d5491e4643a41e488c1b5864302611b5e3298a0e8d63130c34246a7897e10d4250468b8a720c4c32a86e88cbb197401d804512c9197653f803d1261182626084cf0155174624d83768b8306640a48a33030916c626886868b5b030c1cf802a8aef141c286843c831f114c0438083053e4b4a0b4c16904c204ea02fc05f031d15ce02f8a4a89cf017c273456f80be2aba165c05f0595067e02f819e8ad3017c3ed456180be2b9227cc05f0aed0d4602f835088d7064c4ef4469a4e221aa218c7b504090fd60af813a878f06640c242afa55a20dc1574381833213e21a6c04f009a037a1a4c83713c2168456b864a86870a4c25e867505021e8c440433b829a04ba191c355243615e43fb9271063f0ecc1e98b2b06ed091e125820283a31e7c0c341a98cc617f44884093893609da02fc0930df21bec0e886a31c1a06a4705805f0dfe1bf432c823d0be606cc1a6833b039e27f46d282b1141506a604981a90126017c37c86ff0e82380c2f981b3030a066465641a9a43e06a20e8c09303a21be415486ff00be17cc0d985f10ae615841fb81890f7e487c70581a99b861d040498e030dfa0d341a1858d0afe162469c81a91c02381c0c9866311c6486a0e8c7410126380c37e86fb069a0d0c19d8e0d03a216342bf85891a72380470386af048e0b0c0d4819313fa26ec5cf424781261bfc37c805f0be606cc37d834d069235cc0ba923711be4aba0e8c0931b850486946805681271bfc37c805f0be606cc2f883d316321d0404981210e921d042d8897d00bd04863a080930ae615a41e6824702420742123c74106860d340d886fb0b622e32090c7410ae615a41e681210dfe1be402f85f3036617c41e98ad083a31bfc37c805f0be606cc2f883d30e8238ac66181238332037a049c58d01260d341a4834306761e9c4ec40938df21bfc02f86d70be1017e02f85730ac20fea02fc56f0ae6048c02f85ad063e16341d183a902be0d3419d81d1004a04942b0834906860c8c32e8381048e03ec13e820f0fa22074161894b139a024c02788968703048c02f856f0b5a15cc18f858d075215a401381250b16118c04243238246017c2b785ad0ae60c7c2c683a902be0e8c1bb89d506920cec37e86f90cb209d49168a2315490c7e3a085b10ade15cc091805f0b5a0c7c1d185890ac20fd49068343069a1d040d48381086215cc2b083f5241a1d047028e251c3a0c8c717431f86860d343a081a90246017c1a485ad02fa0e3c6e985b108d1070613380a68247017c0e081230f1507060e088530e8207047018d390326381402f813f0dfe1bf437d83c71c0217f45cd8b9911c20c7c65644698ae615841a6833b07f607543ab431f8012370c18f8afa878f11ac0e0c1c10b020f1c2bf834906860d3419d930703261a9a1e3c1c10afe276218fc61d08d107063a081c10b1237340e085891ba60f1c2fe831e878f07042c48dc8863f0d341a481c10b1615cc2b487410b120f1c3c5834306761e9c18f44698e06047218fc7410dfe16c45c441c1838216346e481c10b1a374c0e0858d0e82373418f805f038204942b9856925da16341a6834906860cec2fe87a70dfe1bf437d8c27184a18745e4431f838216346eb41c18e8207046a48d511ab2351c358837307a61d046a4834d06920d0c19d866707764bea0e0c1c10e8216c20e0c3550e0e1e7c407924f00be04fc0a7831f197a017c09f924f0232053c427882f0e8232d40e08cb2863f017c09f8119042a38bc4ef8db1157608420e0c5fd0b3a018630e85c480bf11a40e0831f00be01842ee8723048a11a40e0831f0bfa)) (q (ReplayFast.packedGroup 6 0x1d4406c4d31860203d268dc357252d2c2e4f0920f244611c41268b0b0f51097612e8d1a9a5f07344bf4d2b817606ba0d1c1a3107534a6282853309f1349e114820a9a430bec23990bc9a3b09ac32f4d1b8446083a68ac7f50f231dcc3c84d1189461284260837284b7096c111820a9a1f02ec05441fd83fa01ca686c4cd0cfd342e37e92c9053615fc3434d078a0a12fc29784f899ff1164276469389b61a4a67dc23d13a533d6073808299e3064c50b47538a4a1d4a677c3550e0d0c2e1ab830a8f930d4c3e4494b868a252a4ecc40713b133b6382920f163533a604c8ce9040533ae0fd872499d30854058808499b708540434cc393be0e640b58cc299af093458d49b795a626dc1b449e393c6192a04ac0ff0206025266ac1fb0c25333e23984db07ba4a3a664c3dd07fd330e09c8cbf944600b265ec1f900e91b9e29c86e699770a5c13b4c5b89b62d1c62d8432996f49c455e4cb5838a062252ac2b114a932ce26d82b115b1321e1588c86995b2eb43834ca984322baa056c23d0159171642785c4994b494c4398b468e870ac43a14c9987a6174233cc6790cad017e4fe805e861b0c343764c9387ca11e23d6c7ad1062189a645c49b0cb5322612f8bc6990f4a6494f4c858552081a640c24b14a9167e2cf858e8ccb19941c24c7b8326061263ad269163531be24b8c6b87e60dda35dc6e1178a1a841f983f10d7613e2603d297180d18de31b86a298cf0bac3514c61838a11b22cfc59f1659317e158820698b749c443a4c59890e0e5c1ba4c57861e073a117c66308ea08ba62ad2e901b92c56125926087d72c541f54c53890e0dd2628d1590af6455a627c29b0d0d2c961ef8b2510a92fce5f990a2989b119442a4c1d989a16342c290c48c2f2aec413860f0c2d2fc65f88581183931368c085872141312e400882c989344142c19108988f0ac40c44c45988a161c2c68f60988b3c742c28f269887310c2c185852155310e853858921c931060cc8186987f30fc86a858d232130fe2c58c3d8b12428a61dc009032248a261cc5890b063d8261bcc370b0616148c84c37a31a16248fe404b87a6012a078c0f10afa15fc7b24c3586f200ba618c6e10d5530be780858d1e0d30b678985891e0d30ae78d858d1e8d30a60a3811a984f42542c69140942f051c50b8b1e984b07e43034c238052086c0174c219ebe16347924c1f83ee2eba60ecbf10b0e16348cb4c1b9f8616347fb4c179e0e16147874c1586a615e25ffc24724b22ffa237c46f0261304e966836898230d4c38342438372057c1214c0f84962c6a129c1bd04a530361a99296981720bc2d04c0986a6223a319c6330239301e3ce87aa980b19842d04a0389aa280c3144c0387d20d4c0e28ae097ff051c5fc4bfd8dd21bea5fdc9ef17cd2fe6125813097ef08f45fac0b101312fce2c290d097e32fc42bf858521b52fc6852857b214d2fbe73d85851d052fb6854858521c52fae139813a8d970bac3654be983de0d42413c6e1104e2aea5f3c47306d92f96239836a97bb156c2b2849e97772f74041459f93be05ac09c813b0dae2eea033c0670b3d2f8e0a381451cb92f8611d82e501052f7e150868697bb0a7c26292d297b70b6c11d4bd98d5e1a5a2e4c11f0b9220f43bc4bd584d613ea5e9c16b02752f461c9802a97970c1c5e54bcf8cc608ba4d8c567034a26c205ec0bb017a028c09d8bcd827a07b40be47bf84be1efc09d4bcb861204f25e4c6e10d412f1e0b3813a978b17c42e586a0978717c42e586a297831b242eb4bbf862a03ea5dec10b021202025ddc36f17760dbc2db84190bda184a1cac481072a0dd2500c11d14021dea5ddc1f10b6d2ee628486c4976f1b3c34a4bad8efe1ed45d64bb58dc219625d9c77d0f662eb65d6811c9763196c32c84c50a72127a5d6c13f04fe080a56acad502392ea613986e1259204ec32c84890b562e9615286869747099c1074ba184d2083a5cfc39306e52e462268b90973b12041ba4b9b88e2095a5cac47304ad2e4e0a3825502621edc4e74b91890210ea5c7c485089a10ea5c6c43b087a14bc2524b518a0a13e25a7d24f0f5a492a596c39906e9091e10c824695eb08f423292c8947b4b4c96a84c506e1225e0818a3c906b057c44b425786ae095a3a9c6f1106912de25b87528197040c06549eb860e27aa258c103096116be37a85ae8eb3040c3ac49db880a2cb24a5c15f1295019e0f4806693b3077c5a8411b8012046a4e8c29713b127361a989da83430a940d04179897a2d3a0bbc179068a05da353c52f0d4d1bce18786f28d3f0c3434f431986322bd24b9c31913a116c61a989cc854f0a9c2d846d789861b5a169c51705a5190e32185a08c0f106c03940678826019c4b9860696fb072c09e4b798176034c0534b7788f60daa5bac27302792d76135820e96b712e42c98674834313240d04b5383be0a025a8c5df05011a7e34f85330dd52d3e14986748ea702e4224932d0ea52d3624d837496971a4417c86da8693198c1a44b49892210fa303c1e90c0d28f625e8a3c968f1b443264b45820e042406c4b43802e2dda3b5cb3d0ed52d063b985e48eb71d6c1d840cb852612f4065471d90c61c740704b3f8faa2cf69618064967715f434147598dea0a4c25e87590ce92ce613484fa966f0ad41084b358752108c20e85d68237064408d486b9656) (q (ReplayFast.packedGroup 6 0xdfc63c4091868e04341a5810b027e05ec54b80908ac31eac2abd211163502b6083810b2446483c1b6813308ca02b22aac10702122a340268a6a8aa3158c1a0856b06720b0c2768b44834f069c1a0834b260515265608184864b1df43bc9239243e0c941d9445b837a285a1fec3df06d10f86054843501050f0e014816b0745069e1a58341034d0e1e1ab83551bf10e161aa8de0865b08ec5de432982a2053468c4325830e13541548b448643135491a431fa4e248e418f42e988b6117427c427582ba04ea138c537094108861bf85a10e460daa10fc159027a0c541a841fd845a083a0fbc26902b107d636386cd09c228320f8c6850d6207b6264843a83c30fa42f441b7907e21220acc13b03da04f20abc1cb027207ec2fa41558be60fcc374410589862f7a07fcfd51fba0f747e9409b897e143c27c409585ce1b2203cc20907c1015603c80550aae0cb4080810501fe003404a892714ce00840fe8a6114de165c04d8a6b0c0e288c0fa8a6514c605543c6885d0ff6182c0e2819919190556196832902ae05640de81911919026e2cb810501fe040449385570aaa0cb4194809b14e20c4c0aa89d90ff629942ec81ef03a90556189829910c621943e6862f070a055c1b2812914da028c32a827c8137165c07f8101118e155c2aa832d0652040c11e85db0502218c43287cd0c5e0e140ab836524a61c1c53692ab252a028c04d8b1b1989025603c80550aa20cb41948325064215240808105001a0c4404f875101f625cc2af85350a7e055404a8271126224e449a89411276009c49480d3125e1a440db81e103ee07c40ea8c570bb204a436e81570c5e229a0f0c557065a0c842a481118bb60a044f286dc812b01e404f831101f61d4429f83770abe25cc02a8101020a025401081fd00e60f0c0fb81ef0bee07840888a8d150205fc0698a9c82230d9408841e195062a3c0bf80d3153d04460808cdf1bde04442ed8a92812b0de40aa8079013e0c4407d87510a7e0ddc02a8101020a24e449a83651bce00b466f8055020204144f3816b012a24b20aac079013e0c4407d87510a7e0ddc29a855f12e6015408081050b220554010802713ce24e449a8941127624c449683650bc2034c6f78ddf125e17dc1d5817f03f624cc49585cf175d05562c88079013e0c4407d855d0ea214fc1bb85350abe25cc02a85550aa20cb41948325064215240808105047a003410f822104e222ac49c8931126a250449d83a301a624bc34881b704ea07dc0f8881d0c2a315c2ec81e102521b7431f889f11421f14553878d056619cc654815484eb16442ca85db127e1b74153889f0c3211849968449126d06de497829904ea35040ff807d036e10ac49b4271804601cc1e181ef14fe2a240bf80d315350886494802314e9087e3a88079013e0c4407d853f06ee157c02a8101020a087c4948a7914ee01cc1b281ef19be0444539421f86f201e404f831101f6157c02a8101020a165c0fb81fd005907de49e8073078607bc54280d3152205fc55041e183c207f403981ef0bed07863ab893e822306cc0de81391ad902560de8d6c80f30154080810301fe263c3a8899f020a246c03c899303ea01cc303821b084226741b8899913360d9406a8ddf0756268203cc1030202015407f898f020a246c04a842500e607bc03c40958206040402a80ff131e00bc4f38079932a05fc069899680ab031c08280ff0206015448e8079135607d40fb810301fe015408889d1020a247403c89ab03ea03f417483510626271c2b089b3061e26b409f802502be05bc06789b5137e1a4404a8271015207f43038b090d6227044dc89c30bbe164c70d4095847a1aac6cc80951a2501e607f810300aa01e406689b313ce32ea03cc18b0222274408280ff0206015448e80fd024e0b94187807882230394066805501fe040c08881e11356041448e80fd136605fc4d6830f052e07de61a821b1369078617481a68223041407f810300aa24740fa81ef135601e64d6817f156d015602a80e500f2351c3f8802300f6039c4654079804201e4093858703c101560fb807b00f215542a88329064a041407f894912a625643108055021e08843de881b0891015603c80ff020a25240fb895900f6254c31080bb01ca04440668055128a07cc0d341118aa20ca4192810501fe250c10f8945192a044469f86b4843f0a642a88329064a069c0d5833703d616e435a889525ea087c0ff827483ef01e405d80e501ce0a6408280ff15921ce44a281f7004e0e1c0668b05034e0cdc6a041f7820a03fc5648739128a039407385570aaa00344a781f7070f162c2e986cc83ef069c0d581f703e616e44ab894307fa165c43187cd070d1ce656480cd00ab062c082807b01fe254c03c89490176040c11e894d02fe251c4128943024e044467b80cf12aa332c02a87392556026c232842b087234ea564c07b00f2039407380210046352409387f11197232c64f430f861e2fa2465c361084201a23f8c0230042155c2aa832d065203fc00681fd11962ad45648acf0b2e0e1c3f887cd0c5e218c0ab8a470ff535262e981e09a8f07d40d34d4588561372691c30704f9327e64f81911a4535061088274992b064c0cc8c949a7f225497a8220997705fc4d64275827209d20fec42703f91c3e1888cba812b1c3c04a407f841210fc21e807f1a73) (ReplayFast.packedGroup 6 0x16242c286cc8c731b845da81350be518be3dc818c8127024c2c6818c847f1ee424f4093812600240038c65155e06340858109047d024e0c6816f003615c42b18347021a0d041a5833902164bec0028c710f7201dc69e849f012611cc31c818d155e042c08680770c5d18e60868109008200dc49c462f831a1ee469e816f08e615c42b1810b0036127c0848575199a020c69a83f706b20f7c60c418d831a15d42b583c88bc349041d6455186ae223a1a6c04512410c9608681090216180c4c9803d123506360c6834d1b7e18bc16081a7168a328466e832500064a5c3fe879d0bc206cc2a88184869b069c6df8ca10aa2158408686391baa160c6e583bb12ce0d3466e46399b3a0634084810b0102186410a87d909d62d1415482cc8b9f48c410945618b9e1582301c1090216266c086810b13da00e449245cf821a041c08485cf14d200e44a845cf821a041c0848045007a249a0c6c18d1941094626d81c988ea0c2a0c6c62f031a0c940e482508ac3043408381091596298c01d894484a309442a8c191033234942c38dca864b002419243c3821a04244c28b8700722aa20e4c18d03920c92196c7411a690c963a08d24839306341548b4509aa069c10982110ae204342ba834b0216328466e8dbf001206440e483b1076617841dd83d307be315c09a8dcb1b720dcc01482c38af60ea20e4c21503831f9c3f9418d82de36742a881c106820ce41618347177a08ec650818d000a376c66e8c7905621d1c1298d68838315441a08339058632840e08d9d031b069c6ed862f19ba0ac40b78b4509aa158c07e8575252e1c243ce87b3111a1fdc0c3818918be07241028699031a06540d981c50ea617841d285cf1c1212441fb41c18012162c69241738eea317a0b7c01b1922006c663801b1a0205bc0b98bbd042a006c3dc8d0906ae000c94b88130f6649e426a8b450552081467e8741187633e20b7c16f0036043408580051a0231b403b8d0307be34120b9c4410e7d05be0b7801b0b1a34020b7cbbd042a006c67c800903223414192811e815b051c08c4093994e0024696409186a6011e389812e80370cb400d866f1939006e0488047168a0aa40b783550ce6006c6348ccd000a0644128401b869602441a38673038205cc19c81cf02de024c0d38047168a0aa4086810b0786346463880ad037a0174696895d1246006c31c838d12ed0f0e0868107021206440c3879d0f2a1cc492783c318e606f44af8ac514f600ec1a643c38322158c08681070aea042c02e85610c0629244a2892112b6014c0de83b50bd235ec00d83f7071a0f0a0e0c67302de02440238b4505520cb40e08d1f18ee06440c3879d0f2a1cc4927860314920eec6d4857b1b5919ce0b780930122069c1968563068e043408385750696042c053807701522abc01483f708ca0e844f38175038233643c68da082df024c04881a7065a04341a583391b46338c69a81c1032200240e78d71037a158450b8c7f1bfe0e8455740938122069c1a58339012607040e7816f19ba04346b48c791a4a06f42b0416f99ba042c08380a901260d2c19c81c1039e15ac2ba83c9034e158c1d283f706de2aba049c32d1b390246196858d012207046ce4091821a042c049802902de1d040484093834e011c5a28347020e0d2c0858093014e0824093858102f502b61ef81bd253e02b43cb4093865a158c086857506960ce46d18d63012631dc64e83f71b4233640e783df037a01744bd4091865a0d1c1a58d63012605ec0488da0865318e41948d7a8cdf011c5a281070216029c1048bbc8c7305140a68d428b9f04340838bab15b601344c0456180ba06444af4555927225ac0228986874b043408381090aaa19bc1d28b5700722a2a1d2c04d00a22ba2023c047038213542b181070ad6042c0d383a509da0e1c27d823d015211942e7873f0882158431c45e189aa17822b0c44109aa15846578c8f085a4a0458d456189aa25d46728561032219763a08d3c8c730d2c19c81cf1aea334c64d842d101a1fdc2f0c3b107660f4c2aa45cf9bf235c467187171635155e2ab929e808f0cb46ce858d008d0f861ac8082808f0cb46ce8da3034e0cb468f8c9d0012064402383bb0b0a36b2023c4d5065a0ec43f9872d008e13541d887fd0f3e06143f9872d021a041c0858cd90c060d3463b8051159601dc1688acc86070c0c21643c3821a042432e8aa3130600e45bd43a5820e042408583e0865b041c31c810d02161c8433981ff068e029c19c80a9092a09dc1d2802b034e0d041e1857d0b020cb21e1c5750ac60fdc2e78cdd0ad615d41e48347021a04241a0834b0672178432e8bd6874b15c4086857502160f0c1d247b98212042c22b808281230434083810b014e02a4014823d08ca05bc0484655868e0d045de86550fb11e362aa8a308ef30c2c94b84d50f6632145a247398f7249e2391c3dd0fb91ad668d877c8c73042408586730fb2020c31c8bbc8ce707fc1a381090682042c5de808308c219562c6823a8c5f0d546df4123877606f40914615837a4aba303c3bb2469155608681070aaa181c30a8045128a014c4af4615821a041c084892d00a6249a303c107021200f4027803b14c515562f4803b0aa917a6086810912d2011449a45e1821a041c4c18add009e30022efcce318fe286c65545d3838a0fe22e7cdb91b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9426f44e785ce0bac2018b6b05da29f427e8563097e2da223fc2e705d60bb453e8407858a0192201c2eb05c20b9c5b082f705da29f437a8101067e12bc273876908fe1c54203840316de15545b2447f867e0b9c17582ed14fa0b845b082f709ce1db440f84af066613f427b8b6916da158c2ae84cb098e27a45b1808f06ca11fc31e863f16e61a6c374456385d60b9c1768a7d09ee2db427780fd05d60b841738b6105ee0cfc297853316d62dcc257863f0ac61b7c452877109cf03d402784e68ac70bac17382ed14fa1bd408082c5067e17642ed8b6f0c2617345b2850108062cfa2b0c62d0d05155628985cd0f8615fc1e844f988161f5496180630076139e03989608963141421a84ec88ef193c26184768943127452b90b6893b064c0c88f7088f310541e640b7811e02da23bcb3b0d6111b616d83090125104e26d9234840b490c937888b040a49e4310869687c327f41338229040e029a1e1c48b18d50eb622580fc874b0664438868f030d0e1e20b83a6870b0f740df8ad886e30d4c43e87a886a3106c65e434da0da40e410c905486973a7489f837f22710d1e29d849c868314ec05384a286730fc407e4091828a001c048432d83220024236432b81ce021a146c50f010d040e14885950ce903de2b6832d01ee003408180750681040e00684a90ada040c28d828d0ab21d9c03a80e11686258a146c0b10dee2e64264808881ef12a408183390a360a342ac832b01ed0a363b385d501c202e41468b60867312a45b6828d01ed0cb625481030dea0a4c19680b913e227e4441882b0a362e045cb859316b611dc258432d8cc21194254856d0206003403a832d06720d0427b851b068e1bd459f4347970a005c4b843419702005c4b6433986722e0c20989648673005c207896e865b2dfc00b896a80ff13ac27d807f0f950ca61398495015e035421f432589c603f2187c3e51a2a0eca182c5fd16824ab2181c16302ce024a180d27d030d0ba626d86f882a706f40a942cb87be0f62164c3df0ebd017e20b84231575006e00d805e8507006c187423f80360ba204dc01b0135087e00d8d28843b006c68341a38036068a103c01b043d076e00d86ba834f006c408419f803627aa0cac01b13ad063600d878a82ff006c2b9417b8036139a0b7c01b0add043600d82ca8217006c0cf410980360872083c01b0ad103f600d84f88127006c1a8408d80360ddc2988b2b08762e445a84045847a00f623289ce8073136c3ad401d84d6084a00dc093031a05bc084810b0f72020c1c384410006204c00e897d003a00f4049818d0f720e1c00187fd00360ed41d78ce4803b011401c803d012606343dc8387252e1ecc085810901020854083801d09aa03641548de509b637cc10282c11b41011601e8093031a1ee41c380030ffa006c1da87d28073063400d810b021200e4041403d812606343dc83870006204c08581090106006c1ac844102de158c2ba8df912fa10bc6f0846515be0dc201cc35906e5006e049803d00363024670401b807a024c0b7801b194e18bc65784730fda32aa00dc03d031a006c2b885630aea069c1fb85610072013c11f816f0ac205ec047810d0212155201ec093020e04241b1801d09aa0364154803d01fa0d5c0bf878f034e1584049835702de000c3fe92970f3a158c2ba81b3009a014c1d2817b07f6023c0468779020e04241b1801d09aa03641548187032201141968da2808b10a41b1801d09aa063400d85710ac60d1c086810906820d2c19c84db08f2011449c84a10b1a19bc6ae417f86ae024c94b879d020e04241b1801d09aa0364154801b068e0ce465584db19821e3c94f82c10366071464d8cb9027a19bc13c40fd807a06343dc80fc82f704340858603069a0c9207ec363003a1354083810901b20aa4085818d01260d1c1a083870f1e06cc0de8d75027a16342c48081041208ea01ec363003a323c01e862f19c900f61ab8093252e1ecc3ce8c5d020e042426a80d9055203f467181a709b613642b08cf30f1e061c16081db060234c40ca8cd90ed227dc1028283040d00e608483c30bd200f401d8a80803b024c181801d070a000c181801d10260634084810b0f721ce46f2401d88ca06340b781090216069c1ba837707a60074047803907c2158201cc093195619541aa9240803b11941bb83d3034e04340838109021600744c789bf123a26ac06b80391366323c32a817f0e690076232817b06ee0f4c1ba8379034e042c0c6810d00ee024c08482c91152246c49080030e0a1ff43948655003a01141d68c7e85930ddc0c68b130216043403b834706961e842b1857507f60f4c0d3810b031a043403b857101fa04242b581390276163439b85ef065219742ef89a1134e264c4d1832501ae0c1420983cd132e16e43ab82c90b5e26922efc093021600ec01c88c50bc2177a32ecc651962054464b4329834e024c084810b1322230c32e89c882f7069c0c684651626042c0868077068e04241a58339039e05ec2c6832906ee0f4c33981a7012605bc08681070212023c4a188c914c2197455a46739322247c4e489cb25c600e4519465d800600e43fe8655876632aa181c62f070e04240858081010608542208303195e195461d865c8cab063408581090106118432a430381260c0a194c329190631c40a38c728cdf06341a0856b1792) (ReplayFast.packedGroup 6 0x27c07d409b85d60b9c1468b73011e2d8c07a8b6f081e02dc199809b099210442658b6b16e21a6c4f485930dd61ba42ec863d06861d640ef852316aa17bc5b3428d85d60b9c07a8b6f016e023c5b1840901fa0a342648b710b260bda146c0b7081203f417582e7011e2d8c07a8b6f081e03cc1768a7d058a0a345b884030a4a0f460858b6a817315ec05c428d8952040426640b9851a0bac173808f16c603d45b7840f016e03cc1768a7d02020b1405c8b7107a22dcc20480fd095213362618b6b0a4a2cfa204c0f305d60b9c0478b6305da29f4162833f0a26143c2848b6516d22db4259840887a30ccc37586ed0d7e19ec07e40b9851a164417582e7011e2d8c05b80f305da29f419980b916e60d4437586bf01fa15fc1e883330dda12e408082c5067e2d9427c8b6d0a3614845b58ac7091203ea05cc2eb05ce023c5b184b9016e03cc1768a7d058a0cfc05c80fd0a2614245b2840916d902e617582e705c22d8417c808f16c612e407a8b6f081e03cc1768a7d02020b1419f8565063a2dac26289e9017214b4563875116be19040bc8467967a21ea05cc293020220ac44b89f903d2119c05c431d8a4a18fc41988a511061b6c33886890c321b1217bc2eb05ce023c5b180f516de103c05b850f013603f45b584cb0a4a18fc3ac89e8851b164417582e7011e2d8c07a8b6f081e02dc079828d0a1203f417b89e90af60d4418e8b7316d2026c2648b6b16e2149431f8758863b0b9c175808f016e03cc07a828d0a1203f417b89e9095217645b18b6f081e0bb453e810105c22d84162833f06a22dcc17c831d0cfa130c3628b6b0d12149457e431d96e60be42ec859116c62dbc207810116e20a4c96081e906390bde25485d905d60b9c5b18b6f081e0bb453e810105c22d8426884c516e215ec5b5835116e60be4292863f13f50a3617b859105d60b9c5b6847f0af60a3223fc5d905d60b9c0478b6301ea2dbc20780b701e60bb453e82e116c20b1419f80fd0a26143c5b28b69096610245b985ef16aa1c745a9428d85d60b8417382ed14fa2db42ec8591011e2d8c07a8b6f081e03cc08082c5067e1594254841116d211fc2628b6b0afa10ac28d86c50e2a1a24146447f96d22d8453e8b6d16c62dbc20789e901ee03845b5876309861e8c5b884a7063b0c74233c47f12c1104617582e7011e2d8c07a8b6f081e02dc1768a7d05c20b1419f809b08210bde17582e7011e2d8c07a8b6f081e02dc07982ed14fa0b845b082c5067e2d9c2bd82f716da0a44287809b01fa10465b584cb01ee27a217bc3510be10a465b484b3081e040420840f5816e03cc17582e7011e2d8c1768a7d02020b845b0833f01ea2dc425c829116e60bdc2f58b67080a172c5d7835116da104628e8ae6880f1d9c07043518a121a6c2be86c486370ac48bd42f7867e0ccc37586bd0c250a4617582e701ea2dc405b82e116c20cfc17c840701fa0bdc5b285cd175e184c2c885d90522026c2658b6b13d2149431f92c5164605e2148c33f05d60b9c17b8b650b9a184c2ec8baf0b2202dc20380fd05c22d8417c808f16c603d45b884b901e60bb453e810106362dac26985250c7e27ec9628405082222845b38961154e19d41488aef00420d4218dc2eb05ce2da41768a7d058a13144f4831d001a005c18d896085ef02dc20380fd05d60b9c17682f705d60b9c0478b63081603d45b884b901e60bb453e8101058a2cfa204c1010a3e13e2203c2eb05c20b9c5b082f9011e2d8c07a8b71097203cc1768a7d02020cfc28986c30a122d943098b6d08161764348851f15f90bde2928b6b0136042e262808881eb0cfc07140f385ce0bac19f86f70dea2dbc5b880e38b46172c5d740b785ce0bac05b8961067e01ca05bc2e705d60b841768a7d011e2d8c162806508222d8453e855d0a32156c080875d0ece02dc990882101ea2b1c0278b67021214dc5b98b6b0de212b42ac408f85da0bac1738a7d05c20b14047840712c2038c0328b6101fa14643ae93210ed2208405b80f5158e0bdc02780f316ce042c084853116d62dcc5b686910db611d426e40f58a3214d42a0853f16da2dcc5b382f909bd02de3ae88210ed24c843b38b6114fa146408080f516d602dc56385350a8214fc5b68b7316ce1bc417c86910db6102426e84670ab1038e17382eb05da29f416283330aba12a426684c1099e2dc45b589e9052602d6032876113f202d4071808b01f62b1a23fc00d00e9101e19f821a851b208426e40f58a322d8429d8ac7016f0bdc07a408f85da0b9c146402385d60b9c086802316ce0b845b082f705da29f419f84ef0a9613f427b8b6916da14c410e80fd16d6132c26389e916c6023c14980f30eda27e405b800d002e01d44b0410d85d60b841738b6105ee0bb453e83330abe15b4203850109ee2d945b6810d0842107c20a8b6312c22dbc5b38593009e03d43b787a3094e17642ed8b730d361baa203c2eb05c20b9c1768a7d058a1dac200856716c20bdc37a810101ea101c96187d5097212bc5b18b6b021610945b3804f12c1100e37a8101058a2da425a8b3e80470bac17082e716c20bdc1768a7d0dea0404162833f08062dac273847f0eba4b0c9908769104203d4027896100ea00342aa8b69096a0c743ea89e9080a008c5b1455585d60b841738b6105ee087404d8b6d0a722dcc26fc6910dba)) (q (ReplayFast.packedGroup 6 0x1d8c55388191002018c5b7806b16ce10545b2803b088e0f0426c86f880d7008c2af82e705d60cf419985290a4614742958b7316d62db4563869b08ee1d443748b7116be18f41448b5a80c70b1417682eb05ce29f400b8b6909fa0b840118b6100ca1d8c400876110320cf401080190832107c5b38b650a52147401d8b7316da066c224869b0b7218645dc402194fa00645b484fd080204040108b6f0dee2cfa010ca7d16d213f42008423083e2d9401d809706c2328a00ccb690ada151425984b509562d8c5b88b6b083a105c212842308ee2d945b3896116de2dcc17c85db01ba1d743b193210f464b14253863d0b221a1200bc02305da0bac1738a7d02020b845b082c5002e2dbc2118427083e2d8c4b08b650032154c25c84ad16e22dac31686d703422d7c57782f303ca0a1462a401985da0bac1738a7d0046005c5b7841f16ca140420c8b67084e25842118b630abe100408082c501ba1d8c3b3871f003215644ed85290a3a2dac5b98b6d0d3612c200cc2ed05d60b9c53e8023002e2dbc20f8b65084e258401d842316c6100437a832f16e201ac31681a100322bba00bc02305da0bac1738a7d02020b845b086f700422db427b8017083a10545b18b6700c62dac20389da80c70bac173802116da0b845b082ed14fa038417582e700422db40118017082a2d9c28e841d16c60bb453e84f70dee15b4200810105c22d8419e875d25864c843ea84b916e2158423b863d16962dca00bc2eb05ce0bb453e802116da13dc0118401058a0ccc5b2808f0a3614742908b6b16ce2b1c20d841712c22d8c01d81e900c61d8c38f80a100d6005c4f4408f85d60b9c1708b6105da29f40108b6d0dee008c2008333011e2dc40868ac709ee040407092c30faa12bc25e8b6b014227a2047c2eb05ce2d940478b7305c22d841768a7d00422db427b86f7004615b4200856702020cf431684770d0e2dac07092c30faa12b45b1839b087e118a047c2eb05c20b9c5b082ed14fa00845b680230ada0cf417c86910a3e023c5b885610c7a1b6c571889e811f147c17582e105ce2d841768a7d0dee008c19e82c506660434563851f0d220be427b84010202038405b875d25861b6c96387d50c7a190415984bd16be07fc4f4809f04f1008637b8441004615b42b382ed05d60b9c53e82e116c21ab426a808f16e2008434486bd0d721a6c5b982f9016a2d94280809b16d610d423180a50a522d9c20d841712c22d8c01d85930afe3e5c7c3862908d210b2052c2eb05c20b9c5b082f900460bb453e82c5021a2b1c05b86db0c7a190435380a516bd02de28084010202227c45292c31066037425c8961084a2d8a05ac4010842107420a896116c62d9c0f485930a520442010c2eb05ce023c5b880230abe10042b383330042108420e841512c22d8c5b381e90972164c05a86c50b72182c276885b085210d495a8b6b06ca148c23e863d0c7e1ba45b940b58046157c2b38cfe804318d4010409b895e1bdc01184010ace0bb417582e714fa04041708b6105f218fc292831d13f6164c2ed8b63082e2d9a010c2ed05d60b9c53e8b65011e2dc437b80230abe10042b3810105c22d8419e82c5067e0ccc36285b901361ba45b982f90b5e2bbc53e85010ada10042b3857b0b0e16140be8463086a02045b58021095e14944b0803b012d026e2dc8b650a022dc42b6855f0802159c31e857b0b0e1614231843516d6196c32b84af0dd6176403287610ec62a9c3d1810303c62bbc9038b54811f1bdc011856d0ace0cf43168687011e15ec362408f867a008c2b685610c7a18b434384010ace0bb417582e714fa04041708b610d121a6c5b9857f0b520be42318b63085210d45b584ad0a4a1b6c45088a5103e20cc23e850106ca2d9420a8b6680470b9c17582ed14fa0b845b0833d067e023c27785430a9a13f427b8b6916da02d45b982f900462dc4264862d01fa158434385310c7a16445b380e316de176c96288a30f460a040f385ab15dd008e17582e105ce2d8405a8b7305f20bb453e808f09ee2db427e8b69043a2dac2808b650a9e150c27782c5067e0ccc011863f158e14d407e84c7099627a405b8b6f0b9a1f0c04d85910d122cbc0bc40b785262d8c5b5863f16c20be42c98b5b019621e40ef932116aa2be4962409b8b9a026a05ac2eb05ce0bb453e808f09ee2db42808b6509fa2da419f821f098e13242658b6316e227a405a8b6f0b9a0d443e140b585260ccc17582e705da29f427b8b6d0a661a6c37586e90c7a176427e8b690a9a164c5ad88810f4618142dc809b8c6a2ee2047c2ed05d60b9c53e82e116c20cf4199808f16c602dc07980f516de02e41468b73013603f435f850f0d821424375868716da2dc42c9847f05222d9a04dc2eb05ce0a345b9808f16c603d45b7840f016e0bb453e82e1058a0cfc19984a90136130c2688b6b13d203dc34d86e90ca22d7c14380b481370bac173809b16d212a41468b73011e2d8c07a8b6f081e02dc07982ed14fa04041998b710b26034441987151106218c410810b16d60bdc37586e90bb218f414083270ce90bde17582e70d121a6c6a28b6c82170bb4173810a81a30bac173808f01ea2dbc04d828d16e602dc17683d105d60b9c5b18b710b260bb453e8101058a0ccc232851b0a46149c2698b6d16ce2b1c34d86eb0bde2d540ef80d116be) (q (ReplayFast.packedGroup 6 0x4a34907924f140a392494d8f6f071e0dcc1e9805700b6140c09f812d08d6046411e8b111e9d179e10c854a8bc3001c61045df9f26176e2c28f5e8bab07b43708abb09062f14306817a853703ac1c341f18876083c31d829b0ca607c22e9cb5d04d615d2022c3e1008a02322e6c2b11fdd170614b829d041d16d61818138808f06f402345af87ca071456c45ad88ae11642c745ab8b1215fc413856d1a15168e33186488aeb1b8496485250cb115ce1f489cc8ae30f744e6417182e2024a2b7c3550776066450d456b87162e720b9c4db063e1e743d98173188d0abe09d813d027e06cc1574569800e002471f45638716314a2b0c2a311c1157e1aa8b1d11390abe5708a25055d156e3318475049e278c0a5455984ae287433344ab82a212aa2aac27b0e3611945fa4553940649e22a7c6ff0a9b25e41b942a5976a0a943e8454b83260bca0edc4e503b50a561aa82948a8f051c81a4545a152161c8cf45439886162c2c391a08a83427c2c391728a7f1dcc2f3453b80123bb216ac19305a9149e1f282d485570aac2934539833212b229ad2571431146612585188a670aa426a8c30897314cc25c8fd08a6706f40e29106896b12d404341df88aa163c22b81de8a5b0dfc0a688370c8514a629b8748846708cc1a7452782a2001c08e45258c620412117c357045d127e2b6849e87a30d4c1e842c5852e0b12291c08b1a4111861a98a4c84db118413641a38612068a26ec29d09b911e6283847880f30c1c03c445d85c21172143c507050d148632d85390cb1147e1aa92a2804b10940128cbc8a371c1c3cf84fe8a33093c885451182fa05dc14b813c896312c40c881931ded140687190c507ba42da038c071005513f629b85390be113e620c85f889ef1b843e844b9837e3fea00cc4b9003113b624380fc832b14ec68889730cb101c607e84c500e601c40fc819488fb1ae423e44e783263c8a26fc3df17f50c3629c830c89bb07cc35244d98a0e14bc07e44d386ae1b62268c35307d2174a267c66b1829133620384cb89d203f225ecb4d04e62fac2da8c8a84df09bc1308092896b2eec21d4225844a08ac04944b38462116404244b19dce06647e244af996a07143c88796895b0d541dd87ee895717f41bc86ff11b60aba254c1c5188d129e26d928a893f0e7c2d680c300e6058c01742d5838a13fc16a8ad2814b16241b085850a262844052881688ff04f40ba447d85721a8a23bc1fb02e911b673d90a5029a41da234c9ef16ed038e071833f068a18ac34385650b961b32233cf7f03263c8222ec69d10a5115613383e08893157c2b6849e885b051c31941ed8dfa160c0f692c8884f071c57043e1841e0f84109441188aa10f20f6c57b0dae07b43ab43e185b62f2c0ac83e0881f08a415b4409839611b2203c43f087a100e245844f01f90f8e590862687c327f404943d18af20fa451543c18d5a49bc92186e117921a8c26a82a90e1649e21cdc4d90a4a10ca138c37504e20dca1c3c0bb014d0d96602865a86730fcc19c435188ba0212074c0e901250d0e2888462866f08c4107432f88e21f841b683d90c3e0f8a193c231063b084410782a9047a155a18ac9cf013a0b7e3a7887684731b9413787d082db0c540b640c58472116406280cf010d05b613a822d0626084410792d9060e0b7c2c382c5024e05b409c4315845a2e82189c22d17450be60e686fb062604f217bc3df0fd10bce15882cc85db09cc96442e587d226da162c27d02b6024a159cff91ffe19a47f9429587ca2b8213ac25904e90a462b68802851b03ac23280ae84bb00d402b41f784ba2e8413481f7042611b409e428989220232143c531082a03f2142d2ab248633a2140c333067e073a136c211019a021a10fc2190012064450a406f83f201ba10ec24d0c8908263708abb1096183c3e141b78cc618940db85a083d301741dd85c083cf03f411f8cf4817f07e403940a986ea343c05480bf07510796304886a83c725fc1368315014d077e05e843a822302ec0d040bd817a021404189fd022106860178029084a0e8a0cdc0bb087a10ec0428083091e0b94285823b053a06520bccbe101090446172823a821b18341f885f5007617c2085c0d51a1d040e19f83450475040605d8083010a0394063823b052a029a07bc3dd15e22272055c49b04e602ac153865a81eb124c04640f389c6211a070c0dd20de124c8dc40dd8922125483340d188b20d9a046c08d087d032e05d83e1174502e61048636816f0d541dd8a4e816b07ec14b8092814b0bb4043409f8dc217ca04dc4c106de0e1a04bc333067e0752047c16d03d60ccc0ea406b871e0dca032c053009e239c42c88b080c714c41fd403b862e1ba2011c3370dd1008626080fc8033164c3328b5a802f0bac17380230042258400b8b69084e2dbc37b82c5067a0b845b082ed14fa006427e840102022cfc17582e7004600844b0841b16ce10945b1842716de0bb453e801716d213f42af833d058a0ccc29485230a3a2dcc5b58b6d0d3611dc34586e916e22d7c31e828908ce2d6a010c01700460b9c17582ed14fa0b845b0833d058a00842a3806316c6107420b842316ca2d9c5b7803b0a52148c28e81e916e62dac5b6869b08ee1a2c5b88b5f05120bcc4144063858a0cf417682e705d60b845b08023002e008453e801916d213f420080650ec2) (ReplayFast.packedGroup 6 0xb40e58379020a2e341f0826908aa05ac7838f6708d23d620b5c3e104d208f422a80110afe016c0d1816b185a3e347d18efb1eea11d41e8416b8022068c0b58f091e220b9477241a39eee3e941728efc82d7198c0b589cf08ea11ec7b6416b802221d443687e3105e2ddc2cd85fd1ee50416281859e810b06e41168ac310760842022c275037208b410681a3158500f6082865880233114022831702d600f421781f7010a077c1ab8585002102160428289008b00f4022842f062d118e1bc80a7814e2bca10dc0bb0685011610d804506ae0c5c2c2816b1ece118c7838475172614847994463808a0c5c2c2835702d61154008c0111e65011602281de814f0dcc6128782808b05ac18b84630912119429a813f02a2051c04280f5062e16140b5821b1e0e3ccc053804510ea1d343044535862e12242c285350aaa3ccc04280f504aa305a2aac53508c605ac18b848908ca161410d89cf10ee4a540988f328a6b118c0b58317091211942c283e1047a086c12483551eb5118e0468084862f3bdc01e8f51043605ac0428f7f06aa052c79e81f708aa0f847cf8f0f047a09242328475011a3e220a5c1470c2902160b5814b010a118c18b82691f3e12262c28f66862f0f842314085862e02140a583530436077c23184710a41088611e83e0810b12240a5821b08c6115460b85351ee23d847cf857f08f63e4c33182211c960f8411e89cf10ea1d341f08265047a026430480b10606115c11480848a6b15ec2c28f591ebe3d9c1a9847b0a430f8411e8248844305441104489829607dc231c03d1ea210be2c28f46862f0c5c7b843a3901e168c41786cf0e321f0218bc5851eb101b6015802f00da05d20efcf5d0b0a3e2202ac05518c5052e0a5816b83be15ec2ed414b82963cf42c28f328297051c0a585851ee20d4c95781bd1ded052e7ac83530023051c00892ae814f392c2c28e40807b07fc0b5857b0b0616142c385df007a029c62280071c82086c799814717fe14d4783823d049a274c1c38f67018e121424484950746159c2318100814f00f4000816b188a086c2bc8585000e39042c385830af61cec93885ef0f6a492c50c823d178e056409e80a71e0e052c7b387d1062e0ac49708f68814f04f40d981ff0176274c05e80a708ca1104075842f1dda3d7402c8f5b01ea0f7c7ac403d82d615ec2ef8585188a086c2908a190f5e1ed44f08c111eb215541ab8f5d0512023401e8f668aab086c62285210e1a2862290cc45043608640b5857b0bbe16142c1823d0a423ccc0a38bff049a04747838f670efa12146068f588a4308f410d8c4502d616142908f5906a61c0c10c8ad48a43311410d821902d616145d9929706ae3d7414480f51ece093c783447f86aa4a5a1b2c46506c90b2e1ef87c882d70b2c0b58e4b000e31120efc1df1f250b2e4f98f7e82d705ac0efc57f1ec105ae622816b1f26077c79e821b0c32043c10c858f059604ec11e82030f5e4c7c30484650a421cbc7c442cb82d63e4c10d8619021e163c2aa8f9f0596000423f85788aab086c2ad824f02963e243d784570876278401e447fa47205ac7c981df1e7a059c10d8619021e163c0ff85551ee211fc7c492bb08ae1354305447fa4e21d34214847308fd1556938874d04361864087858f02d63e4c0ef85551e790b2e10d8619021e163c10c816b1f26077c79e82cb027e280408e824f0eee1df47cf931f24e230347b88555851209ec7c4846508fd0b2e10d8619021e163c10c816b1f26077c79e813b047a080c3d787b3263e30342aa8f7083bf086c5ff8c4482d71834787821b0c3202ec0ef86030b1e1e4c0b581ee83bf3c3c05d860d1912086c30c81ff0afe16346228f9303be05e410c8f8908820d74165823d04e6080c3d68f9e85971e0c09e89d3144611941b98ef71ee20b2c7bf460d9e1e086c30c81ff1e7a31147b0810f0afe3e4c0a38535047a02ec05380c706ba0402063c0bb0f0600bc0fc8175053a031c04045ef80021c1a290c46508e609ec7b8447f82ce058c045857f0c3207fc217844102f202c401382a701320d8411e847f0a422ec432c83730bde0f3a305c179004e0d841da83b11efd182609c813b17ee07ba302c79f0f6a080c10a92db1585180e0dc815f03dd0d0e0428081137a0d0a13bc2770bd70d1461144858fae0a9c64541f1887a160c2be821108ba07c2088c485022114f613989d2843730e47ce85851ec907be017802903de086a136c23104d9055e94f8b071635016e1f082691f321154786805b1ede11ec77a8c150fc621547be405b80b63bd20aac68b0a7902d60498157039604e405a81548a7b14f41bb405b80b63d7a2f4c229166d17861f489c519690ffe1ef83fe8aaf09341588556813b11cc04e412d971e044202dc05b1e7616147c9858d1e4a03c409681b3038a04f409c8f95047a04fc17c86fb0bc23d3c0fb85e9067e144413d840f0d1517a67cc8139027a02d42fa83f31efa002c37445e188d6494450c412d80b63cec2c28f930b1a3c940788c7b0f2a1e6c9279243025a3d3c2358ad7143104b62c68f250b0a3e4c0c98c7b0f2a493c02d8f3b07c207dc22a82591f3204b41e98373071e0d7496a8e49010a1784421412d8b1a3c942c28f9303263df42a4800b09aa3e6c95d84db1f0d016e2c28f930b1a3c940c980f1037a1eac3cb8795243e)))) (q (q (ReplayFast.packedGroup 6 0x476403a91e101de47744d481a78d5e198c48b86c50a1e0c52044c0ef005201d41aa835306ae46bc24b8487174a06a48ec91e123ba1abc8eb81a723b6153c2fe891112261b14363856705ce022447541a7805201d41aa835306ae46bc24b8487174a06a40b58a43034e07ec2c68476834f0d541a98357235e05ac52184af090e2e9401491d900ea47848ee86af034e244448b85130d8e240417585bf11c5069e1aa835306ae46bc0b58a43095e00a403a8497090e2e940d491d923c2477435791d71bf637dc336808909120dbc1c7823f09de069c363858d0619069e1ab8913121a241c477860109ba239422385bf265a240c3ea81a70a3a243a244c35506ae05ac01491d900ea47848ee86af23ae04fc000858d218204743bd883f0c52110418a89130b2623fa18ac51306c10c3619f817c81130d541a98357235e12bc01491d900ea478435782150c3e022418685931226143c484430d91fe143c47c408986aa0d4c1ab91af095e126c24b816b071e4b5411f80890a2e24320d4c35506ae47648f091dd0d5e475c0b58353235e0d1419e829d0d8e23bc48b861f121a1c9448985fd23b6290c11f4075802a00a41df830d0b2a05ac0d48a4300ea07ee5d7881d03f604e203ac01502d600a42ca830d03520efc17c8a4306aa0d5c8eb91d9062a477427e823f091201d41b78361014a12ec26189a909b22f2225dc35506ae13b431c91df0cc6245c25d85bd020e238a03ac3bf03520c342ca801502d6290c1aa835723ae0c548ee8abb0bea0dcc8ef89a903960e3c33180750aaa22f2244c1a9002a0d541ab859523ae0c548ee85251576477c4d484888a4b00540b583bf0352290c27e823f121216541aa831506ae47741b780a51226186c31089110a4a23aa0d4c01506aa0d5c2ca91d7077e05ac01491d923b606a442b83d30b1a404416a90c0835300541aa83570b2a475c01491d923b617f41df830d0a9e05ac18a91dd0352125c24384af0b1a07dc8609155043223ac4fe8bdf047e08ec48889090d7e186c4894595802a14d62bf816a861b00541ab8355223a05ac01491d90afe16348eb90c1202206f418641a9802a05ac2bf835706aa00548ef91db0052476418a91dd23ae26a430881a8861b00046784015877e0c5423284810926122c248830d0722005407e44ed89da244447e859711b913b627688d70b26236a276c5990b2a23ea00ac3f106aa0dcc5218393230e41642cd8014861b0e441864015802a3aa2270c2a1161d0c360148315077e122c24884eb061904361c4810d06c112ee48588ed0c42245a186ca2f061a2972257c49709d912263318910884b0e7407e43bf86aa0d5c1a991af22da115c1a9835506ae0d9c8d7431581a203ba16fc35506a60d5c8d7410d882a215a077c58902d500a62c2835501de119429a858506aa05ac24990590922461c0148583230a198c2cd82de8053160c2c28355005203be2bd917e80530d542c291850a6a05ac24884890b2219fc1aa8585005214d47f9816b0922461c33188fd09760434277849320b236f46e085b908ca15dc2cd8901062a102c0778c4b077d0e462708846821b00a42c283550a6a05ac248918709264164245848908ca03f42c191850af645fc33f866311fa04341b984190836166c7f98911117a0c544798597009a2374474807f0de504361aa85850a6a05ac248857b22fe122c086858506aa46248c2853502d612448c3848923061b9c36885910cc619fc48c42c3856212ba014c5830a6a16141aa816b0926416424891870b360dbc1bc8465230a0b0c75489df072645fc6868663062a273c48282df10da02c441785a1027e00a41c8805310b223a21c8c3551fe50b0e1aa85850a6a05ac24990590922461c2cd8465058600561aa918506f2461c1c8842522fe343433189cf05be22f4436801518150b0e2c2800d09120b0a2cdc355047a095412790ff07c244ea2b9c8c10da2460a2aac35506ae3dec760805d202114d61aa83530b0a45b2290c35306aa115c8b642df81320b7c32544898b0a0d541ab85b1090245f222cc00b002110be2ff922f16510e8e1aa8cec862f4a54180c79f02ad008e392802310950b968238e69029a41720efc08703be020a15bc44105090a7e2d98cea85170aa41064283a4ee2922129c2b104a508a612a82410f6e19320f8c1f10012001473d41f185163c720f7cfe5037a43ba0efc29f1479068e0cc81931e39056e0ad815d012504de52f81370491045e08b92468173084c05c8196830711c442a41718b521f6a0b5c35706aa45f2082d10d09b64402061c45903e102162e0817080b7030c09c8163027e0f8413285b50f2600442dc8085020a08a402d40cd8326046202dc3e104d209642c48681002204e409f823d04220adc15482e100b603347968f2f1e56198c35789170b460e8c3688f28819b004409c813f03260332082c0110b723c742c78193044a084415480cd8602061c00092168187030c082821107c204d412c85e9019a0a0c043835d0059041600885b9010a3c7400883e10186084415481b304d2096422a819303061e5c91187731dda04147b181cb033d041622a8f0707c209a47b38011018608440d985b9010a15cc7ac859f0c3203c416085fd1ed21b442f240c387c204d40d980110b720214134825904ca11540f7807d018608c411482830126) (ReplayFast.packedGroup 6 0xb460e281bf1fa905de0fd803b04f62c4c2c68176853f16340fd406380c621a480840b383f6013c14f8361016607ec14f8585004617642bf854c853f008c2ec81fb0b0a15fc37f422988ae07ee01181b306aa069c01d8139037e43fa011c1b306aa0d5c1a9802322da45f47f981bd21fe04e401d808c834f0d541a98089a2da0d5c046917c8047008c0d9835506ae0d4c8d7808908ae03be1aa835306ae46bc0278589236e15fc8d8858d06c21614858839f073a46cc21e843b02f600ec8dd8bb902721abc887814711bd0226011804f011202cc1b040898afe0222059c35506a60d5c22b91ae8113008c1aa83531d72022402783a72362159c21180b3005201d401d91b30b1a42c40a888db11b216ec2df88df0d962352059c02301de0d541a98357016503be1aa835306ae10ec8d7408986aa0d5c1a991af08961b8c1aa835706a646bc22585890afe10ec24181a680470224011827b06ea16142c6837906aa0d5c8ec80ef0135008e2bf808903f6008c01d822904830e3c38d8589054e13b2114c1b30112008c01d813900ea00a42bf81fb009e0d541ab91d9223a3b040a688db11b216ec2df88df11aa0bac2c486c683f70d541ab91d681132e440448389071e0d7407a843b087a122c07e850b096906c601d83748113008c0d980f50b1216145c8857f06aa0dd414480750076122c4d4813909da41a488f91e523d20b8c52185f304aa101c07e868b0a1223d2011c1b1036615fc011808906aa15fc8f284650076124424981390b1247bc835858d224247b45c990c681130ddc595806310d1008e1e18a430ad603f4227802309c610da011ca43011200a403a836f0922008a044c56b009e02241ba41b18afe0d541ab91db0b0a06c204dc35506ae40440d98139013506c6521835506ae40440fd809b837a4472027c1b106b6013c1aa835701360d4c1ba91ae81370d541ab8353009e46bc0d8803b013610840b0c57f0a06475c7608555026a22ba027c04f0481053e1ba8229083a0d641c584cb0871013e02781b1053e043404dc14f0361013e0d8835506a6013c20891b702c200a403a803b236646ec357843d0aee0d64362830d013506362f3858d216105860d88869009f0d541a990030362141c16884eb23760b9c8db818d02c20f1421091b317721abc48388bf009e0354468418d86aa0d4c17391b709d646ec0d88029007606348d98bb901361abc186c41f11fe244c46f85970afe46c2173c58903610a7e22b81b084831cbc0d841b7a0de41a4331906c83630d541ab917d036e06c420a83c90453141c2868438836306c40dbc029079506c61aa835306ee45b20b0c43f087613a41d6414f86b6026a09ac151017f1634860409b86be026a059c521235d026e2bf809b06e60d541ab8353235e162421e81a70906136204dc58906aa026c1ab802923b201d48f0858d218214dc01d91dd0d5e02cc07e86c5098615fc46f88ff122e16648eb40b3876a0d541ab80010a2a3dec0ce8cdb0b91026e2bb853701fa1204241857f0b12069a044c40306c101be0cc84e680cb115c169403b811204fc014835508ca026c2d891811eb61204249849120b2461c01d80b105464b4c2cd80990e8a4aac9278787029e0904850815f21fd00ee03780bf0112026c2d8848b090201bc07e83550922461c24990591eb600a41e58ff300ea462401d836f0b36019436980b300563aa2059c4ef06aa36f46e0835700ba22a445a88b30166102c3ea8453265a111c45c406581360d5404485b10922461c24990591eb63fcc0149181027e000423282290c9a43fc43a886d0e56493c0a790a102be05840ae8ea922fe07ec358805d117622f42c9801e807701bc04d8355011216c424891871eb63fcc03a91890052460401d86e72306335417386d1122a01742fe8ea913be45fa01dc09b00de06c4232802900ea026c04485b1091612441aa849320b200ec36791871fe60a7c2cd85f7177e279c466806511e100ee2d88355230e04fc11490ff06e60a7c2cd85f5007604d447b406f81360d5404485b10922461c24990591eb600a41e58ff300ea46248c08dbd1b8210040db8ea900de017445488b501660ef417385d907e222dc18686d30a56230418c88ac861b0d541a983ea85cf0d548c3807523121b9c2b941b78b620e4c0d8841b17a106c61b985b08137022422b81b1036e0e34044848b09020e2407e82d30136124c21e81df8a16077a0dbc1b1036e0222171d1eb23c61abc8f342d3871e06de08683610aee01a20d8c1b1027e01d4014835506a646e4171830d0afe46c418a8589236e069c1bc802705ce06dc1698a4a862b0d541a98029236601d418a91ba861b0b8c1aa83531ed6400c75c806f00ba0c3218ac6af0b1246da186c08900ea00a418642e786aa0d4c8db91b90742343417342e388ae02220d8c08908ae0d541a9808909223dac01491b300ea46ec241857f0b1246dc5d286af0b1a10f48588bb9033a245c48688e50c3e07cc0d882e311dd0c362c4835506a646cc8dd91b70d5e22fc5dc843c85cf06a48d841a786a60d548d891b9005246cc8b68075237626a40d391b68353198c48b408982d615fc1aa835700520d4c8d7808902d60e3c1bc816b06aa0d5c8ec858d01df0d5c1aa8f7b1d8204fc00090c1029e1ddc3948555003d02261ab83550112477c8eb816b0052)) (q (ReplayFast.packedGroup 6 0xff4033417f821a05fa27ec47109f90ede1ee838d0df21f8c1db4579849a00521e1c191078515de1f283ca8ae711ec12442af88f61fb2150c683141e0a8410741c387be070a098c131055d0c5623983148ae30f740e1c1c30df1146e158851a8ab316245d445558562045a034c38f04e215942b689bd00d1153e12782288a9b11ec24cca45182903be23a8abc817b0e3c1b9827b0afe02ec01580bd093203ba29ac19124fd149600481f48a43086400383c51765147e23a824889a7136c2694117852e07d43cf8117030d146e11485178eea0422277ccef0f3e13ba18cc2b10631144e1ef83d10a17201437c42e784320b9a27ec4ab165113be6238775045113b6232824889cf08f41ac40c38462030a270c2b1021113760d9810889b30854105431989b208f418c44d9827a06cc2104217842e0e2a26bc4ab0ae10c8e26d832289970f741744131847a0a0a097c00703e9012e90792230dc204c4097823d03664b2402585f8896b09ec1c7846506e60f4c25a44c989b60c7a261c8370715130630b8360897f06fc25dc3dd048912d61c785588957488c1c5449785522eda0b5c16b087512264028854875b1fdc1d64487832607460e8829688ef0f745fd445d8f3e0a5a22dc2a90b9d098e0c983c282e306fc084413789362d3424286fd04c605c2000c001026d0f8e00083e288a7000444c414b8002052a08bc001022d011e0008046889f00042d144278002109a157c001055d112e000926885570004155444780022f3a124c001049110e6000851a886f00044d7442580022222211c0010ddd0c160008304865b0004196442180021e3a20fc001194910760008c80882b000460344118002321a205c00118c10fe60008c3a87e3000452743eb80022b821e5c00107f10f260008646878b000458e43c3800228ea1dfc0010e090ef60008700875b000438443a78002203a1d0c00124350e36000857887170004956438980024a5a001c00100050d7e0008a1a86bb00049144359800249121abc6610c4500f65ae826b007a34721aac5cb083205ec350435389362d342d486fc86770e1c4e980c709820d1a18cc00114a9047658b811c862b32dc60a431180024932186c8910f090c2e0a382ea852f000438341f9871e031a0bac47106fe1e9c57640c78f062bcc06381f9052e05d2063c0c7070d0bae000872685cf000465642779a1e02ec4e9831104ed0b8e10c828282f302ec0bc419b88ae066a16fc441157d0b5e9118aec853f000416b428380022baa120c7c7012508a60008b0c83f7083c108830704fa0a5c14c802e83eb000444741df8002291a0d8c00108e209220d4c5850b55069e07e8339173d0636000925282ef0e7c212416b8dc21bf4264809a82c30f740df8022826b0714084c0012441037628f8a3f0615014e0298d30817f0dfc7ac40b38322002422d4089800222647b94075849a092c83740218a5e0082035c1bf09ad013e00092ae8077041487f4029887a12fc21f402386fe2a9419d401598ea000602783550002062c1a9916d00d6005489d8089005201d401d8491230246248c381932142162c8c281270d5e089c270858103ea06a48bf401586aa013c05990ff00460054505823d027600ec0d340b38046013c1aa80151416092c0594015809e0d5403582b1231200541dc400180020222059d05900d60d541a9804f01ea45b2044c35506a6013c0444001804606143cd92430f2a493c3cb89e1241e0d541a9804f22da01ac000846500ea00ec24884932312461c82c859b140e317c5a390ff2276460c09c813b04b209940e58093166e0854113811f2141013e0358457009e01ac1aa83530b1a42c421d8029236602cc011800103262c640c240b3817e008c10a82110552062403580bf087a10ec014821108ba0aa4107823d009e0d541a991b309aa119406e91bb016646e43cb879b13c2222c3258bd90cc218ec8db40dd809e0efa059c04f00d6008c1aa8353016601d406e91bb0212443c09a87bb229104d61368355009e0d4c084910f016601d48dd8029236600ec03591b70d5e04d446f804f06aa0d4c2c690b10afe051c8d841358d8a2ee435b410983ee02fe2c4835506a6013c8a480b300ea46ec01491b3031a46da059c72f00d5026e32b8c4f0cbd013e035804f00c501ae1aa835702d614d405f809b06aa0d5c0b58353235e013c059806b071e09ec1b0853701df106c11f40b386aa0d5c8eb8ec1016606447bd40b380460a0c0c2409b86aa0d5c0b58353235e05841aa835706a646bc0b5803b04f63b0404d8379027e40441bb83d30aaa008c000873300ad026e1aa835706a606c48d7404d82fa0cd440440259d223b2c0a38e7e804702cc012835506a606cc0fd80ef1d72026c2dc829f2162013401185d9009e15fc3978361236200ec25540b38452013204dc02506aa0d4c02681fb016646ca026c2df004b0134012809a809b07ec02680b380521cba026c04f03f6018c05980250afe0d541ab804d0482475a031c4570e5e0d841c78b9108ae122c249836107120dbc20381df01f901360fd80b3004a15fc011835506ae01348eb8ec1026a236a026c35506ae475c2fe91d8804b05dc0d9813d00760dd41bb8b2b03f60e2c01280230bb20d541ab8062804b008c2ec874b004a069408482e30bba230402688d285c702cc45d804d119d) (q (ReplayFast.packedGroup 6 0x63c031814f0902122c07e83cf10ad0cde1f283db00c50b0e16190af215a093c1588a0b038a42a2161c0091ed200247b18f6707ca0b0a122cf2f000a3a2a000c001048a018c0c7835b0aed00064f98001034616ec84541a384a615e48d6400193e60004089c59b211500064f983070002160c0d1824f0225068e19b90af214e0ac40d18710866f00247b08f690326224a000c9f30002044e85680091ecd00064f9824f000208a48574001801207c47b48cc305620004089871080030cdc852800121550cde0048a2d00023d92183c9f305c341dc0048f328533093c27642878b2e170a13ec58d0b16161c2c085ac82d716040b5422b845a083407a822a84cb08b4106822b841e0c1c2d341f390ce0cdc25982bb053209f20d2c36f038e4182083c1930a4d006e04683e1091603d4144810700ca18cc1b983fb079e069420c801a820f02341f08265091612040f98373099a041a0f9c3fb079e069420c81f282db01140b64155850e101a05ac58305120f840468481110a09641328155016a0cfc115872504220b8431d845106a502d614480b484832ae412042278126072c2da419f84b2099455c819f0126089c10845ad82d6124421d8b49089a026c34f820d0b1d05ae248843b02d607b42c585ac8b4f274413e428780c64aec14388568b4b07340ad457786ea0dcc240833887c704f409c823d027e00020a4c21907c5014635983bb078e01440a4455d9f96002c7e24529849e1b4422745118aba0fea210c3910bdd0d4e19c85f081532cac054418f8aca063a012c10f004904de1a98136815712f405540538a56014a1d4c5b900210cd620b8528823f043c08f41958ea2065211cc33504710dbe83190610aee419204ac3e1072a0a24046857d084202520f9c1f3012e07540f58bc083e704e4288833f03e62f02083c58f0752159c1b781390a2207cc19f810686df0ea42b3809703aa07ac083c6c91669025604a836f020e17b450f41078272169c2f9409586e616942f8401b84ca163c2f08211012a175c00d810702711336046848110ae101e26684e3080d18ce046848b09020e4c07980fc8bc3096415a819f0d92175c0f981eb027110863418a0f1045063e073818e8807442c82391091e66093c10f42d387ca07141e5424584f615ac1698a43080507e62c8811f025209142f090d3084242444f98fc10c6640ec7918005214607e473f463387ca071c08f8b150c661e22210c11f0bc2434c7e083e5038e10842e786338e7648e402b8c93006e3c8a210c5e1023e1084869462f9cfe001479145e1848a047c31790911f8217842c8811f214616241c58137241e303c81d462f823e18bc85146318dc218b2122c11f2146047c859863121a60f7408f81bf048a2fca318c11f0c66435c08f86308c67047c1c5922321663f0462681a88c5f18bc86b863180162fca317c5890dc21614316c2c1028918ae23d84468c5300241e1462780121ad46144621825207e230dc24b0229185e00385508c2b0fe472245ff80123d62217c3dd037e1d92210c389084110b62ff8723085e1fd41bc8465241e10b22dfc00b1da116ae10c85aa8b5316fc2d446139d5e19a475a461180123d72307c0992556063208fc5e303ea001c004811f1dda38e43078eef0afe3bd40a382eb0716093477e804b0b523be2307c1290afe162477a81f91df62ffc77245eb82523dac722858903f217aa2f1c1f50b7706f42dd45bd97c6114c71c45a193be0e643c18c2515e510b657985e313a5047e08f8009085a3bac08f842d0b3600242bf814b1e9d166e0048f46885b047c27d823d06020c2c0048eed0afe3bd21d1c47310a9047e2cd811f07463fb40a384531dd50e8e08f859b0b4210547a7411f8b36047c27d823d0f96085421683a3052e1dfc3cf85bc874713ec11e83a2823f166c08f8fe90b42455a08fc4fb047a1f2c10a811f085a404a08fc4fb047a1f2c10a842d16361e04927811f03223df2306c6e118ce1422305c2550029166e4f9859a8c1312ac0c14601889604ca2cdc59b0afe3fca2cdc3010b22166c628416b892205aa27cc6e109f2027a0bfc45702fd17be5c885ee8bef124c68745ef811a122c0d340b9817208422ddc5bb009d06a62c48d0b052206a22e4c5c90039103620685ce8a131b8461886a30a121b322f5cf4b1efa14c67c18bff1e15038e11e81330366027c2fc841901c60fdc2988bc886af0d5c37e45e584c63fe20a2c197042100960948145004917862bc90d6830300240c0411585060454175432f849a0cba152c3e91456173a0c0c191071206f43c4879d02660604100835c851b15fc3708589054a177a0a9c3e90bc20a340a9429b87d2071c4c68c13047a0a6a2efc6e1176a1f4415385ea8bbb0014796445b800a07d2210c789037e116c210429f837e0a7a2edc1990b290c061c58297241e0c0214fc29f160e04222e7c7890f3a055a2e5c3890ef9109e1f484268b9309ac5bc45c187d2071c5ac45bf8226077a2dec2f11de916ee08985948b673d7c20a8ff68b63064c2ca45ab969e047a2d4c1bf009d168e0c98989074d10560048191082902ce8b18f4d01663faa2d0c147008d166e0c984148b33051c229459588ba1eaa2c9c21907f10bc60048191147103de3678b2680cf0aa4084401f871a1f8c1d3882f249e0bc4003815106fe205400f80f708a6) (ReplayFast.packedGroup 6 0x26a060d101023e428a05acf25029a38ea058c199016d02562a3905c811b06640ef407983e207d203ac51706b101b603683cb23360fac8d1406da33a0fac8d240158ac24b4a000c06d0b02000400a807900ea01b41449019045601d400a809501a101e6000801500da01e42c0901280f3000400a806d00ea09f480c80f51f6201e47ea82550b16405c05a824880f3000400a806d00ea09f480c8581011a0f848098465047a0924061901680eb005400081a5002a000403a80f51f6101d600a80011fd2093c0608001002a3fa4127806d0b16405c2c0901301da092200ac06d0b1a00542c0806c802b0a2403a8079002a04a4036800123e606f4270822b22bd01d6000807906c601d407083b880eb00540368075045a0c7203ac08b00f200540368001016205ac8af81bd00ea1802058c001002a01e40368587052e4a5458d823d0496457c8ad9157037a4564248865f0d9e0c1203cc0010162182c00ac015000202342489186802b01b431e801500f203d4132806d01ea18f40cf83e0817309d41204079800201e405c90f3224a000407a854f209502e600080b90272055407a905482ab000407a907120d241b4158816e8273000489d8001049e08a48c4407980da00042c580f500f2447c879912320960a641dc4079800201b42c580f502a9005631e806d00f2005411580d1800201b404683e108ca08f42c581f3083e085c8f2866323d9005607a8079000202e400a91212096447c87991230a52449200ac63d00da00040d1801508ca03448359071036e0f2200ac01506ed034600080d122b6455c8ae91610cc60f22068c24f02fd02e62c5806c80f3000431e806d01ea034403c912105a20a2c084407980da1f1c13a808d07c20af42c3809313760b1409c81eb024e01e405c40d181a2000411181b52095088e000815582aa41620dac0d10c7a0004890911f036a43cc891824f0cc60ee40e982d113522e9a0aac0010c7a01b4046846503460a5c001835322fe111c8c2406d80da15ac0aa41fb83223e1205ac4650119025600081f7011a0f8480c8465047a1a2c04a80b52026092480b41f3a3d609248f841af860241ea0d2c289203105fe8c1841f231105be26e83e281e7092c11440c18452406a058c0f520b1021614b879f095101b600081f500c73d6c00490a0809b3f5408f8fbe806340e408f904a8057432c2bc907a80370564026813a8003000403192bb076a0c82000c00100360a24015402d9a72084a015c16d0455006e4f981f100360234240848b01e6069a00dc00113e607c4144844b018217a400d806d165a0e644ef85a1072a119424583d307f6106420d81f3005a0a842db802b010a02c401882bb087a084c26a823d07664b4404c406d81e607c40b7843f087613a406b844d01fa0844572839300fa01b20b7c1f1051203cc23284810916124c07e802d05120e4c0fd822300da02c4018843d01ae084c11e860e803700044f981f10182330c061801b0b1d030603f800080f73a6c00390888063030403e820f1a460842016c1a5208d0056595851110d50006144800102fe101c0008421005a03d40d1801507b645141c182551fca108c8a14015880e00b407a81a3002a3ebc0d78fd0802b0004203802d01ea068c0da858108420ee406889a9002a0a1482340158b02074c25c8519174e00c400a910a806300548818663221100b60188fe5005a422c2f190ee805b101c0008391005900c62038001072209dc016c08d01ea120424580fd07260dcc20d802b005a00c40b1840306ce13ac0b7807b01b1100e07d87510666081a13bc407000227cc13b844b01a2100c08f85792159100e2019076880f101c00089f309d60ee4068921908ca0dbc19b83530b0213340028ead088e3aca266cf65088e3d7a259c0051d59000614480f5000109de24985f713a61c3c13b440783e227ca032d08b000e3a72000c0650002101c2c68fae880f101c2c68064880f000420344519dda001472d4407a0023ffc2a78fe480cb101c032800113e6112e29d8fba880f0004186c9f3029f053c00380091c71053e72a80051dcd00064f9814f00020c341edc06520a50c3673380051e090006000830d029e068c1ed806520c6155c83243db80ca411a186c14f00020c342c68284861b053c000858d061a146c823436f9e0e0014734435b9cca0014781414f86b6053c00081a3070601941b7438380ca43ba1b7c60b22890d6e0a7800113e616341a9ce9d000a3d1a0d7c24b011a0bac0c6828308ca04fc95582150132049c05881ae829f053c1258014866f3ad40028f66829f00042c68001029e16048d6919d0b16023414c91aa861b27cc161ceb7000a3da20a7c001029e153c88581a382be252c0dc83830275053e0a7851b1d19053e4f980050a363cca000c9f30002053c819800720a60194733414f829e068c82285572085068e0038285034604561268114850b15e4831414f829e40c428d9044829f001c0a78e7500ca41920d1c0651ce5053e0898065000e146c732411380123c1a000c9f30002044c0a785bb212e427484d83e5038e0c34503414f829e068a0c7c44b1629053e125845700c6053c23282850319044e00089f3031e044c1619075212e427484d857f07ca162484983cb213206cc1f142c393e6063c0008113000e019419b8ea2831f00044f982c300ca))))) (q (q (q (ReplayFast.packedGroup 6 0xcc87f8033014a02ac2c086030176068c8bf815f027608f41cb83930b02023c2c3810f1fe630740cc84391126460c0689188811f161c0dc839707261604008824305623e140688f81011e2acc09840ab82fe43fa052c033015602947908fbf017b176c60e40a580660294055857f001a0d8c29285ea815702942bf8033015641ec2c28c1d1e423efc0cc8439218e01c652182f9071e0dd41b9853700e203f42c28589017a08fc07380fb06c20cac23c80c08157149405540a7871e029c03440ab806602942bf838f0b12000479b8f7d1f060dd41b9849f043202f42c280110a6e09c42f381311f0a3e0452186e106720a3411f86fb01560984204832a814b00cc85080a50066047c8c4806308223fca052c033014a43fc850918718b2330c7ad8ff30206460c1fc8c6f0432069c0aa9184814b00cc87f8033214203d4019806319863d6c8bf81152302160c8c2821f0432156c11e8bad20b2029409d4115852e168c3cf813f145103d6019800122f90296426813f08c60bf2019c0330b1a03d40524101822a07d2052c0a5006604042bf8620820300cc05280010afe038409b824b052e4a540804137a07641cc0a58fb282032c6c1149022814b029407ac4b50065030606c89fd17b50296019858d014a00cc1c780010b1216141b983d3018203d2079c0091442087a060c0011412199c1dd90d0814b00cc1c780011e463ce4779837506e6162400885371f1a1fac2f38f8b1f22290c05e8069047e12bc37080a509ca1a8204ac669002101ae0de84e0806700cc04a806b01e616048ce80c123363fdc000918b037a094c09b8cb281e700cc04a806b01e604040bc85a10b6642920bcd0351e0e06047d741018562094c225841c81e70404857406b82f206540ce80f309b60ac42c881a509b60ac42c380a705d21384212839307a601ac367884a834b3c1c3aa858720bd06767b490010bb6161c8d241958002465409480010f4a13820bcc00102f2065415881171f76155c0de8253215a32cc64c9034832b42bc0a5900082f3428c2aa9194826f0f4c2e8905c818315e47fb40958066047c04a8bf10b7203042c08f5f0cd206641dd919b03be31648cc8c6f00e6069a060d0a51e3a277c1e981231f7502560198001012a162c2c380c1074206341c5921f107a483c0bc8137032a176c29c88711ffa0f047fd41958716483c14b8591023e3fe400181bd1636013c0db823d027e177c2a241378716483c08f80111dda069458d8137049630ba0bcc2b319ae06f48d183c71ecd03067ae918d0bb63fd204ac11f025200040608f1d02f23eec1c5920f0b22176c0de8b1b009e310c11e824b012a18642424179a15a19a40da416f8776104a082c56d00e1040e0c88438820314947b440df89b60372020c4db061d00de2208100806705bc0198037008102ae2728c30806f036c2dc8c5900023f44799803720ee16040cc87eb220e31bc0d38073020a1d0c88640738ace209c37084e507a61e6435540379e66002401b40418022441462485870b2641da01fcee70fd63ca2019c179004e330c0008033007e162c0dc860302fe06cc153839300820eec12183c703320aa43ce80df24720f4c1d88377032a135425780e701b101060bf83930b7231640d2824301a20ac47b4403f8b72330c62c8fbb0b1e1fac0ce90a8806f000c23f83bd0ffa1e743968050806705e46618c59002200cc2c3817f04863fe41c982b1234a03442a28035836e07d2019c5430022429c0fa8fbb0c3202ac6618c59036e42a463781a7047203ec01b803500660bcc0ed90ae8067039c2b386191986000410a804106860cac01985610a1a141411380d9067e0b740398966806b039c2b38619198600fc01a80410382040c4fe823b05b601cc06c850712650706073832b0a1a2a52020c0e70c32000410a834306560a9c286850f15561874556403781ce159c0218041006e07ac08189fd25e607020f5c0e70ace00041a1832b0ac2141411380d9067e0b740e0c073125506de1f284390086199a0bcc52502f2043c2dc859f198631640d2819d98de069c0aac0e702a905e6292801082df05bc0bc819d01b600048858669020a48d20ced10b220a31242c385830af641dc88181490ab61104080904682f306740b78179036a42b428d8669215d06d600090a717e242b4621818d0b0608bc41f903504360b7c080417982f214947b386690aaa3da20d2cf630fd63bb20bcca09002105be0b7800102f244042c08c590372057c0d9813b047a05fc1c981a50b0e00047fa918b231a066414a8893231e03448ca41a582fe0e4c0dc81b30b0e160462c80011f0e0044779829504863e2c15880d11f2105fe0bf837282f300040bc90a2804f009c5a64179800205e4880402797d609cc01387d682f328240008f5c82df05bc0008179220206760d180bb0c0505fe0dc815f197d05e600090a282df05bc1e989df000205e4000810f0b1e18641c682970e6248e43cf8ff51eba30dc004805082df043c0b7800102fe05e62dc8011001205e20bfc0010b1e18641c692391eba1acc61b4071898a15940384179a2020b9c61b416f8002330c2be857b01e901a6000806882d733ec50c41558b06117c17c8087046608dc1134139991205e207ad07d225a44a479c8219033a1acc00481c081c307e408f90ce81a3162c3708827066a) (ReplayFast.packedGroup 6 0x11cc78a41d583e2428481a90ad04a242ba0e9c5230ebd01f603e9090838f003c85c41678ac227f40b3802f069e131c0d041c1941238fa0dac53f0715069e0a88452833b002c86b4161a072410c334903e80830714020415384ce006c5094139a17a002c85b4123801e1fac2c290b680fb01f486041159e420664862403597f6410a007c00f0069041618b840d0fca122203dc4e1215d003e0a9807b001e144c7dd407b806a003c851807b001e054c23b903480f701ec00790a280f7003c0918153022a04147dd807b02c1041613381f706c602ec4e9838706820d1c4ea8104822b003c0918153022a41dc0df8fbb05360de40e98591018d045608a8163024504560a9800f0272422c08a90ad20ee09342174139801e048c0a983dd022a42b43af90af0016429c1ec84410b0604e20c0c225041d058e05d8b7517d6058c0f181d48247003c09190a882c341dc08a82a48247003c0914153801e4282091cf1d1cf63eec1f481c501f5045685184712159003e0078035a18e3f1c79483df0cce0eec5f6402388b63ca2009c495087d003e0098571001d004e0118363034a008c84781f7001e008c847807f219a432c2688fbe801f06d4011800f006a42440098122806b058401a81a700f613f484381151f9501ee135801d17aa0aa403d838502a6136c7e6416182c200d427e81f7030105861b1803503ee099c24f8135870e0d1c4e940359e3600d47dc400f836a008c0079091002606d473f819d20f9004e22a8fc1002609a410982a90269004e81d84d721ad003e0da8023001e004c0e381c103ca058423b857f2079079623b90308383398c73b8ccf08e610bc5208e8a8027004c0e041db8bba3a22009c4fd03ca00745ea82a9002627ca03dcfb703b64222009c07b070a136c7e680131d1501ee7db81db00f507968438e89037e05840e9c4bb17e1070673c907502c215fc849400f836a008c0e081d309fa003c59c826904260aa423b8fab208a076e26d85ae801f0f748218e891f96003c42f41d3804611540e041c788ee40ca0e0cfb905ee161484a41b5804643048478363034a15fc0fb90c3219606ae13690c9044206c20d2c57f007904de73e81f502430014790400f87d207140078be72596015a009c3e9037e0c5c2e787e50e76004c1b44023804615c47df81371e4103ee002805d02420efa070c57f01c1008e01190c101f6048e83e8f2302463f0208ac57f0229048e1ee812317e506760b0857f219d008e07d8023033a06940d3c4770b0a069a0d2c58507ba0d8c0d581d903a6069417b81c521023c9c5ac81f5008610b20cec0fb0b0a41ec1b190c51e4206ac7df81d903a606642e0402381f606742c28022834f40c425f903e8047069417b908100462fc20d2cfb7097e3f120ced07b183a3efc213857f218503ee2c280fa82f308143fc40fb81f6430416390d081f705e407d8f27026e3f1207dc0fb00160bdc25d81b31f962dd423b8faa8027004c02b418188ee410a07dc57f218617f41d0898b01f63efa0bfc461071905e60bc90c109de43620bcc57f03020ac40bc817f032b11746204181a19a43a487085391e5d05e61b190c50a0232cc6678cc9036605e20bfc4cb1e4105e681f8b7521cd05561588c40826f0e3439d83e9038a10e412e8c0c82630e9c35785c4821b0a5c158843081f70fa4598403da162043409890a1218241ec84780fb219609b42c290c521820634445838d24e21f8c14b90c31a6634dc2ec90c9007a40e42398bfb17ca25f4219840506fa111428e882d100e0c5c1f6403da192174c01e90cc81f741ec86180fb06e239f41bc8589018e432481c8255036104c6850907b071a1f8c09890cb0b0a431422b858908764324232836b06da0de41e98361076a082486683f11e42176c2584131a0f60e343f190c301f639f42c490c908ae10ec232836b04920de412a80c7207100f6357801d092e00f208ac0c706f20a6a011ce8300463f12086d07b211e0a7c86340fb8a5a0e2a011c3e9038e008a068c4ab15d900ce09781ff00660344047856301fa03ec6378a4303cd03f600a856104e62f345f540fb811e07fc01981f50012053c2c280f59c9a1fac72540f3969a126c13981e481a303cc068807d025e047c0ff803306463b8a079c10101a304bc06881ff00663a645048e5081a3157c0fa807d01a20c8c00481ff0066394a068c00908b1030677680b3832203ca047c9f303fe00cc0f8407d800201f40ff80331cfe3c8c00289f280fb157c0ff803303ea00040048e4680ef01dc006808f0b1a44ea03bc08f001a423c00cc5251e95003600c858d0002023c00680190afe12d4059909080330064006808f00e33d1c7f2810f0bb6161c6134019811e0034060801913be0f4c094908b1e8e047c0c8914709b607bc2a44019818244fc84586271e8d0036068858d01a20e3c047800d20ea3cc400483730b0a0f4c87b83ad0d6500362bf838f06ea0dcc2c28537035601c42c285890afe0e3c047800d06c603ec1fd8979079e10042b6810d0836029c28180770c7a2e9403e80f5077606645bd8b6517122e2c147801881eb309c7f7810322d50346068808f01e903ee7a980110fd63baa07ad0ef03723d1c2c381b32282066422e818481a3023c877908b14123d1a060c0012279023e052858d0066029404780ab821e3d6c05e8ff2811f)) (q (ReplayFast.packedGroup 6 0x3efc001800f06c616242c28fc500163f2c0d48033086a120c26a817b246a017c27a4139802e006406e801700323f040018fbb0afe3f0c00783630b1204e47e48fab00ea08bc5fd82a91f960f4c09186e1178504e600b80191f7e000c0078559023716142ae40dd8a363f3200cc01701ba006428d90ae80671b84019843c81bb037400c8003002e03d601f90a081bf182485640dd8032000c00b90a321420f7c0078bfb0c12126481a846505da42b2028c3bb070100662c280170032000c1c692390a36044a01bd0c3219e40f487083df00a100662c282d901ea03740018589071a48e406f8019006e2e6a00cc00306c6005c007811b0032432c3d88f2c81bf005c001800f0b120d8c08d80f502c2137c06f41139e5e43343d890e881bb03740018017007e3c840bf8e7c81eb005c8608003001e0d8c868811b033903c6741800b1d11037e86490cb2072093c0f340dd8006005c0fa862f01be04841ef80f1000a3cbc16483ff08e6076c06e8f0081e30f7c74582c907fe11cc0ed80dd1cc5037e0fa85850006005c090800f06c6046c30481da8033000c00b800f06c6046c87340178032005c0fa80091dd5006600b81f50896005c0fa800907420a5c90f87b50b123bec50c823d027a06cc63d8010802f07d400b859b0032005c0fa8009000600fc7a54019800600641ef801703ea00241b18f4d05d23d5c30483a11eaa161400882cf02363d4a00cc017003102562388371173606c41f78af706fa0dec22283e715fd005e00181f5002e0254059c03f00c5025604a8017007e000a04ac0df05b2005e00b81f50012025428d8f90812b025400b81f5000603c405983df05d20f7c004849917f6119429e8f1681e3005c06fc1f5001215547c240b380120f7c30482e91f51005e001809503ea037c30880090752018c00483631ec218247b380f51ec6064c37081130b222f4c0b4816501e202cc1378219002e1a8a089c13908fa163a07ac0090c123d9c1e8847708ca14f408940df8b0a02540fa800306c6037c08d800901ea0f7c00887eb02c63e2c5fd8f1081eb3e04233843881bf07d400480950afe000c2c483a1074e0e3414b921f0fee493c3f187b50022037c24c83af07fa0ed41bc8361088203d47c38f8f02923e3207ac4651736078c0b58fa681bf3e0c63d888708d502ce15f80b281bb2dd40d98cb2814b06441ae409583ea053c0fa856903ea07c405281f50b12001c00482d90b0a0252052c0790b0a037405281f500060f7c003800906c6088c3048e5102360ba472940dd8b0a02940fa8007001203d2052c0e903e902567258e530bce393a047c46509310146239875e807f0f7c285849880672f242878a2e800700fc0198003211a146c85f4003806600fc0008003213a424403b908f09b6037473c80051e35000e03b851b006600fc7e68f2f1d1600140018389077a1ff43ce872d219a014411b8585215d00ce01981c10aaa00cc01f81f500123de2032c009012a17fa019c033007e023c2bf807700ca00048a3913d01be44ea047c033011e000403b80a522c63d340d38ea0814b029403b856901be455c7a581910455029603b81511d3d023e019803f1eae45a40c8800900ee08ac7524033807e146c05280330afe023a019c03323d63b2400381fb0455020e0028002807f020c01f908d00ee39e422d8f1a8107020c01f81c1852e000c0048f48823716240914083810600fc08d415180ee070208dc07714120e341e28e3e810700fc03b812f1d3d00fe01f808314a6046a09cc16705f2089a08dc083007e046c85984eb2576427a08dc03f0106046c2c2909e8237020c01f8429216204e408d909f02471b842bf855903522f742248a2f104e0a44599411b810600fc84f8083007e3ef4081d0b1024642e2041c03f0106040c2c48ff0820700fc041900b0b263bba07ec00b1d7503068b987eb22e902ce15c8226810700fc0418f59007e020c2ff886122d9020e041803f01660b647b640b38b1200fc041859305b2470a041c03f010617fc0fa40838b1200fc2928083012b15fc7b74083807e14947ba82191ed60aac72180831ee600fc24f85851eea08647b58429093a3dc4166800b05523ddc0d48ba9166630c2041c3e505aa0042039c1031ee900fe01f80831f7616247df857f0b0a3f0c7738fc50aba12c41dd85390ac63f1c6858a4300e612ba041c09501063fcc2be8032812b16240e5901701663bc2041c0c11ff900fe01f80a500f100fe03b803f01fa046c0a889f3000a020c04a81da82a303f403b8136823739f45f7800b01063a2207ec0fd039615fc1e2877d0a4216248f3815102363e0a07ec1cb0b1201dc76282190c2900fe07e81ef03ea0484002803f002107be7428e7d0fd62fba07ec0fd0afe00cc07440fd825e162407e41cb8afe00ca07ec57f00660b9c762401b803604f2041ca430b1215fc2c2856318de07bc4138239067203f40e5808284873a0c0028f268243048473e424187ca03ea079c4bd01e508ee0048f68846f0c6487442338562492a115c5cb149103a600480071c89020e11f8351010627f407442258012289a111c009000e391a10dc40f044d0826367864d10e606320fcc86f030907be2c281ee83e70f7435941ef8dc215fc37d41eb83223e4a0f3c47117360a0c30f821683cb0ac4243408fa312023c8a341e388e2) (q (ReplayFast.packedGroup 6 0x119424a848307a60d541b685f30fbe06cc90f805f007a41dc3b2824b0061017e5928533031101762bd800120ee06f401f803d00af1384866401b8002006c83c90bd0af20106180908c8037006402b801b00ba00fc020908e80bb421c840800b20f5006e02b801900ba006c84a859503323c6a02ec05700320166844907521020ac41d0921f18823c6202bc57b20ee000401f803d008315e4865401b837a15e427090ec803306bc00bd07707be0412001c017000600640fb801a8033016c00c8003002e16147e2807f0b123f347df8fc900731abc1d3884f10e23b9a00cc0170072006400d40398006115402d8039207210a401f80368073005c02d8039000242c42c290b7257613543038f1e8073005c001805b03ee161403f8589007e433486590c908f6133c1bc90c508ae0d841da811507e1005e02d8fbb0072005c02d90a2807300e402d8001213d00e600b805b01ea428a01bd03b000240da00bc00303ee016c7dd805b215a016c00b86092141005e214801700b6000c01b8041011611d485790a1213e00e455e875f10160f4c1b9837903aa3c7466183bb214e42942c183492155010681a8d2f04ce284c09d81b30082099c0ac813b013205f404b81088083037418140378036016c001889b206a13ec11e84752142002c5f882491885006e00b805b0006006c7e08fcb1f7e00dc7e680411f7a0c547d580570196395202bc05b0006099c5be8d2f03023f2409d813f02ea02647e1404180b6006c7df8fc1006e3f3426d800300d2010422a8faa8083016c7e5814f039100de02d811a8037016c00180410036435c01b8455207500de02d90b30a9a430201ac38b08f60b5a00dc04100b6000c00d90bd21960f7c01a90ed09b60ecc3fa928d03a6410c133813d1e5a06cc02b805900ba03ac1c38e88806b226c01a401b8082005c02d80030afe006c02f80370196018a01bc08b00e618240d5803680e742fc26990b080bf006c02f806304ce2df409d817d053a0a8c03987be80bf148c041860900bd020e85f8a992161006e44d84fb058216142c482fb0035018e81b904507fe40e202fc3711cfa0dfc861404180b6000c03480410c5e07d2020c00300b601a402090cb1d123cb42b7858521cd0106001805b0afe01a402084551cc6116c780404184da11d409b804103ea0914077875f10160f4c1b9837900be0d2474380051e55017e4ff8e80808313ec1608585003708f41048144802f005c00d8023889607d200dc00300b6005c0078fbd00d2053c0fa401780b6003c00d909f0046006c02d90a300b642a40018cc300b6005c856903508ea017c0fa8063008242ba02fc4fb058207d411e886700c642940db82491e55008e03c801b80b6003c001801b00d2040a00dc05b0afe017c00d823d0106008c7424083838a020c7918e7f04824302041c1c5010602cc81c904305a64112059c0b308ea04dc1f28c5b1e5e03ec74540838b0a07d414b83a102420b3c07880831e4d02ce0ed81f480bf054c001405b8006016c02f82970efe1e7c1788eec80cb0bc4778405f8b0a000c1d0921f074e493c178805b1dee064c032848680b7016c02f80fd0166302202dc00300be03f4083803f0012016c07441078b0a098c01f83c31efd03f602f800101fa07d400485ff000216147b840fd8006064c14b84870efe1e7c032c2a918f608440d98215146a046202fc00300ca017c07e8ff503ee1844083905b04ce04ec09f84531eb9041e8c982af22f903f602f806501fa112c60440fd800607dc032805f03ea002403186091ecd02661338d2f13ea026205fc0bf1ebd017e03281f500be002402d800280bf088c02f814e81930aa4243405f80320324001800700be03f476384a71dc503f630480e880bf17643448589113615fc02f8ec709be39ca02fc609071a0e2c63e8ec500be3b0a064c0070012394423883d11c9902660b280dd012501ce10580c9010101960fa80990bfe15fc00181f700123db40018065000e01cc07e800900b503f675e8eb91d7e0e34938845501de39aa039c58502723af407e8eb880cb000c11281d900123bbc7b98f7700ca3dac136849f019601cc1f2867f09463c243318475186502660fa80990c22000c0fa8099020e07c40918139857a0f8412c821a820f02640fa8107198607c2083c00303ee005c04c81f5000618440838123871a018c264823a820f00247b380090f9613ec11e8a2d1e0e08c423a82491ec902660fa80070012000c0fb80691c72000c0fb806903ea041c04c81230445026600181f700d2001c2c280991d9a16fc760406988aa01a2091c007001203a41918e528133000c2bf85d903ee001c00481230b0a226c1f0823d0272026473680491cdd04e600380091ca1041e0fa857f000607dc083801700d2088a083c1f50afe000c0fb801700d2006c11e85850012001c2bf810701320e847388e6d059e39ba083cee11d8e3b6c0838ede813311d40c68257042e4aac937809908660a4c27884b70cc63922091c89b00d1037615a8d26812f0aa412d401983ee000a00bc00302a6284c1338bc7012e081c1c34003802e006484780031f7200fc00b80192116005c00c8fb92122000c84783df01ba0ba484e40dd8006005c00c8fb9211e424400783630b12182484d85850245017e3f189e10129006600c801701ba04e400c80171f76) (ReplayFast.packedGroup 6 0x1614012801f08ae008421d843d0a5e1354271817706c20ed400583a1074e0a5c90f87f7249e0c5c1d8806480431614010805a804b01640054021803e16242bf800b08ae00841ce8361076a4aec0cd84d5031a490c91a802500ae16640164057a3ce455c2f391e28043007c22b800100ae1cbc02e92bb06c2138c010405d83ae0f342b2851510fe129202bc45708764aec241848d064900b62988f4a803f161400f4025a3e245841239070803f16342c4800b0afe007c01282970f6a00b42cc8fa10aaa3d42016d20322ce08cc900402583260e9c14b85b1249e4a54012925f015a166424382011dd500962d8848720560ac47f6401f8afe00b40058025003e47d40a384531f11007e005802d0afe009400f91e30b323dfa00fc00b005a15fc00f8025052e4a54094805d0296497c11e902d00ae172419d405da406471417483df204900961368025032609b42d88069028e47ec8fc9013016e3e1a012c193052e16c43cf8069028e05040a18025202631ec24381df0376064c81582e9055a0f548148ce7258204c2012d1c72362472405b8f6e803f00942bf802d001601741d3924f003e064c5028ea10aaa3b4a02ec0250afe002c03183a7249e017a012c57f005a002c02e8025003f47d476691bf003e4762012c02500d30e9c175924f090e08f458180cc80bb09b402e8063874e493c30b8ed51852392a02ec193074e0a5c9279295140a018c76180c900b9018e0c983a7249e28140c6888b052e1e7c94a8c7b090e49b40d982a900ba3b6476e8ed702621abc17485fb01ee1a4a02ed25f015a08f426c402d805a01dc2bf800b00c601a40a5812f00b901a68b3902500d6480a031c3a7249e01dc02fc1930b62281402ece610aaa3962016c57f0016016c14b879f005a178c77b8599204900b60c985b1090e49b4154802d204e166477c402d871e290c1b980a704f60fcc257823f01ce0d8457d802c80b7002c2bf805980b2016c5f184531ded016e2ca814b03d501661d3924f032616c450285bc80af407c8039015062a3ed2026c33d0359010e2c6800a808300140f44027804e03ca01cc23b215d00be41a80028047252c0014019800641f200bc10f00b5002e00b802f002e002c2c28fba8017005c00c8fc1004600047de800f000601347e2800b006e3f2a011c017004600be2c48fba8047005c7e68fbb0b0a008c00b8fbe8047005c7e480391f89006600b8fbb0b12161400b80431f723f240018fb7003201340118fbd001e3f142ae838b031a06a41e0804b0742488c2bf8465008220f47e1836b06da0eac1434023804616240018017005e010c03b830d0099010e00b80431f8e000c00b829f1f6d010e0178017000601342c286310ab900be00c8023802e008a00cc0171f9a3efc00c85851f89006600b84db0c0e3b9a00bc017005e000c83e801921660c0403e402f805e000c83d802f000641dc0178019000641e40fa8f19000a12d473b402f803200bc84f8585216e176c78f402f860201dc03c857f060201dc2c281f5005e090a020c6f9246a2b441e983b508821302017c2970f3e06f41e380b5009d00ae25081de8033005c00c8c3d000600ac00c858920ed00ae00c802b005e162406f402f803200ac017800f008601042c484d518620b048454043803200ac017800f0032010426a8c310552126457a835880831b841ef836307662c943fa8465241e1bf4964867901c500be01784a7064e4272017c589008100ae00c85892141006600b802b21460064001802b20ed006601580190006015c02180df001e1b8402c857b005d0166316908a8087015c1ef802b00b2015c00c802b07be003c37c84990856010c8554059a1560cbc856402f801e0e341c584990fc6012c23283fd027e1bf41bc846d054e00ba02bc02b2141010e0c68257107e0f0423283568057006400b8003005641f407090c08057000c01590850032010c8438d17001e1a242ec838b2446278404a83d6808700ac001800f00320d8c02c907a8057000c015804300ae182414b83172135015e001801900560174021c363034900ae00c805707be0174015855107be0a5c333879f00861eaa02ec00f06c6016604781a880af02f4790402b9e560cbc79640198056000c83b802b0032010603590ae8057006400b8003005641f403590d880570064001802b2112421483d82b107be136c0bc83b280570e3491c806b0b0a044a00cc017000600ac00c80412115006600c907c8057000c0158041213a129c8474041852e4a543cf804102ae41ea020c2970f3e4a541ef82e902ae4222015c017000641f42c290d100de165200cc3012121005e00b82d90032000485f80010032000c02090788037296c1b04019801e005c0018019003616140158589006f13ac019402b838641ec03590cc8037070c01540198006006401f8301211d005e00084290006005c00790b920f2006c85f8057217a01fc84684eb0026063c01b4057801e000402b85792119015e000801b00fe42fa00dc0010081005e000909f0006006c00b8019037a0424154803d89d630c200cc03f20f5005e0018017003200f40de8057211d00f601e80588033000c00c4017802e41dc0de807b211500f600d8001085200f483c81bd008242fc0f68495006e01fc846824b0c0101060de84e1008100f600d857b000201740f686e10baa)))) (q (q (ReplayFast.packedGroup 6 0x40e00f905681ff007c81a40fd803e427a07dc00101363f9a07cc15d13fa049a07bd0551d3e455c8af8035229103d6000834281e7037c1a140ab81563fba078c6d10d2903be88680ef0b1a4222077c5251e89037e06f92d280b7016402d406b80d6017a018c0e9006103ae208805e812f025c00140e9801a02d2073c0010259038e001907881c3488c41b836506d5037e96a84c506e90376001903081a701c483840d18006413a058c2e1045a3ccc0588210803300640009078814b01f402c80d100fa02942c290ee81a3161c2c28f3301a2160c2c980c081a3161483b4005800a3d92065c5830181015e127847524de015a052c58503fe017c160820d00061f2c10a82e120ee029479940c980be43c2063c0b5007e006a060c331210a14947a040bf8fd6006a05ec193108902d687f8f37016a07d205cc2190a6902de0048262816b00242c6907a802b158400a92d518a501160228002814f05b40014069818a000a032c4c30f8101360538e5a80373f442c4809f016a3f4c7ea804d1fc6006c7eb85851fb605bc774404d86c601a42bf83a1243e1864032804d0b0a16340d98fdb18f6002a032c3631faa03fc1c692390b0a019205acfd50b1a002c1c680b7078a395a034cfe11fa601a472b801b1fae11c4068857f1fb101a600d8fd71fc23f4c2388cd1016a3f643318c15036206343f19271047a21cc57b80b91faa02f47d6806905fe03bc23b837d06f60e6c2228b00817b163406340b99fa6006c1bc839f026a01a205bc01b096a3f5a05ac57f1fa102c61548194815702c40008ff1015602c4059c09b1fc902c62c68003016102ae01983a70742213c90f87f70156406c77f83bb03e61acc0cc83c7107240ba055c3a1243e16340aa8eec8137026c027801a8137023c04d80ab0163007c00d40ab8006163404dc04f0036000c0fe809b009e006c055809f047a099c1348ff71f5e15cc7ff409b809e006c055809f000600cc000900f200a0f8411e8269201a0e9c124883108ca026c21f858709aa10dc80340ab83fe02a402f801a8153162c00140a786fe3fda04fcffd0b1a000c7ef801f1ff9026e15482110426085411e86250d1a113a00dcfd1008600cc7f185891fbe00047e985851fb6064c22b843b07160fc42329223076a006a019c09b000616340008ff100660edc04d80030b1a3fca019c09b000600cc2c68ffa8067026c001858d0b0e00cc26a8ff91fe6181c7764033800616342c08ff70b163ff42c38033087e3ffc232824901a208f41fa8e5a813701640fa8fd1008601640048ee880b3003402c40998b1a000a04bcab91a5e024c12f8d2f02b604ea04acfe507fa44ea047c581000502360e686d505f1022e00f8f688047008c041c1b9039a02e42c5815f0276089c11a8ac305ba34ac306827880fb161c001407b803e419203cc00d213e047c8bd4073801a42d408f91c880e3155402f406fa092412c0ff8077071a0d6c23f40699fc22ddc7d640659dd21acc7ed4063801a002a02fc00d0016013c00f85e31fc9013e00f800d0016178c006800b009e1794006800b052e1dfc2bd8ff7028e0474185404f801a112a025c3bb074e0e8491a884f243e0e92012c0bf1c810036012804f0002007c0259139001a007c027800122f601ac7f8404b803e01c400f800d0b0e0a5c3cf804f009600fc8008eed02aa3fe2009c013092a042a02ec45103e9016e00f9000809f162c00f800d0b0e043c025804f232a30fc7ae80b12319013e006801f009e3d940088f6909b610dc91a82a9056208343ff404f8b02161c006801f009e136c2c3810f003e104c0c682e907760f4c2a1805b184e08b410882a9021205c421281b314b2151202dc2b10409013e8d2919d03320eec29c83a10cce46a490f82f4800b00147594047858607d2006c00d009e007c0008587021e011c2a080211eb1011e0008f6b2366176c023404f803e0034025803f1dda0034025801f0b0e00fc0108ff88097007c05540478002400a012c22d041a0aa414b879f252a083c11e8187031611ba006c00d0b0e043c00f87cf184e3f942ed8c2a801b0094023805d00b6007c0ff800d021e160414b804f252a06f40258e5b043a3ffa02dc1ff001a161c2c0801f02520a5c94a87b5009e12e40de805f17f23eba027c297252a04a402d804e80bb00940ff8047001a007c2c08063003e01744f940638ba22d3424d84170152035407c80d318620fea02ec3370af2114202dca8705c9011e2c08025003e3d6c0ff807722fe3aa40a68005008e3fca012c5870b160174012801f00b501762c08025003e0e2c907810f00ba012c58591a31ffe176c7b3405da326335c7fa404ba336335c60d40258b0204a401286e1009a0a0428482a90612073c1a284e70fa10096025801f004a03047f8404d8dc213e42fc829107ee14dc04d404b803e160402e86e107160a5c907804b0f6a04fc02f8133047a15d43e88127068a013202fc13f036604ac04f84f90406307c558405d852e1e7c1c58773021e04a425c805d027e0614084818b0552049c0cb86cf00be3fdc7fc8ff31ff614e4776405f83c215142ed8f6280bb0e2c094804f009612e202dcff10af245e200fc58d003e016608f800a80af0adc17f402d800a11fa012cf6b236a02348d94021852e1e7c62082a9074220f41dd9235108221c200fc58d0afe) (q (ReplayFast.packedGroup 6 0x4c1a59139071a1f8c04a4013801e004c09e823d000600cc04b8235006203145dc80d7019e0bbc0c581f511260b0a009c019000600cc01581b301aa1634057823d00820d6400982b10585004e01884d50026013c034928b0099004e00180c51812004a027c00106360b2c02e4041806244ec02091408067135400c80030062000400281a301ee163489c92352516013a015c01900061634015803108ca13540008033000a008c89c9235164a013e3ff8ff8806710d400780970006033c11a808680570064001800102be04440d140258006003c018808d17f9006600781f708aa0f840cf80028027000401891b1237246cc8db91bb074e092433186af106211940ee8622801f0064012801300be003c012803300560064009807d21f1003e0278025005600c40308033001e18a479e406180560094019800f00c202c413140618afe0062019c58100310096012802b811e0062012c0190062000401291cb222a003402f81c7023e474c2f3857d239d009601280310002444c05a8f3503320eec1c683a7074248e4427921f146e0612012c00d0062000401540198066163403580310002009400c91c5216a02dc7b7401980d6009400080650032071c05b8f7280330194035804f004a00cc2c485fd00c2030400c8193026201fc07740618062000401284a100c204fc14b879f03f1019603580310002009485b86291ee101860188001004a018485b84531ee101860358001004a00cc0308089038d01862c48001074e0a5c927879f00c242ec1788f7480c317f41d3882f0b3a213c927800100ca018400c81f7217901860c98061019901ae0188001004a01b48e591c5052e4a540359113001a06fc58f90b680db0004012803300da026400f911480db01ac036800d017e02d2036c001004a00cc2c4806b020e01b4038808300e6030408f91d48107009406140738742487c1d3924f0326086427f80ad002d01c60838589003e030c2f380c080db444403991c7001a179c85a406b813200ce01980250062000407d917122e645d47ac81990a4e45b2019c02500d6016403683a1243e00cc018800122e6071400087eb078e3daa036c005004a00c400091cb222a0ca48e88049236901ae012800100da474c804851b00d64452036c02500da00c400083a1010a487c80381551ddd01b60188001239a403c21c81991ef1018e018803f015500960128063006603b41e8406380c6000c01280310b1a031404183a100da4ae4059809f1ff240040388ffe81070ca400281f700623f948a08c03227d01b60e283e900d9018e031802500360fa40e2803107420f440da921f08ca13fc041872f2209020e0cc85fd1e7501f6007801b00620e8490f80bd09fd018e012800d001e16a40fa402580fa1624041802500fa018c2c6800e80c701f404183a1243e0e9c927801f0122018c1788f3e812302e479f40838006163403ec031233e3fec1c692391ec61ec48c140718d5e0ac4078406380be43e200bc017003500f610a85348063161403e8031009e3ccc3148587020900c603e80310b0a161c0318039860e02d2018c03100e200c42c280a50bc6400201bc5bb01d500c608780030b0a43bc05280ef05620c440654025803e030200cc429003e0062011c001000a03da009c0130b02003c0478023004a007c72d84b9012100962c0800f0bc6008e04780130b02003c05a857f14a227ca009c57f011e004c2c0800f09720cb479940138b02007c0078101000a004c7ff84151ecd00160ff8039000600dc0d180390046000c01e8083006e162c01880010b1a001419b84690c5612cc0124037807200dc068c00300f706e40d9815f027608f43028296806f00e4001858d0072000c2c5803d007200dc28d82c2806f008c03d83b9006e00cc232803f07a2460a041c08f007101ee03e8038807b3024011c023007a00042c68f58807b008c01e80011e3d008e01c8003000216348b68001007a16342a081990b0e020c03d8039095a45d4019856f00463a9a041c083216a16348b840838b0215fc84f407b80f6146c01c407b807a000485f858d22f501be2c6916c807b005c01cc00100de01ec01c90790002163487e403980f601bc000885100f601bc0008f35032200e488a840b003500e6000806f00f63cd40c880310072030410c821f0b560bcc12782a9223600f488c407b8062092c006806f00f60e243d98c5f0106091c0614083801a0004041811f007242ea041c0010072475203dc00d0002007c2ff80c280df00c4063803900c6092c171811f045247c430d89f2806300c40378e6d08b63c2a018c07b0b1201bc0ff858d000600c41a6810d20e101ee068800d208e01bc03d80d120d600042c085870212059c04140d1800601bc05a805920ca01ac7d7407b80de0004833806f03ea0a5c39e8fb11e1607141f4825d087101be037807b007e3eba03dc58d01a203fc08f855500f50346037800301ba411c2c485850182034410c854b007e00cc077406f800201bc00180010b1a415a037c10300dd030e000842901fa0062020ce9d016601047a3406980020c6c7ac875522e500e606180c500d21624001800b13e60b84069811f0aaa00e2069c05f21dd01a62c480c500d202d402f80d3049608a4850811f2311034e03480b5018a40e401880d28213146c838410780020322082c04f20ed) (ReplayFast.packedGroup 5 0x4600081f7008a0c4c8c98eab0b02416c8c5803500210076000801d01a23aaa00ec001001a46347fa856f1eb9006e013800d0cd23d9c0cc83bb06be0aca00bc7ff2281004e4f9800d8b0200348bf800103ee461c8be8313015241648c282210a3d00460098018801b44ec03d8ea908b63d6a004c5870015001e0058587001603a4000800b001a441479980db246a008401d40058a4a00440878039000a005c00c807703ea00240114005800a02d400b801904c6001c00484b51c7900160008017003215fc89382970efe2054748838f016a0dcc79c83d30009005e1b18017003e00041d0921f071a1f8c0c980b5030e098c1548009003a3ce47a181830035007e0008363002e064c1c683a10e9a487c41e92bd016a31ec0c382a9003e03041318213000e002411e80551e723c0c04e8bfb172a014c29583d50886111433b401f86c609b400bc0b5002e00042928f38802f007c29280191e66005c2c480c106220864253838d074e4a2c24c82a901de49c4418842b0aa5008e0038e3c803f149479840198046000c00c90fd0046006400185890182008c00c80e3000600940c883a703a2493c15480b90a6a13cc0644019803e0062012cf6b0046000c79a801f00463c7c2ff89f28047043c011858d0a81008e037858d1eb20e8441e87f7243e06641dd804b18820f1c35988710b8e48d415481b3146e0f4c35685fb09aa17d435491d2803300340058079006e3fc2007c00315720064199800e8033000c55c826f027a169409d40138002000c13a80a9062608b4079400f8006161c00780df012608d42c580f4801f000c19e81ad01f1001635987f3249e0144154803d0421000600080190026003c002805a803300c400080590026001404d8fef205a173408b40058026178c000c001000a031a000c01303ea002400280011e69004e005858d001a001405a801b000200fc87e400f83ca017a002c00f0652001400c8013013202cc01f913a8027000c2c6800f0652001400c80012271003e001858100061634012800f1d6a116c7b3400f8046003c00980030b1a009460a85d90052118400880491eb500a600785d900623abc0248ea8804b0064001858d02be039c0d140238006004c2c6810f001e1764000854122f201248b640138032000c0008013004616340af813b087e00a40d080a30345008e011802b091e00940d98003001e025c6978013046a039404080a100ce0362015c013087d008e00c8003018a00c400280130002008c8a99151229e45348a586630d5e0e9c41889dd0c45008e00c8003000a008c00c80628027003c0018ab90066004c05d802e8027000c2c680190002))) (q (ReplayFast.packedGroup 3 0x34008801b01a2007400c8013031a015c03a82a9071a0c7c26a858b001e116c7b3801506860854092827f0505003e000858b001a00440b980d10036008c75b800f002a1aa41a189b11421004e068801b06de004a00ec1f50716488c1c6801d06de11cc1d18aed1cb5006e068801f0b02003400d9197233619a428d919c8037004400f8023001a0e3403a8025004e006400d802d1ec1009e1bf846106e23d9a012c2b1008d008e006861309de3ada00fc581001a2fac0138b7504e604fc0af815d003206cc2c5838b071a146c00e801f1d5e3adc25d84f71d61007e1bf80e0803b3ab42308f5e80230004008801d2279) (q (ReplayFast.packedGroup 1 0x1494000400780b2000a002c05f0007000c00280008007000c08780018086001c0058009014e0004008800d2282005c7a384130042451a000c5810002) (ReplayFast.packedGroup 0 0x14003800300120004158808a8003001408b80008013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36771 : (runProg 6 (evenMask 217) (s36771,get4 s36771 0) p36771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h70 h74 h77 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s36771 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R (R Z7136 u34 34) u71 71),(R u1 Z7 1)⟩,⟨Z1255,Z4973,Z7834,Z1255⟩,⟨Z2030,Z5753,Z2030,Z2030⟩,⟨Z2852,(R Z6608 u101 101),Z2852,Z2852⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3862,Z7496,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1413,Z5094,Z1413,Z1413⟩,⟨Z2217,(R Z6000 u101 101),Z2217,Z2217⟩,⟨Z3100,Z6800,Z3100,Z3100⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4611,(R Z7590 u34 34),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1580 32),Z5342,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R Z6254 u34 34),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,(R Z6918 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4853,(R (R Z7743 u34 34) u101 101),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1839 u34 34),Z5468,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u114 (R u113 Z2552 113) 114),Z6429,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3498,(R (R Z7012 u70 70) u101 101),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z184,Z3733,(R Z7154 u71 71),Z184⟩,⟨(R Z1333 u10 10),Z4997,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2071 112),Z5801,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,Z6668,Z2965,Z2965⟩⟩,⟨⟨Z545,Z3883,(R (R Z7523 u34 34) u101 101),Z545⟩,⟨(R u96 Z1452 96),Z5144,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2238,(R (R Z6062 u34 34) u70 70),Z2238,Z2238⟩,⟨(R (R Z3152 u117 117) u121 121),Z6832,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z920,Z4736,(R Z7608 u101 101),Z920⟩,⟨(R u32 Z1630 32),Z5371,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2405 48),Z6359,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R (R Z6951 u70 70) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z1121,Z4916,(R Z7760 u34 34),Z1121⟩,⟨Z1860,Z5508,Z1860,Z1860⟩,⟨(R (R Z2652 u50 50) u51 51),Z6498,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3528,(R Z7030 u70 70),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z265,Z3773,Z7316,Z265⟩,⟨Z1364,Z5021,Z1364,Z1364⟩,⟨Z2136,Z5852,Z2136,Z2136⟩,⟨Z3006,(R (R Z6721 u34 34) u70 70),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z605 74),Z4047,(R Z7539 u101 101),(R u74 Z605 74)⟩,⟨(R u77 Z1511 77),Z5201,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2273 112),(R Z6098 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3203,(R Z6856 u101 101),Z3203,Z3203⟩⟩,⟨⟨Z990,Z4767,(R Z7692 u34 34),Z990⟩,⟨(R u96 Z1650 96),Z5403,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),Z6377,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3395,(R Z6968 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1162 21),Z4933,Z7778,(R u21 Z1162 21)⟩,⟨(R Z1946 u34 34),Z5597,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2754,(R (R Z6539 u34 34) u101 101),Z2754,Z2754⟩,⟨Z3578,(R Z7088 u71 71),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z357,Z3830,(R Z7358 u34 34),Z357⟩,⟨Z1395,Z5057,Z1395,Z1395⟩,⟨(R u74 Z2182 74),Z5938,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3052,(R Z6747 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4355,Z7556,(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1549 96),Z5270,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,(R Z6134 u71 71),Z2327,Z2327⟩,⟨Z3248,Z6879,Z3248,Z3248⟩⟩,⟨⟨Z1019,Z4800,(R Z7711 u101 101),Z1019⟩,⟨(R (R Z1760 u66 66) u97 97),Z5432,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),Z6405,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3454,(R (R Z6996 u34 34) u70 70),Z3454,Z3454⟩⟩,⟨⟨(R u32 Z1215 32),Z4949,(R Z7802 u101 101),(R u32 Z1215 32)⟩,⟨Z1991,Z5692,Z1991,Z1991⟩,⟨Z2807,(R Z6570 u101 101),Z2807,Z2807⟩,⟨Z3647,(R Z7105 u71 71),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3686,(R Z7141 u71 71),(R u1 Z41 1)⟩,⟨Z1281,Z4977,Z1281,Z1281⟩,⟨(R u48 Z2039 48),Z5765,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2865,(R Z6622 u101 101),Z2865,Z2865⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3869,Z7500,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1420 32),Z5105,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2225,Z6020,Z2225,Z2225⟩,⟨Z3105,Z6804,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4659,(R Z7594 u34 34),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1600 96),Z5347,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z6266,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3321,(R Z6923 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4875,(R (R Z7747 u34 34) u101 101),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1845,Z5477,Z1845,Z1845⟩,⟨(R u114 (R u113 Z2556 113) 114),Z6433,(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,⟨Z3505,(R Z7017 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3756,(R Z7160 u71 71),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1339 74),Z5002,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2083,Z5813,Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),Z6684,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3975,(R Z7527 u34 34),(R (R Z560 u67 67) u73 73)⟩,⟨Z1466,Z5157,Z1466,Z1466⟩,⟨Z2242,(R Z6068 u70 70),Z2242,Z2242⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z6840 u34 34) u101 101),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z936,Z4752,Z7613,Z936⟩,⟨(R u32 Z1637 32),Z5376,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2409 48),(R Z6364 u34 34),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,(R Z6955 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R Z1143 u85 85),Z4921,(R Z7765 u34 34),(R Z1143 u85 85)⟩,⟨Z1870,Z5534,Z1870,Z1870⟩,⟨(R u114 Z2668 114),Z6510,(R u114 Z2668 114),(R u114 Z2668 114)⟩,⟨Z3536,(R Z7036 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3797,Z7323,(R Z271 u5 5)⟩,⟨Z1373,Z5032,Z1373,Z1373⟩,⟨(R (R Z2162 u10 10) u34 34),Z5863,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6725 u70 70),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z647 77),Z4191,(R Z7543 u101 101),(R u77 Z647 77)⟩,⟨(R u32 Z1521 32),Z5212,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R Z6108 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3207,(R Z6862 u101 101),Z3207,Z3207⟩⟩,⟨⟨Z995,Z4771,(R Z7697 u101 101),Z995⟩,⟨(R u96 Z1654 96),Z5411,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2460 48),Z6384,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3425,(R Z6983 u70 70),Z3425,Z3425⟩⟩,⟨⟨Z1173,Z4937,Z7786,Z1173⟩,⟨(R (R Z1972 u70 70) u101 101),Z5621,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6548 u34 34),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3595,(R Z7092 u71 71),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z378,Z3847,(R Z7371 u101 101),Z378⟩,⟨Z1401,Z5064,Z1401,Z1401⟩,⟨Z2193,(R Z5958 u71 71),Z2193,Z2193⟩,⟨Z3060,(R Z6769 u34 34),Z3060,Z3060⟩⟩,⟨⟨(R u74 Z716 74),Z4411,Z7560,(R u74 Z716 74)⟩,⟨(R u96 Z1559 96),Z5277,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2334 77),(R Z6148 u71 71),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3260,(R (R Z6888 u70 70) u71 71),Z3260,Z3260⟩⟩,⟨⟨Z1024,Z4805,Z7722,Z1024⟩,⟨(R (R Z1788 u3 3) u51 51),Z5436,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6410 u34 34),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3460,(R (R Z7000 u34 34) u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u32 Z1221 32),Z4953,(R Z7806 u101 101),(R u32 Z1221 32)⟩,⟨Z1996,Z5710,Z1996,Z1996⟩,⟨(R (R Z2813 u51 51) u53 53),Z6579,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3653,(R (R Z7120 u71 71) u101 101),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3704,(R (R Z7145 u71 71) u101 101),Z153⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z4983,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2048 48),Z5784,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2887,Z6632,Z2887,Z2887⟩⟩,⟨⟨Z522,Z3874,Z7515,Z522⟩,⟨(R u32 Z1431 32),Z5111,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2229,(R Z6038 u70 70),Z2229,Z2229⟩,⟨Z3121,Z6811,Z3121,Z3121⟩⟩,⟨⟨Z894,Z4711,Z7599,Z894⟩,⟨(R u96 Z1604 96),Z5357,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6288,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,(R Z6928 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u21 Z1101 21),Z4905,(R Z7751 u34 34),(R u21 Z1101 21)⟩,⟨Z1850,Z5484,Z1850,Z1850⟩,⟨Z2628,Z6438,Z2628,Z2628⟩,⟨Z3514,(R Z7021 u70 70),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3761,Z7307,(R Z192 u67 67)⟩,⟨(R u74 Z1343 74),Z5013,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5819,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u114 Z2987 114),Z6700,(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨Z565,Z4003,(R Z7531 u101 101),Z565⟩,⟨(R u21 Z1484 21),Z5189,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2249 48),(R Z6078 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3175,(R Z6844 u34 34),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4758,Z7619,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1642 32),Z5386,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),Z6368,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3378,(R Z6960 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R Z1147 u70 70),Z4925,(R Z7770 u101 101),(R Z1147 u70 70)⟩,⟨(R (R Z1896 u5 5) u53 53),Z5544,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨Z2672,Z6520,Z2672,Z2672⟩,⟨Z3559,(R (R Z7060 u71 71) u101 101),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z310,Z3813,Z7328,Z310⟩,⟨Z1378,Z5036,Z1378,Z1378⟩,⟨Z2168,Z5867,Z2168,Z2168⟩,⟨Z3032,(R Z6729 u70 70),Z3032,Z3032⟩⟩,⟨⟨(R u77 Z654 77),Z4247,Z7547,(R u77 Z654 77)⟩,⟨(R u32 Z1531 32),Z5223,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),(R Z6117 u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3222,Z6867,Z3222,Z3222⟩⟩,⟨⟨Z1005,Z4775,Z7703,Z1005⟩,⟨(R u96 Z1658 96),Z5416,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2464 48),Z6388,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3432,(R Z6987 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R Z1196 u85 85),Z4941,Z7792,(R Z1196 u85 85)⟩,⟨(R Z1976 u70 70),Z5652,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u114 Z2777 114),(R Z6555 u34 34),(R u114 Z2777 114),(R u114 Z2777 114)⟩,⟨Z3615,(R (R Z7097 u34 34) u71 71),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3854,(R Z7376 u101 101),(R (R Z401 u70 70) u71 71)⟩,⟨Z1405,Z5072,Z1405,Z1405⟩,⟨Z2203,Z5974,Z2203,Z2203⟩,⟨Z3073,Z6775,Z3073,Z3073⟩⟩,⟨⟨(R Z746 u13 13),Z4483,Z7579,(R Z746 u13 13)⟩,⟨Z1572,Z5317,Z1572,Z1572⟩,⟨(R u48 Z2349 48),(R Z6164 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z6893 u70 70) u71 71) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1034,Z4810,(R Z7735 u34 34),Z1034⟩,⟨(R (R Z1812 u97 97) u115 115),Z5440,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2483 112),(R Z6418 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3465,(R Z7004 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u96 Z1236 96),Z4960,(R Z7816 u101 101),(R u96 Z1236 96)⟩,⟨Z2009,Z5715,Z2009,Z2009⟩,⟨(R (R Z2834 u115 115) u117 117),Z6588,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3660,(R (R Z7128 u34 34) u71 71),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3710,(R (R Z7150 u71 71) u101 101),Z160⟩,⟨Z1316,Z4993,Z1316,Z1316⟩,⟨(R u112 Z2064 112),Z5790,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,Z6656,Z2946,Z2946⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3879,Z7519,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5137,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2233,(R Z6048 u70 70),Z2233,Z2233⟩,⟨(R (R Z3131 u53 53) u57 57),Z6816,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4727,Z7603,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1608 96),Z5363,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,⟨Z3329,(R Z6946 u70 70),Z3329,Z3329⟩⟩,⟨⟨(R u21 Z1105 21),Z4911,(R Z7755 u34 34),(R u21 Z1105 21)⟩,⟨Z1854,Z5503,Z1854,Z1854⟩,⟨Z2648,Z6445,Z2648,Z2648⟩,⟨Z3521,(R Z7025 u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z261,Z3765,(R Z7312 u101 101),Z261⟩,⟨(R u74 Z1353 74),Z5017,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5833,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u114 Z2992 114),(R (R Z6713 u70 70) u71 71),(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨(R Z591 u10 10),Z4023,Z7535,(R Z591 u10 10)⟩,⟨(R u77 Z1502 77),Z5195,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2259 48),(R Z6086 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3191,(R Z6848 u101 101),Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4762,(R Z7688 u34 34),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1646 96),Z5393,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),(R Z6372 u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3386,(R Z6964 u70 70),Z3386,Z3386⟩⟩,⟨⟨(R u21 Z1152 21),Z4929,(R Z7774 u101 101),(R u21 Z1152 21)⟩,⟨Z1932,Z5564,Z1932,Z1932⟩,⟨Z2734,(R Z6534 u34 34),Z2734,Z2734⟩,⟨Z3564,(R Z7084 u71 71),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3825,(R (R Z7354 u34 34) u101 101),(R (R Z326 u3 3) u5 5)⟩,⟨Z1388,Z5050,Z1388,Z1388⟩,⟨(R u74 Z2172 74),Z5871,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z6737 u71 71),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4279,Z7551,(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1535 32),Z5258,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,(R Z6126 u71 71),Z2306,Z2306⟩,⟨Z3232,Z6871,Z3232,Z3232⟩⟩,⟨⟨Z1015,Z4782,(R Z7707 u101 101),Z1015⟩,⟨Z1749,Z5423,Z1749,Z1749⟩,⟨(R u48 Z2471 48),Z6392,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3437,(R (R Z6992 u34 34) u70 70),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z4945,(R Z7798 u101 101),(R (R Z1200 u71 71) u85 85)⟩,⟨Z1981,Z5667,Z1981,Z1981⟩,⟨Z2787,(R Z6564 u34 34),Z2787,Z2787⟩,⟨Z3619,(R Z7101 u71 71),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3858,Z7492,(R u74 Z497 74)⟩,⟨Z1409,Z5082,Z1409,Z1409⟩,⟨Z2208,(R Z5990 u34 34),Z2208,Z2208⟩,⟨Z3080,Z6795,Z3080,Z3080⟩⟩,⟨⟨(R u77 Z763 77),Z4563,Z7584,(R u77 Z763 77)⟩,⟨(R u32 Z1576 32),Z5328,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z6238,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6897 u70 70) u71 71),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1039,Z4817,(R Z7739 u34 34),Z1039⟩,⟨Z1818,Z5456,Z1818,Z1818⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6425,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3491,(R Z7008 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R u96 Z1244 96),Z4969,Z7820,(R u96 Z1244 96)⟩,⟨(R (R Z2026 u71 71) u101 101),Z5749,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6602 u101 101),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3666,(R (R Z7132 u34 34) u71 71),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z3677,(R (R Z7137 u71 71) u101 101),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4974,Z7836,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z5757,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2853,(R Z6612 u101 101),Z2853,Z2853⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3863,Z7497,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1414 32),Z5096,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2218,Z6006,Z2218,Z2218⟩,⟨Z3101,Z6801,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4615,(R Z7591 u34 34),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1581 32),Z5344,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z6258,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,(R Z6919 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4859,(R (R Z7744 u34 34) u101 101),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1840 u34 34),Z5469,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u114 (R u113 Z2553 113) 114),Z6430,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3500,(R (R Z7013 u70 70) u101 101),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z185,Z3737,(R Z7157 u71 71),Z185⟩,⟨(R u74 Z1336 74),Z4999,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2073 112),Z5803,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6672,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z3884,(R Z7524 u34 34),Z548⟩,⟨(R u96 Z1456 96),Z5148,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2239,(R (R Z6063 u34 34) u70 70),Z2239,Z2239⟩,⟨(R (R Z3153 u117 117) u121 121),Z6835,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u114 Z922 114),Z4737,(R Z7609 u101 101),(R u114 Z922 114)⟩,⟨(R u32 Z1632 32),Z5372,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2406 48),(R Z6361 u34 34),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,(R Z6952 u70 70),Z3339,Z3339⟩⟩,⟨⟨Z1134,Z4917,(R Z7761 u34 34),Z1134⟩,⟨Z1865,Z5511,Z1865,Z1865⟩,⟨(R u114 Z2665 114),(R Z6502 u101 101),(R u114 Z2665 114),(R u114 Z2665 114)⟩,⟨Z3530,(R Z7031 u70 70),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z266,Z3774,Z7318,Z266⟩,⟨Z1369,Z5029,Z1369,Z1369⟩,⟨Z2139,Z5858,Z2139,Z2139⟩,⟨Z3009,(R Z6722 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z606 74),Z4059,(R Z7540 u101 101),(R u74 Z606 74)⟩,⟨(R Z1514 u85 85),Z5205,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2274 112),(R Z6100 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3204,(R Z6857 u101 101),Z3204,Z3204⟩⟩,⟨⟨Z991,Z4768,(R Z7693 u34 34),Z991⟩,⟨(R u96 Z1651 96),Z5405,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2456 48),Z6378,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3397,(R Z6969 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1163 21),Z4934,Z7779,(R u21 Z1163 21)⟩,⟨(R Z1950 u34 34),Z5610,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6540 u34 34) u101 101),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3589,(R Z7089 u71 71),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z359,Z3831,(R Z7360 u34 34),Z359⟩,⟨Z1396,Z5058,Z1396,Z1396⟩,⟨Z2183,(R Z5953 u70 70),Z2183,Z2183⟩,⟨Z3054,Z6765,Z3054,Z3054⟩⟩,⟨⟨(R Z697 u10 10),Z4359,Z7557,(R Z697 u10 10)⟩,⟨(R u96 Z1556 96),Z5271,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2328 77),(R (R Z6138 u71 71) u101 101),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3251,Z6883,Z3251,Z3251⟩⟩,⟨⟨Z1021,Z4802,Z7712,Z1021⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨(R u112 Z2476 112),Z6406,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3455,(R (R Z6997 u34 34) u70 70),Z3455,Z3455⟩⟩,⟨⟨(R u32 Z1216 32),Z4950,(R Z7803 u101 101),(R u32 Z1216 32)⟩,⟨Z1992,Z5704,Z1992,Z1992⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6572 u101 101),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3649,(R Z7106 u71 71),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z3699,(R Z7142 u71 71),(R (R Z61 u10 10) u34 34)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4978,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2041 48),Z5771,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2866,(R Z6624 u101 101),Z2866,Z2866⟩⟩,⟨⟨Z512,Z3870,(R Z7512 u34 34),Z512⟩,⟨(R u32 Z1424 32),Z5106,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2226,Z6024,Z2226,Z2226⟩,⟨Z3108,Z6805,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4663,(R Z7595 u34 34),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1601 96),Z5353,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z6272,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,(R (R Z6924 u70 70) u101 101),Z3322,Z3322⟩⟩,⟨⟨Z1095,Z4900,(R Z7748 u34 34),Z1095⟩,⟨Z1846,Z5478,Z1846,Z1846⟩,⟨(R u114 (R u113 Z2557 113) 114),Z6435,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3506,(R Z7018 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3758,(R Z7162 u71 71),(R (R Z189 u66 66) u67 67)⟩,⟨Z1340,Z5004,Z1340,Z1340⟩,⟨Z2084,Z5814,Z2084,Z2084⟩,⟨(R u114 Z2983 114),Z6688,(R u114 Z2983 114),(R u114 Z2983 114)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3979,(R Z7528 u34 34),(R (R Z562 u67 67) u73 73)⟩,⟨(R u21 Z1471 21),Z5162,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2243 48),(R (R Z6070 u70 70) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z6841 u34 34),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z941,Z4753,Z7614,Z941⟩,⟨(R u32 Z1638 32),Z5379,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2410 48),Z6365,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,(R Z6956 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4922,(R Z7767 u34 34),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1873,Z5536,Z1873,Z1873⟩,⟨(R u114 Z2669 114),Z6512,(R u114 Z2669 114),(R u114 Z2669 114)⟩,⟨Z3540,(R Z7054 u71 71),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3799,(R Z7324 u101 101),(R Z272 u5 5)⟩,⟨Z1374,Z5033,Z1374,Z1374⟩,⟨Z2164,Z5864,Z2164,Z2164⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6726 u70 70),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z648 77),Z4195,(R Z7544 u101 101),(R u77 Z648 77)⟩,⟨(R u32 Z1522 32),Z5213,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R Z6113 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3208,Z6863,Z3208,Z3208⟩⟩,⟨⟨Z997,Z4772,Z7699,Z997⟩,⟨(R u96 Z1655 96),Z5412,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),Z6385,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3427,(R (R Z6984 u70 70) u101 101),Z3427,Z3427⟩⟩,⟨⟨Z1181,Z4938,Z7787,Z1181⟩,⟨(R (R Z1973 u70 70) u101 101),Z5624,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u114 Z2771 114),(R Z6550 u34 34),(R u114 Z2771 114),(R u114 Z2771 114)⟩,⟨Z3596,(R Z7093 u71 71),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z379,Z3848,(R Z7373 u101 101),Z379⟩,⟨Z1402,Z5065,Z1402,Z1402⟩,⟨Z2197,(R Z5960 u71 71),Z2197,Z2197⟩,⟨Z3061,Z6770,Z3061,Z3061⟩⟩,⟨⟨Z724,Z4455,Z7561,Z724⟩,⟨(R u96 Z1560 96),Z5309,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2340 77),(R Z6152 u71 71),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3261,(R (R Z6890 u70 70) u71 71),Z3261,Z3261⟩⟩,⟨⟨Z1025,Z4807,Z7723,Z1025⟩,⟨(R (R Z1789 u3 3) u51 51),Z5437,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6412 u34 34),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3462,(R (R Z7001 u70 70) u101 101),Z3462,Z3462⟩⟩,⟨⟨(R u96 Z1229 96),Z4956,(R Z7807 u101 101),(R u96 Z1229 96)⟩,⟨Z1998,Z5711,Z1998,Z1998⟩,⟨Z2821,Z6580,Z2821,Z2821⟩,⟨Z3654,(R Z7121 u71 71),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3706,(R (R Z7146 u71 71) u101 101),Z154⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z4985,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2050 48),Z5785,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2890,Z6636,Z2890,Z2890⟩⟩,⟨⟨Z531,Z3875,Z7516,Z531⟩,⟨(R u32 Z1432 32),Z5114,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,(R Z6040 u70 70),Z2230,Z2230⟩,⟨(R (R Z3126 u53 53) u57 57),Z6812,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z895,Z4715,Z7600,Z895⟩,⟨(R u96 Z1605 96),Z5358,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z6289,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,(R Z6929 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u21 Z1102 21),Z4906,(R Z7752 u34 34),(R u21 Z1102 21)⟩,⟨Z1851,Z5486,Z1851,Z1851⟩,⟨Z2645,Z6439,Z2645,Z2645⟩,⟨Z3515,(R Z7022 u70 70),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z258,Z3762,Z7309,Z258⟩,⟨(R u74 Z1349 74),Z5014,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5825,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2988,Z6704,Z2988,Z2988⟩⟩,⟨⟨Z574,Z4011,Z7532,Z574⟩,⟨(R Z1489 u13 13),Z5192,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2253 48),(R Z6080 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3181,(R Z6845 u34 34),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4759,Z7623,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1643 96),Z5388,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),(R Z6369 u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3382,(R (R Z6961 u34 34) u70 70),Z3382,Z3382⟩⟩,⟨⟨Z1148,Z4926,(R Z7771 u101 101),Z1148⟩,⟨(R (R Z1897 u5 5) u53 53),Z5545,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨Z2673,Z6528,Z2673,Z2673⟩,⟨Z3560,(R Z7061 u71 71),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z320,Z3820,(R Z7343 u34 34),Z320⟩,⟨Z1379,Z5042,Z1379,Z1379⟩,⟨(R u74 Z2169 74),Z5868,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3035,(R Z6730 u70 70),Z3035,Z3035⟩⟩,⟨⟨(R u77 (R u69 Z658 69) 77),Z4251,Z7548,(R u77 (R u69 Z658 69) 77)⟩,⟨(R u32 Z1532 32),Z5225,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2292,(R Z6118 u71 71),Z2292,Z2292⟩,⟨Z3223,Z6868,Z3223,Z3223⟩⟩,⟨⟨Z1009,Z4777,Z7704,Z1009⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5417,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2466 48),Z6389,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,(R Z6988 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z4942,Z7793,(R (R Z1197 u71 71) u85 85)⟩,⟨Z1977,Z5653,Z1977,Z1977⟩,⟨(R u114 Z2778 114),(R Z6556 u34 34),(R u114 Z2778 114),(R u114 Z2778 114)⟩,⟨Z3616,(R Z7098 u71 71),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3855,Z7377,(R (R Z403 u70 70) u71 71)⟩,⟨Z1406,Z5074,Z1406,Z1406⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨Z3075,Z6777,Z3075,Z3075⟩⟩,⟨⟨(R Z747 u13 13),Z4503,(R Z7580 u101 101),(R Z747 u13 13)⟩,⟨(R u32 Z1573 32),Z5319,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),(R Z6166 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6894 u70 70) u71 71),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1036,Z4812,(R Z7736 u34 34),Z1036⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5442,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2484 112),(R Z6420 u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3467,(R Z7005 u70 70),Z3467,Z3467⟩⟩,⟨⟨(R u96 Z1238 96),Z4966,(R Z7817 u101 101),(R u96 Z1238 96)⟩,⟨Z2020,Z5743,Z2020,Z2020⟩,⟨(R (R Z2835 u115 115) u117 117),Z6598,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3661,(R (R (R Z7129 u34 34) u71 71) u101 101),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3713,(R (R Z7151 u71 71) u101 101),Z161⟩,⟨Z1325,Z4994,Z1325,Z1325⟩,⟨(R u112 Z2065 112),Z5792,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,Z6657,Z2958,Z2958⟩⟩,⟨⟨(R Z537 u3 3),Z3880,Z7520,(R Z537 u3 3)⟩,⟨(R u96 Z1446 96),Z5138,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,(R Z6050 u70 70),Z2235,Z2235⟩,⟨Z3134,Z6817,Z3134,Z3134⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4733,Z7604,(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1627 32),Z5366,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),Z6351,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z6948 u70 70),Z3331,Z3331⟩⟩,⟨⟨Z1113,Z4912,(R Z7757 u34 34),Z1113⟩,⟨Z1856,Z5504,Z1856,Z1856⟩,⟨(R (R Z2649 u50 50) u51 51),Z6448,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3522,(R Z7026 u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z262,Z3767,Z7313,Z262⟩,⟨Z1355,Z5018,Z1355,Z1355⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5837,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z2995 u121 121),(R Z6717 u70 70),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4035,Z7536,(R u74 Z593 74)⟩,⟨(R u77 Z1504 77),Z5196,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2260 48),(R Z6088 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3192,Z6851,Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4763,(R (R Z7689 u34 34) u101 101),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1647 96),Z5394,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),Z6373,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3388,(R Z6965 u70 70),Z3388,Z3388⟩⟩,⟨⟨(R u21 Z1159 21),Z4930,(R Z7775 u101 101),(R u21 Z1159 21)⟩,⟨Z1934,Z5565,Z1934,Z1934⟩,⟨Z2748,(R Z6536 u34 34),Z2748,Z2748⟩,⟨Z3566,(R (R Z7085 u34 34) u71 71),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z353,Z3826,(R Z7355 u34 34),Z353⟩,⟨Z1389,Z5053,Z1389,Z1389⟩,⟨(R u74 Z2177 74),Z5872,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z6738 u34 34) u71 71),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z671,Z4299,Z7552,Z671⟩,⟨(R u96 Z1546 96),Z5262,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,(R Z6128 u71 71),Z2312,Z2312⟩,⟨Z3234,Z6872,Z3234,Z3234⟩⟩,⟨⟨Z1016,Z4784,(R Z7708 u101 101),Z1016⟩,⟨(R u114 Z1750 114),Z5427,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u112 Z2472 112),Z6396,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3439,(R (R (R Z6993 u34 34) u70 70) u101 101),Z3439,Z3439⟩⟩,⟨⟨(R u32 Z1203 32),Z4946,(R Z7799 u101 101),(R u32 Z1203 32)⟩,⟨Z1988,Z5669,Z1988,Z1988⟩,⟨Z2795,(R Z6566 u34 34),Z2795,Z2795⟩,⟨Z3620,(R Z7102 u71 71),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u74 Z498 74),Z3859,(R Z7493 u101 101),(R u74 Z498 74)⟩,⟨Z1410,Z5088,Z1410,Z1410⟩,⟨Z2209,(R Z5992 u34 34),Z2209,Z2209⟩,⟨Z3086,(R Z6796 u34 34),Z3086,Z3086⟩⟩,⟨⟨(R Z775 u71 71),Z4575,Z7585,(R Z775 u71 71)⟩,⟨(R u32 Z1577 32),Z5330,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),Z6244,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6898 u70 70) u71 71),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1040,Z4818,(R Z7740 u34 34),Z1040⟩,⟨Z1824,Z5464,Z1824,Z1824⟩,⟨(R u114 (R u113 Z2549 113) 114),Z6426,(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3493,(R (R Z7009 u70 70) u101 101),Z3493,Z3493⟩⟩,⟨⟨(R u96 Z1245 96),Z4970,Z7822,(R u96 Z1245 96)⟩,⟨(R (R Z2027 u71 71) u101 101),Z5750,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2840,(R Z6603 u101 101),Z2840,Z2840⟩,⟨Z3668,(R (R Z7133 u34 34) u71 71),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3680,(R Z7139 u71 71),(R u1 Z36 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4975,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5760,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2861,(R Z6616 u101 101),Z2861,Z2861⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3866,Z7498,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1418 32),Z5098,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2219,Z6008,Z2219,Z2219⟩,⟨Z3103,Z6802,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4639,(R Z7592 u34 34),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1582 32),Z5345,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),(R Z6262 u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3319,(R Z6921 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4868,(R (R Z7745 u34 34) u101 101),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1843,Z5470,Z1843,Z1843⟩,⟨(R u114 (R u113 Z2554 113) 114),Z6431,(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,⟨Z3501,(R (R Z7015 u70 70) u101 101),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z186,Z3739,(R Z7158 u71 71),Z186⟩,⟨Z1337,Z5000,Z1337,Z1337⟩,⟨(R u112 Z2074 112),Z5811,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6676,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z557,Z3885,(R Z7525 u34 34),Z557⟩,⟨(R u96 Z1457 96),Z5151,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2240,(R (R Z6064 u34 34) u70 70),Z2240,Z2240⟩,⟨(R Z3154 u121 121),Z6838,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u114 Z924 114),Z4742,(R Z7611 u101 101),(R u114 Z924 114)⟩,⟨(R u32 Z1634 32),Z5374,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2407 48),(R Z6362 u34 34),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,(R Z6953 u70 70),Z3341,Z3341⟩⟩,⟨⟨Z1139,Z4918,(R Z7762 u34 34),Z1139⟩,⟨Z1866,Z5524,Z1866,Z1866⟩,⟨(R u114 Z2666 114),(R Z6504 u101 101),(R u114 Z2666 114),(R u114 Z2666 114)⟩,⟨Z3531,(R Z7032 u70 70),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z267,Z3793,Z7319,Z267⟩,⟨Z1370,Z5030,Z1370,Z1370⟩,⟨Z2142,Z5859,Z2142,Z2142⟩,⟨Z3018,(R (R Z6723 u70 70) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z616,Z4063,(R Z7541 u101 101),Z616⟩,⟨Z1519,Z5208,Z1519,Z1519⟩,⟨(R u112 Z2275 112),(R Z6105 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3205,(R Z6860 u101 101),Z3205,Z3205⟩⟩,⟨⟨Z992,Z4769,(R Z7695 u34 34),Z992⟩,⟨(R u96 Z1652 96),Z5408,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),Z6379,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3422,(R Z6970 u70 70),Z3422,Z3422⟩⟩,⟨⟨(R u21 Z1164 21),Z4935,Z7782,(R u21 Z1164 21)⟩,⟨Z1962,Z5611,Z1962,Z1962⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6544 u34 34),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3591,(R Z7090 u71 71),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z360,Z3832,(R Z7361 u34 34),Z360⟩,⟨Z1397,Z5059,Z1397,Z1397⟩,⟨Z2189,(R Z5954 u70 70),Z2189,Z2189⟩,⟨Z3055,Z6766,Z3055,Z3055⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4363,Z7558,(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1557 96),Z5272,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2331 77),(R Z6142 u71 71),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3255,(R (R Z6885 u70 70) u71 71),Z3255,Z3255⟩⟩,⟨⟨Z1022,Z4803,Z7714,Z1022⟩,⟨Z1770,Z5434,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z6408,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3456,(R (R Z6998 u34 34) u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1218 32),Z4951,(R Z7804 u101 101),(R u32 Z1218 32)⟩,⟨Z1993,Z5706,Z1993,Z1993⟩,⟨(R (R Z2809 u51 51) u53 53),Z6574,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3651,(R (R Z7118 u34 34) u71 71),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3701,(R Z7143 u71 71),Z141⟩,⟨(R (R Z1302 u81 81) u121 121),Z4979,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2044 48),Z5776,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2869,(R Z6628 u101 101),Z2869,Z2869⟩⟩,⟨⟨Z518,Z3871,Z7513,Z518⟩,⟨(R u32 Z1425 32),Z5107,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,(R (R Z6029 u70 70) u71 71),Z2227,Z2227⟩,⟨Z3109,(R Z6808 u34 34),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4667,(R Z7596 u34 34),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1602 96),Z5355,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6276,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,(R Z6926 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u21 Z1098 21),Z4903,(R Z7749 u34 34),(R u21 Z1098 21)⟩,⟨Z1847,Z5479,Z1847,Z1847⟩,⟨(R u114 (R u113 Z2558 113) 114),Z6436,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,⟨Z3510,(R Z7019 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3759,(R Z7166 u71 71),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1341 74),Z5006,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2105 u9 9),Z5815,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2984,Z6689,Z2984,Z2984⟩⟩,⟨⟨(R Z563 u67 67),Z3983,(R Z7529 u34 34),(R Z563 u67 67)⟩,⟨(R u21 Z1475 21),Z5163,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2247 48),(R (R Z6072 u70 70) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,(R Z6842 u34 34),Z3158,Z3158⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4754,Z7615,(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1639 32),Z5380,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2411 48),Z6366,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3372,(R Z6957 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4923,(R Z7768 u34 34),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z1892 u53 53),Z5542,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u114 Z2670 114),Z6514,(R u114 Z2670 114),(R u114 Z2670 114)⟩,⟨Z3553,(R Z7055 u71 71),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z308,Z3800,Z7326,Z308⟩,⟨Z1375,Z5034,Z1375,Z1375⟩,⟨(R u74 Z2166 74),Z5865,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6727 u70 70),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R u69 Z652 69) 77),Z4207,(R Z7545 u101 101),(R u77 (R u69 Z652 69) 77)⟩,⟨(R u32 Z1523 32),Z5214,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R Z6114 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3210,Z6864,Z3210,Z3210⟩⟩,⟨⟨Z999,Z4773,Z7700,Z999⟩,⟨(R u96 Z1656 96),Z5413,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),Z6386,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3428,(R Z6985 u70 70),Z3428,Z3428⟩⟩,⟨⟨Z1192,Z4939,Z7790,Z1192⟩,⟨(R (R Z1974 u70 70) u101 101),Z5628,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2774,(R Z6552 u34 34),Z2774,Z2774⟩,⟨Z3613,(R Z7094 u71 71),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z398,Z3850,(R Z7374 u101 101),Z398⟩,⟨Z1403,Z5067,Z1403,Z1403⟩,⟨Z2201,Z5966,Z2201,Z2201⟩,⟨Z3066,(R Z6771 u101 101),Z3066,Z3066⟩⟩,⟨⟨Z741,Z4459,Z7566,Z741⟩,⟨(R u96 Z1561 96),Z5312,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2342 u101 101),(R Z6156 u71 71),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3262,(R (R (R Z6891 u34 34) u70 70) u71 71),Z3262,Z3262⟩⟩,⟨⟨Z1028,Z4808,(R (R Z7733 u34 34) u101 101),Z1028⟩,⟨(R (R Z1791 u3 3) u51 51),Z5438,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),Z6413,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3463,(R Z7002 u70 70),Z3463,Z3463⟩⟩,⟨⟨(R u96 Z1232 96),Z4957,(R Z7812 u101 101),(R u96 Z1232 96)⟩,⟨Z2001,Z5712,Z2001,Z2001⟩,⟨Z2823,Z6584,Z2823,Z2823⟩,⟨Z3656,(R Z7122 u71 71),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3707,(R (R Z7147 u71 71) u101 101),Z158⟩,⟨Z1307,Z4991,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5787,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2891,Z6640,Z2891,Z2891⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3876,Z7517,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5118,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2231,(R Z6045 u70 70),Z2231,Z2231⟩,⟨(R (R Z3127 u53 53) u57 57),Z6813,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z897,Z4719,Z7601,Z897⟩,⟨(R u96 Z1606 96),Z5360,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z6292,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3327,(R Z6930 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u21 Z1103 21),Z4907,(R Z7753 u34 34),(R u21 Z1103 21)⟩,⟨Z1852,Z5487,Z1852,Z1852⟩,⟨Z2646,Z6440,Z2646,Z2646⟩,⟨Z3517,(R Z7023 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z259,Z3763,(R Z7310 u34 34),Z259⟩,⟨(R u74 Z1350 74),Z5015,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2110,Z5828,Z2110,Z2110⟩,⟨(R u114 Z2989 114),Z6708,(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨(R Z588 u10 10),Z4015,Z7533,(R Z588 u10 10)⟩,⟨(R u77 Z1498 77),Z5193,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2254 48),(R Z6084 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3184,(R Z6846 u34 34),Z3184,Z3184⟩⟩,⟨⟨Z967,Z4760,Z7624,Z967⟩,⟨(R u96 Z1644 96),Z5389,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R Z6370 u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3384,(R Z6962 u70 70),Z3384,Z3384⟩⟩,⟨⟨(R u21 Z1149 21),Z4927,(R Z7772 u101 101),(R u21 Z1149 21)⟩,⟨Z1924,Z5548,Z1924,Z1924⟩,⟨Z2674,Z6532,Z2674,Z2674⟩,⟨Z3561,(R Z7063 u71 71),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3821,(R Z7345 u101 101),(R (R Z321 u3 3) u5 5)⟩,⟨Z1380,Z5044,Z1380,Z1380⟩,⟨Z2170,Z5869,Z2170,Z2170⟩,⟨Z3044,(R Z6734 u71 71),Z3044,Z3044⟩⟩,⟨⟨(R u77 (R u69 Z659 69) 77),Z4255,Z7549,(R u77 (R u69 Z659 69) 77)⟩,⟨(R u32 Z1533 32),Z5237,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z6119 u71 71),Z2295,Z2295⟩,⟨Z3228,Z6869,Z3228,Z3228⟩⟩,⟨⟨Z1010,Z4779,(R Z7705 u101 101),Z1010⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5418,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2467 48),Z6390,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,(R Z6990 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4943,Z7795,(R (R Z1198 u71 71) u85 85)⟩,⟨Z1978,Z5665,Z1978,Z1978⟩,⟨(R u114 Z2779 114),(R Z6558 u34 34),(R u114 Z2779 114),(R u114 Z2779 114)⟩,⟨Z3617,(R (R Z7099 u71 71) u101 101),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3856,Z7490,(R Z404 u71 71)⟩,⟨Z1407,Z5078,Z1407,Z1407⟩,⟨Z2205,Z5980,Z2205,Z2205⟩,⟨Z3077,Z6778,Z3077,Z3077⟩⟩,⟨⟨(R Z748 u13 13),Z4507,Z7582,(R Z748 u13 13)⟩,⟨(R u32 Z1574 32),Z5323,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R Z6168 u71 71),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6895 u70 70) u71 71),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1037,Z4814,(R Z7737 u34 34),Z1037⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5453,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2485 112),Z6422,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3488,(R Z7006 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u96 Z1241 96),Z4967,Z7818,(R u96 Z1241 96)⟩,⟨(R Z2024 u101 101),Z5744,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6600,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3663,(R (R Z7130 u34 34) u71 71),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z3716,(R Z7152 u71 71),(R Z163 u3 3)⟩,⟨(R Z1328 u10 10),Z4995,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2067 112),Z5794,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,Z6660,Z2959,Z2959⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3881,Z7521,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5140,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R Z6058 u70 70),Z2236,Z2236⟩,⟨Z3141,(R Z6829 u34 34),Z3141,Z3141⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4734,(R Z7605 u101 101),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5367,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),Z6357,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R (R Z6949 u34 34) u70 70),Z3333,Z3333⟩⟩,⟨⟨Z1114,Z4913,(R Z7758 u34 34),Z1114⟩,⟨Z1857,Z5505,Z1857,Z1857⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6494 u34 34),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3524,(R Z7028 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z263,Z3769,Z7314,Z263⟩,⟨Z1360,Z5019,Z1360,Z1360⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5846,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2999,(R Z6718 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z594 74),Z4039,Z7537,(R u74 Z594 74)⟩,⟨Z1505,Z5197,Z1505,Z1505⟩,⟨(R u48 Z2261 48),(R Z6092 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3193,Z6854,Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4764,(R Z7690 u34 34),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z5397,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),Z6374,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3390,(R Z6966 u70 70),Z3390,Z3390⟩⟩,⟨⟨(R u21 Z1160 21),Z4931,Z7776,(R u21 Z1160 21)⟩,⟨Z1944,Z5586,Z1944,Z1944⟩,⟨Z2749,(R (R Z6537 u34 34) u101 101),Z2749,Z2749⟩,⟨Z3569,(R Z7086 u71 71),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z354,Z3828,(R Z7356 u34 34),Z354⟩,⟨Z1390,Z5055,Z1390,Z1390⟩,⟨(R u74 Z2180 74),(R Z5883 u71 71),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3050 u115 115),(R Z6742 u71 71),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4303,Z7553,(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1547 96),Z5268,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2318 u13 13),(R (R Z6130 u34 34) u71 71),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3235,Z6873,Z3235,Z3235⟩⟩,⟨⟨Z1017,Z4785,(R Z7709 u101 101),Z1017⟩,⟨(R u114 Z1752 114),Z5430,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u112 Z2473 112),Z6398,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3451,(R (R Z6994 u34 34) u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u32 Z1206 32),Z4947,(R Z7800 u101 101),(R u32 Z1206 32)⟩,⟨Z1989,Z5671,Z1989,Z1989⟩,⟨Z2796,(R Z6568 u34 34),Z2796,Z2796⟩,⟨Z3644,(R Z7103 u71 71),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3860,Z7494,(R u74 Z501 74)⟩,⟨Z1411,Z5089,Z1411,Z1411⟩,⟨Z2210,(R Z5997 u101 101),Z2210,Z2210⟩,⟨Z3092,(R Z6798 u101 101),Z3092,Z3092⟩⟩,⟨⟨Z777,Z4579,(R Z7588 u34 34),Z777⟩,⟨(R u32 Z1578 32),Z5337,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z6250,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6899 u70 70) u71 71),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1041,Z4841,(R (R Z7741 u34 34) u101 101),Z1041⟩,⟨Z1826,Z5466,Z1826,Z1826⟩,⟨(R u114 (R u113 Z2550 113) 114),Z6427,(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3495,(R (R Z7010 u70 70) u101 101),Z3495,Z3495⟩⟩,⟨⟨(R u96 Z1247 96),Z4971,Z7824,(R u96 Z1247 96)⟩,⟨(R Z2028 u71 71),Z5751,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2841,(R Z6604 u101 101),Z2841,Z2841⟩,⟨Z3670,(R (R Z7134 u34 34) u71 71),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3684,(R Z7140 u71 71),(R u1 Z38 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4976,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5764,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2864,(R Z6620 u101 101),Z2864,Z2864⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3868,Z7499,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5101,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2223,Z6012,Z2223,Z2223⟩,⟨Z3104,Z6803,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4643,(R Z7593 u34 34),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1599 96),Z5346,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),(R Z6264 u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,(R (R Z6922 u34 34) u70 70),Z3320,Z3320⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4870,(R (R Z7746 u34 34) u101 101),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1844 u34 34),Z5473,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u114 (R u113 Z2555 113) 114),Z6432,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3503,(R Z7016 u70 70),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z187,Z3741,(R Z7159 u71 71),Z187⟩,⟨Z1338,Z5001,Z1338,Z1338⟩,⟨(R u112 Z2076 112),Z5812,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6680,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3886,(R Z7526 u34 34),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z5154,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2241,(R Z6066 u70 70),Z2241,Z2241⟩,⟨(R Z3155 u117 117),(R Z6839 u34 34),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4751,Z7612,(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1636 32),Z5375,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),(R Z6363 u34 34),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,(R Z6954 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4920,(R Z7763 u34 34),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1869,Z5529,Z1869,Z1869⟩,⟨(R u114 Z2667 114),Z6509,(R u114 Z2667 114),(R u114 Z2667 114)⟩,⟨Z3533,(R Z7034 u70 70),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3794,(R Z7322 u34 34),(R Z270 u5 5)⟩,⟨Z1372,Z5031,Z1372,Z1372⟩,⟨(R (R Z2158 u10 10) u34 34),Z5862,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6724 u70 70),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R u69 Z646 69) 77),Z4123,(R Z7542 u101 101),(R u77 (R u69 Z646 69) 77)⟩,⟨(R u32 Z1520 32),Z5209,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R Z6106 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3206,(R Z6861 u101 101),Z3206,Z3206⟩⟩,⟨⟨Z993,Z4770,(R Z7696 u34 34),Z993⟩,⟨(R u96 Z1653 96),Z5410,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2459 48),Z6380,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3424,(R (R Z6982 u34 34) u70 70),Z3424,Z3424⟩⟩,⟨⟨Z1167,Z4936,Z7784,Z1167⟩,⟨(R Z1971 u101 101),Z5612,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6546 u34 34),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3593,(R Z7091 u71 71),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z377,Z3842,(R Z7362 u101 101),Z377⟩,⟨Z1400,Z5063,Z1400,Z1400⟩,⟨Z2192,(R Z5956 u70 70),Z2192,Z2192⟩,⟨Z3056,Z6768,Z3056,Z3056⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4375,Z7559,(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1558 96),Z5274,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,(R Z6145 u71 71),Z2333,Z2333⟩,⟨Z3258,(R (R Z6887 u70 70) u71 71),Z3258,Z3258⟩⟩,⟨⟨Z1023,Z4804,Z7718,Z1023⟩,⟨(R Z1787 u3 3),Z5435,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2478 112),(R Z6409 u34 34),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3458,(R (R Z6999 u34 34) u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u32 Z1219 32),Z4952,(R Z7805 u101 101),(R u32 Z1219 32)⟩,⟨Z1995,Z5707,Z1995,Z1995⟩,⟨(R (R Z2810 u51 51) u53 53),Z6577,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3652,(R Z7119 u71 71),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3703,(R Z7144 u71 71),Z152⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z4981,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2047 48),Z5779,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2876,Z6630,Z2876,Z2876⟩⟩,⟨⟨Z519,Z3873,(R Z7514 u101 101),Z519⟩,⟨(R u32 Z1426 32),Z5109,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2228,(R (R Z6030 u70 70) u71 71),Z2228,Z2228⟩,⟨Z3115,Z6809,Z3115,Z3115⟩⟩,⟨⟨Z883,Z4703,(R Z7597 u101 101),Z883⟩,⟨(R u96 Z1603 96),Z5356,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6284,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,(R Z6927 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u21 Z1099 21),Z4904,(R Z7750 u34 34),(R u21 Z1099 21)⟩,⟨Z1848,Z5480,Z1848,Z1848⟩,⟨(R u114 Z2574 114),Z6437,(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3512,(R Z7020 u70 70),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3760,(R Z7169 u71 71),(R (R Z191 u66 66) u67 67)⟩,⟨Z1342,Z5012,Z1342,Z1342⟩,⟨(R (R Z2107 u9 9) u57 57),Z5816,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2985,Z6692,Z2985,Z2985⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3987,(R Z7530 u34 34),(R (R Z564 u67 67) u73 73)⟩,⟨(R u21 Z1477 21),Z5164,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2248 48),(R Z6074 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3163,(R Z6843 u34 34),Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4757,Z7618,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1640 32),Z5381,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2428 112),Z6367,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,(R Z6958 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4924,(R Z7769 u101 101),(R (R Z1146 u70 70) u85 85)⟩,⟨(R (R Z1894 u5 5) u53 53),Z5543,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨Z2671,Z6516,Z2671,Z2671⟩,⟨Z3555,(R (R Z7058 u34 34) u71 71),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z309,Z3810,Z7327,Z309⟩,⟨Z1376,Z5035,Z1376,Z1376⟩,⟨Z2167,Z5866,Z2167,Z2167⟩,⟨Z3031,(R Z6728 u70 70),Z3031,Z3031⟩⟩,⟨⟨(R u77 (R u69 Z653 69) 77),Z4239,Z7546,(R u77 (R u69 Z653 69) 77)⟩,⟨(R u32 Z1530 32),Z5218,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),(R Z6116 u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,Z6866,Z3211,Z3211⟩⟩,⟨⟨Z1004,Z4774,Z7702,Z1004⟩,⟨(R u96 Z1657 96),Z5414,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2463 48),Z6387,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3430,(R Z6986 u70 70),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z4940,Z7791,(R (R Z1195 u71 71) u85 85)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5649,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2776,(R Z6553 u34 34),Z2776,Z2776⟩,⟨Z3614,(R Z7096 u71 71),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3852,(R Z7375 u101 101),(R (R Z400 u70 70) u71 71)⟩,⟨Z1404,Z5069,Z1404,Z1404⟩,⟨Z2202,Z5968,Z2202,Z2202⟩,⟨Z3067,Z6774,Z3067,Z3067⟩⟩,⟨⟨Z742,Z4463,(R Z7578 u34 34),Z742⟩,⟨Z1570,Z5314,Z1570,Z1570⟩,⟨Z2348,(R Z6160 u71 71),Z2348,Z2348⟩,⟨Z3264,(R (R Z6892 u70 70) u71 71),Z3264,Z3264⟩⟩,⟨⟨Z1031,Z4809,(R Z7734 u34 34),Z1031⟩,⟨Z1796,Z5439,Z1796,Z1796⟩,⟨(R u112 Z2482 112),Z6415,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3464,(R Z7003 u70 70),Z3464,Z3464⟩⟩,⟨⟨(R u96 Z1235 96),Z4958,(R Z7813 u101 101),(R u96 Z1235 96)⟩,⟨Z2002,Z5714,Z2002,Z2002⟩,⟨Z2833,Z6585,Z2833,Z2833⟩,⟨Z3658,(R Z7123 u71 71),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3708,(R (R Z7149 u71 71) u101 101),Z159⟩,⟨Z1309,Z4992,Z1309,Z1309⟩,⟨(R u112 Z2061 112),Z5788,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2892,Z6644,Z2892,Z2892⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3878,Z7518,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5128,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,(R Z6046 u70 70),Z2232,Z2232⟩,⟨(R (R Z3130 u53 53) u57 57),Z6814,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z900,Z4723,Z7602,Z900⟩,⟨(R u96 Z1607 96),Z5362,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),Z6349,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,(R Z6931 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u21 Z1104 21),Z4910,(R Z7754 u34 34),(R u21 Z1104 21)⟩,⟨Z1853,Z5499,Z1853,Z1853⟩,⟨Z2647,Z6444,Z2647,Z2647⟩,⟨Z3519,(R Z7024 u70 70),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z260,Z3764,Z7311,Z260⟩,⟨(R u74 Z1352 74),Z5016,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5832,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u114 Z2990 114),Z6712,(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨Z590,Z4019,Z7534,Z590⟩,⟨Z1499,Z5194,Z1499,Z1499⟩,⟨(R u48 Z2255 48),(R Z6085 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3190,(R Z6847 u34 34),Z3190,Z3190⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4761,Z7627,(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1645 96),Z5390,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R Z6371 u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3385,(R (R Z6963 u70 70) u101 101),Z3385,Z3385⟩⟩,⟨⟨(R u21 Z1151 21),Z4928,(R Z7773 u101 101),(R u21 Z1151 21)⟩,⟨Z1927,Z5549,Z1927,Z1927⟩,⟨(R Z2679 u115 115),(R Z6533 u34 34),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3563,(R Z7082 u71 71),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3823,(R Z7353 u34 34),(R (R Z323 u3 3) u5 5)⟩,⟨Z1381,Z5046,Z1381,Z1381⟩,⟨(R u74 Z2171 74),Z5870,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z6735 u71 71),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u77 (R u69 Z664 69) 77),Z4275,Z7550,(R u77 (R u69 Z664 69) 77)⟩,⟨(R u32 Z1534 32),Z5250,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2300,(R Z6120 u71 71),Z2300,Z2300⟩,⟨Z3229,Z6870,Z3229,Z3229⟩⟩,⟨⟨Z1014,Z4780,(R Z7706 u101 101),Z1014⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2469 48),Z6391,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3436,(R Z6991 u70 70),Z3436,Z3436⟩⟩,⟨⟨(R Z1199 u71 71),Z4944,(R Z7797 u101 101),(R Z1199 u71 71)⟩,⟨Z1980,Z5666,Z1980,Z1980⟩,⟨(R Z2784 u117 117),(R Z6560 u34 34),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3618,(R Z7100 u71 71),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3857,(R Z7491 u34 34),(R Z405 u70 70)⟩,⟨Z1408,Z5080,Z1408,Z1408⟩,⟨Z2206,Z5986,Z2206,Z2206⟩,⟨Z3078,Z6793,Z3078,Z3078⟩⟩,⟨⟨Z749,Z4511,Z7583,Z749⟩,⟨(R u32 Z1575 32),Z5327,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6237,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6896 u70 70) u71 71),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1038,Z4816,(R Z7738 u34 34),Z1038⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5454,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2487 112),Z6424,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3489,(R Z7007 u70 70),Z3489,Z3489⟩⟩,⟨⟨(R u96 Z1242 96),Z4968,Z7819,(R u96 Z1242 96)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5748,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R Z2838 u115 115),(R Z6601 u101 101),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3665,(R (R Z7131 u34 34) u71 71),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z3719,(R Z7153 u71 71),(R Z164 u3 3)⟩,⟨(R Z1330 u10 10),Z4996,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2070 112),Z5798,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,Z6664,Z2962,Z2962⟩⟩,⟨⟨Z544,Z3882,(R Z7522 u34 34),Z544⟩,⟨(R u96 Z1451 96),Z5142,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,(R (R Z6061 u34 34) u70 70),Z2237,Z2237⟩,⟨Z3147,(R Z6831 u101 101),Z3147,Z3147⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4735,(R Z7606 u101 101),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z5368,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),Z6358,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R Z6950 u70 70),Z3335,Z3335⟩⟩,⟨⟨Z1115,Z4915,(R Z7759 u34 34),Z1115⟩,⟨Z1859,Z5506,Z1859,Z1859⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6496 u34 34),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3525,(R Z7029 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z264,Z3771,Z7315,Z264⟩,⟨Z1363,Z5020,Z1363,Z1363⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5849,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3005,(R Z6720 u70 70),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z595 74),Z4043,Z7538,(R u74 Z595 74)⟩,⟨(R u77 Z1508 77),Z5198,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2269 112),(R Z6096 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3194,Z6855,Z3194,Z3194⟩⟩,⟨⟨Z989,Z4765,(R Z7691 u34 34),Z989⟩,⟨(R u96 Z1649 96),Z5399,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),Z6375,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3394,(R Z6967 u70 70),Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1161 21),Z4932,Z7777,(R u21 Z1161 21)⟩,⟨(R Z1945 u34 34),Z5588,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2750,(R (R Z6538 u34 34) u101 101),Z2750,Z2750⟩,⟨Z3572,(R (R Z7087 u71 71) u101 101),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z356,Z3829,(R Z7357 u34 34),Z356⟩,⟨Z1394,Z5056,Z1394,Z1394⟩,⟨(R u74 Z2181 74),Z5930,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6745 u71 71),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4307,Z7554,(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1548 96),Z5269,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2319 u13 13),(R Z6133 u71 71),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3236,Z6876,Z3236,Z3236⟩⟩,⟨⟨Z1018,Z4799,(R Z7710 u101 101),Z1018⟩,⟨(R u114 Z1755 114),Z5431,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u112 Z2474 112),Z6400,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3452,(R (R Z6995 u34 34) u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u32 Z1210 32),Z4948,(R Z7801 u101 101),(R u32 Z1210 32)⟩,⟨Z1990,Z5679,Z1990,Z1990⟩,⟨Z2797,(R Z6569 u101 101),Z2797,Z2797⟩,⟨Z3645,(R Z7104 u71 71),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u74 Z504 74),Z3861,Z7495,(R u74 Z504 74)⟩,⟨Z1412,Z5092,Z1412,Z1412⟩,⟨Z2214,(R Z5998 u101 101),Z2214,Z2214⟩,⟨Z3099,Z6799,Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4583,(R (R Z7589 u34 34) u101 101),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1579 32),Z5340,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),Z6252,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6900 u70 70) u71 71),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u21 Z1044 21),Z4848,(R (R Z7742 u34 34) u101 101),(R u21 Z1044 21)⟩,⟨Z1828,Z5467,Z1828,Z1828⟩,⟨(R u114 (R u113 Z2551 113) 114),Z6428,(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,⟨Z3496,(R (R Z7011 u70 70) u101 101),Z3496,Z3496⟩⟩,⟨⟨Z1254,Z4972,Z7827,Z1254⟩,⟨(R (R Z2029 u71 71) u101 101),Z5752,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2843,(R Z6606 u101 101),Z2843,Z2843⟩,⟨Z3672,(R (R Z7135 u34 34) u71 71),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36771 ok36771)
