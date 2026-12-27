import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s37639 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293455) (lf 9224317875248083648534) (lf 90117)) (node (lf 128104984289445) (lf 1135024762163740739) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249052440094493458444) (lf 9371765736944066543656) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621361844068098088) (lf 11007172644) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 94568470151309) (lf 3350935) (lf 11140956198) (lf 94568470151309)) (node (lf 11879686289) (lf 6346391613663047041048) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 9298239971626505338924) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 141302814310504) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671562903) (lf 3244397) (lf 10671562903) (lf 10671562903)) (node (lf 3825655849) (lf 9298059816646293913624) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 8855365006862502707272) (lf 1794139) (lf 1794139)) (node (lf 136905775308983) (lf 8781596009781667708936) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122608365592731) (lf 927825091357073432) (lf 122608365592731) (lf 122608365592731)) (node (lf 516153) (lf 8043537107742221467678) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 1157509776025010188) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345000124) (lf 9224065669270903930894) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13745036271621) (lf 3375389) (lf 801725403315453978) (lf 13745036271621)) (node (lf 3020201997) (lf 6715317483540607893520) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929465358) (lf 9150548923247225389096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063144) (lf 11141390374) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13892722831) (lf 3244363) (lf 7748542335944778924082) (lf 13892722831)) (node (lf 64325255864371) (lf 6641584554839210524696) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482325) (lf 9150485876150976970798) (lf 16443482325) (lf 16443482325)) (node (lf 16846348531) (lf 1126034058066739316) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330573028833030774792) (lf 3178869) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 9372026936926361485336) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139035) (lf 9298276018015710412876) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440295481) (lf 7453160222693544607756) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351717) (lf 900806791725080606) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 9371729702649489375262) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 747686058359308302) (lf 761945) (lf 761945)) (node (lf 140204578824383) (lf 111060204470286) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13490266249) (lf 3309861) (lf 9224470999834437779482) (lf 13490266249)) (node (lf 3288719375) (lf 7379472327789397770256) (lf 3288719375) (lf 3288719375)) (node (lf 5436465225) (lf 7600869300864496861228) (lf 5436465225) (lf 5436465225)) (node (lf 1639378441399271468) (lf 1157540564901183538) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 44531361882121) (lf 3342675) (lf 135253487173706) (lf 44531361882121)) (node (lf 134702859460773) (lf 7895981166252251250712) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068499) (lf 9372026949020989390894) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104933028083) (lf 9224011622776840503304) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 119857371906203) (lf 3187075) (lf 119857371906203) (lf 119857371906203)) (node (lf 499757) (lf 9297870667660967264284) (lf 499757) (lf 499757)) (node (lf 9224371956382669815962) (lf 9298276023513268551766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523849851) (lf 9224110704167666089996) (lf 8523849851) (lf 8523849851))) (node (node (lf 1368103) (lf 1134999473396146216) (lf 1368103) (lf 1368103)) (node (lf 15302557896) (lf 9371864810638310735902) (lf 15302557896) (lf 15302557896)) (node (lf 2105561) (lf 1157516373765963798) (lf 2105561) (lf 2105561)) (node (lf 2105585) (lf 9224317870850037137422) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1155085) (lf 3440941) (lf 7748542328248197529636) (lf 1155085)) (node (lf 1071953480082833550) (lf 9150485859658302554128) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948553) (lf 7600977387255553949740) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485263) (lf 15973228654) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295670937) (lf 3440993) (lf 134156391448686) (lf 14295670937)) (node (lf 101717107957927) (lf 7379517368183718068248) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 8855337975369133785142) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040562678857908) (lf 97865662087176) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8117414157133615939724) (lf 3506559) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 8043600157037493141532) (lf 516151) (lf 516151)) (node (lf 14832804045) (lf 1157503178686709768) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 909804097791148044) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174565) (lf 1135006070465912884) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175256454401242972170) (lf 7600842277067709333544) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2007269) (lf 1157515274522755098) (lf 2007269) (lf 2007269)) (node (lf 3482023) (lf 97866601611286) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 872488965) (lf 3457297) (lf 7748371185964799000602) (lf 872488965)) (node (lf 8560118009301034123428) (lf 1117024657037197379) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832738507) (lf 7896107275837910876200) (lf 14832738507) (lf 14832738507)) (node (lf 132506789404873) (lf 1157540563961659428) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828892453732493) (lf 3473729) (lf 137450094542886) (lf 918828892453732493)) (node (lf 16174686353) (lf 7379409281792660979736) (lf 16174686353) (lf 16174686353)) (node (lf 1531287651155091538) (lf 7379517380278345973806) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 111225898279994892218925104) (lf 1126027460996972648) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429659287) (lf 3211631) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 7822347312344609701912) (lf 3825639449) (lf 3825639449)) (node (lf 50033349713947) (lf 8855401035659521736776) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310323383) (lf 9224416946743304585224) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8191210140627843104918) (lf 783712101566103580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1056825) (lf 6641602572536254922782) (lf 1056825) (lf 1056825)) (node (lf 14967070879) (lf 801729253753634828) (lf 14967070879) (lf 14967070879)) (node (lf 69827243729007) (lf 8781388847497343172622) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 22541666230281) (lf 3490077) (lf 115459056353306) (lf 22541666230281)) (node (lf 59926403915789) (lf 6346391609265000529936) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 9372080988917983051816) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150666052578913616040) (lf 1157552658723962918) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11745353871) (lf 3375437) (lf 9224281861844227407922) (lf 11745353871)) (node (lf 11363716799950966136882) (lf 7600815246673852039192) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426915254355) (lf 9371864819434403758126) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315699) (lf 5239505895649074839560) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563877001) (lf 3211639) (lf 14563877001) (lf 14563877001)) (node (lf 4094058523) (lf 6346391615862070296604) (lf 4094058523) (lf 4094058523)) (node (lf 138003676356811) (lf 9371909873022863589454) (lf 138003676356811) (lf 138003676356811)) (node (lf 113643749955257345633878072) (lf 84671790792716) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1315079681447624741) (lf 981871586225709086) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105521) (lf 8043600158137004769310) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 17248141326) (lf 729121) (lf 729121)) (node (lf 9445881521099734106334) (lf 130851414065166) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110512261243017) (lf 3227943) (lf 7453286336677250744356) (lf 110512261243017)) (node (lf 7449468967) (lf 8855211853688846254096) (lf 7449468967) (lf 7449468967)) (node (lf 7583965261) (lf 8855247897879028072492) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 1157555958064201778) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907429036952849055752) (lf 3490133) (lf 130855977467986) (lf 82209907429036952849055752)) (node (lf 31339772796951) (lf 7527055291976643887128) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568621101266) (lf 9371765743541136310324) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139104933028053) (lf 6567734519353361776648) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 8043537106642709839900) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 9372026973210245202010) (lf 8389369947) (lf 8389369947)) (node (lf 140204713140467) (lf 97865930522636) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 161631296618535) (lf 927836086473351212) (lf 161631296618535) (lf 161631296618535)) (node (lf 1477229061658451976) (lf 9150548917749667250206) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 9445732885817342951584) (lf 17248206870) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3219847) (lf 1107963581578444814) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42333143965709) (lf 3162419) (lf 9224317882944665042980) (lf 42333143965709)) (node (lf 3288719377) (lf 7896134284241535614992) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 8043708252224643252268) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773452463) (lf 17248993398) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14228553880) (lf 3539297) (lf 137455329034356) (lf 14228553880)) (node (lf 100617327796375) (lf 7896026202248525037592) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 7896134305132256542774) (lf 8120901657) (lf 8120901657)) (node (lf 66528440148023) (lf 111059801817096) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 34636696870927) (lf 711647910458277904) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309039) (lf 9371864809538799108124) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 10805641224) (lf 14832738461) (lf 14832738461)) (node (lf 68727329366109) (lf 9076743917160580661260) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31338833174537) (lf 1117002666804314179) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314784459) (lf 7379508369780556333096) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577798375) (lf 17248239642) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 801723204292198422) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1171593) (lf 3326231) (lf 9076536759274302636058) (lf 1171593)) (node (lf 8560118009301034107016) (lf 1144050653250650179) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14832738445) (lf 9371846801737359360040) (lf 14832738445) (lf 14832738445)) (node (lf 132506789388457) (lf 141298250907684) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43433863553039) (lf 3375433) (lf 111062620389426) (lf 43433863553039)) (node (lf 133602945179827) (lf 7895918115857467949080) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832804051) (lf 9150404811357684154414) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731804336) (lf 141303753916524) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 118209782210711) (lf 3342703) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639513) (lf 9150512885654113337368) (lf 8120639513) (lf 8120639513)) (node (lf 104575551798932480008470554) (lf 9372062992111659581512) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9372063017957968363702) (lf 78074720927756) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 270367) (lf 981870486714081308) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 7895981169550786134046) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 1157540562351046668) (lf 17114587343) (lf 17114587343)) (node (lf 69826975227967) (lf 97866064740366) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 9740061028098951421956) (lf 3440927) (lf 134150754304026) (lf 9740061028098951421956)) (node (lf 846773498580074636) (lf 7895918111459421437968) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1071978771065200842) (lf 7600842279266732589100) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 137454927306954) (lf 1071947979437228070) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 927837191354318991) (lf 3359055) (lf 9076743938051301589042) (lf 927837191354318991)) (node (lf 103915996995749) (lf 8855193843688383250456) (lf 103915996995749) (lf 103915996995749)) (node (lf 65426781003799) (lf 9371873826633658515502) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727597867093) (lf 6567680476157833232392) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 3342711) (lf 50029859676187) (lf 50029859676187)) (node (lf 516123) (lf 7379409283991684235292) (lf 516123) (lf 516123)) (node (lf 120410684874907) (lf 9372026966613175435342) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238745) (lf 6567779557548658819084) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413531813) (lf 1144001175226966046) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 7600959365160463040542) (lf 680003) (lf 680003)) (node (lf 1827025) (lf 1157552657113350158) (lf 1827025) (lf 1827025)) (node (lf 2105473) (lf 8560199055398266290190) (lf 2105473) (lf 2105473)))) (node (node (node (lf 106507) (lf 3424553) (lf 111061680865316) (lf 106507)) (node (lf 61026049777679) (lf 7527055287578597376016) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965201) (lf 7896026213243641315372) (lf 7583965201) (lf 7583965201)) (node (lf 1648379043718479918) (lf 13557309514) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 114908697043081) (lf 3539287) (lf 15570141288) (lf 114908697043081)) (node (lf 34638307680279) (lf 8043564126041450856472) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568621101206) (lf 9298077846437966217268) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139104664461525) (lf 9002704737087451774984) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736280076) (lf 3473789) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 6715398554930970476572) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 9372063014101892137072) (lf 6241820701) (lf 6241820701)) (node (lf 139105067163867) (lf 111060070252556) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 11745435815) (lf 1116987273641484332) (lf 11745435815) (lf 11745435815)) (node (lf 14027399305) (lf 9371927861033094037534) (lf 14027399305) (lf 14027399305)) (node (lf 1990885) (lf 88520753250326) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 84672461881366) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217805837) (lf 3326259) (lf 9224480012531250675748) (lf 42334217805837)) (node (lf 3288670225) (lf 6198808653873847435288) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846519874) (lf 8855401020266358947884) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 8855513644349823500462) (lf 1157552661139882058) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238650343447) (lf 3260771) (lf 1044946171472969802) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 9371765728147973521432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384921) (lf 8855401025763917086774) (lf 14564384921) (lf 14564384921)) (node (lf 1684412239320891446) (lf 130851011411976) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52231030431767) (lf 918813493921603600) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341855) (lf 9150566931048665137180) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 1157552656710696968) (lf 6376087631) (lf 6376087631)) (node (lf 114852675792889672121417788) (lf 82472901722126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 89464347826477860678565896) (lf 1135019264605519939) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128656686547147) (lf 8043591156435308150824) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577781927) (lf 1157555956453589018) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 10067214358) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1368207) (lf 3490073) (lf 8781397861293667696666) (lf 1368207)) (node (lf 163830319906826) (lf 6715299469142098378768) (lf 163830319906826) (lf 163830319906826)) (node (lf 61029271330891) (lf 9150512894450206359592) (lf 61029271330891) (lf 61029271330891)) (node (lf 136905372803241) (lf 1125990077601628196) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593105863934074890) (lf 3490121) (lf 130853829984306) (lf 9961593105863934074890)) (node (lf 16241819827) (lf 9297870665461944008728) (lf 16241819827) (lf 16241819827)) (node (lf 16443416787) (lf 7822320302841473335342) (lf 16443416787) (lf 16443416787)) (node (lf 16577896691) (lf 1157560360137310318) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346057) (lf 3457393) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622839) (lf 8043744270026546003992) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 9371900864724097204300) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372058511608756486326) (lf 9002650696090946486284) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1319071) (lf 756691603313459230) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 7600842271570151194654) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 1157559254048997388) (lf 778333) (lf 778333)) (node (lf 115457138711701987074490430) (lf 801718806245687310) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11342585993) (lf 3178789) (lf 1044919783193903130) (lf 11342585993)) (node (lf 103365704188044) (lf 9150341744470226436112) (lf 103365704188044) (lf 103365704188044)) (node (lf 1071978771065200782) (lf 9371729710346070769708) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 68726792233005) (lf 1157560355305472038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898509) (lf 3195219) (lf 127556905664586) (lf 44531361898509)) (node (lf 16443154611) (lf 6420241640352802766872) (lf 16443154611) (lf 16443154611)) (node (lf 12618104422856315822102) (lf 9298140893534214635566) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1675407239156768852) (lf 8559928836122088685576) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 6107127819) (lf 3449251) (lf 6107127819) (lf 6107127819)) (node (lf 1007643) (lf 7895918118056491204636) (lf 1007643) (lf 1007643)) (node (lf 8191345281055680184474) (lf 9372081013107238862932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302006923448) (lf 8560027917512914272268) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1026919682631073957) (lf 918826688061136936) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15369674957) (lf 9150485867354883948574) (lf 15369674957) (lf 15369674957)) (node (lf 1810641) (lf 1157560353694859278) (lf 1810641) (lf 1810641)) (node (lf 1056881) (lf 8560235084195285319694) (lf 1056881) (lf 1056881)))) (node (node (node (lf 5033287691) (lf 3195179) (lf 130852890460196) (lf 5033287691)) (node (lf 131404458746023) (lf 7527091316375616405520) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448465) (lf 7896107278036934131756) (lf 14027448465) (lf 14027448465)) (node (lf 132507192090799) (lf 14093918290) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7674638256168252850312) (lf 3490139) (lf 15972810860) (lf 7674638256168252850312)) (node (lf 65425170161703) (lf 6715425574329711493144) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401673) (lf 9372026952319524274228) (lf 5973401673) (lf 5973401673)) (node (lf 9298276040563618513076) (lf 91268592222216) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (node (lf 12684992669) (lf 7895990175650529263644) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 141302814277665) (lf 14832853205) (lf 14832853205)) (node (lf 1144052860663513306) (lf 130851279847436) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 15503532199) (lf 981880382318731310) (lf 15503532199) (lf 15503532199)) (node (lf 1044953874766045320) (lf 9150359772062875484200) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 133056612319460) (lf 1157560354231730198) (lf 133056612319460) (lf 133056612319460)) (node (lf 3350935) (lf 738672809508896790) (lf 3350935) (lf 3350935)))) (node (node (node (lf 95118293082253) (lf 3359031) (lf 9076599816266155704358) (lf 95118293082253)) (node (lf 11879702697) (lf 7600761203478323494936) (lf 11879702697) (lf 11879702697)) (node (lf 119861130461395) (lf 8855419034664868462636) (lf 119861130461395) (lf 119861130461395)) (node (lf 1974385) (lf 141301337915474) (lf 1974385) (lf 1974385))) (node (node (lf 1252030385236410391) (lf 3211625) (lf 9224416987425234813010) (lf 1252030385236410391)) (node (lf 9076653869361651826838) (lf 7896107267041817853976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 9372026953419035902006) (lf 16711885001) (lf 16711885001)) (node (lf 140204444672231) (lf 8560199052099731406856) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 87421577519247) (lf 1134986279256612880) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 6641584558137745408030) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 1125988426656464904) (lf 8523604055) (lf 8523604055)) (node (lf 139105067049149) (lf 6567734522651896659982) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 128104447402149) (lf 1135023662652096579) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162635) (lf 7896026211044618059816) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642281) (lf 1157516374705487908) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 137449020801046) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 6567779565245240213530) (lf 548869)) (node (lf 128105521160357) (lf 1080983764853276739) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802504204) (lf 7527172394363048755240) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1621357445551554600) (lf 11006910500) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 112160656195725) (lf 3375425) (lf 130853024677926) (lf 112160656195725)) (node (lf 16174686381) (lf 6420178589958019465240) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045651) (lf 9372026947921477763116) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129722695729) (lf 1157555961688080488) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985504407) (lf 3260781) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 9371846792941266337816) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278219) (lf 9150512912042392404040) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204310421719) (lf 9224317867551502254088) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 122608365592719) (lf 1134990677303123992) (lf 122608365592719) (lf 122608365592719)) (node (lf 516145) (lf 9150341752166807830558) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 738678858970333196) (lf 14967070935) (lf 14967070935)) (node (lf 1153060609606779068) (lf 90169483231246) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 22541129293829) (lf 3391773) (lf 9002812833374113513498) (lf 22541129293829)) (node (lf 7315234853) (lf 7600761199080276983824) (lf 7315234853) (lf 7315234853)) (node (lf 12322920488879407095822) (lf 9298239969427482083368) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 8855486620552901755048) (lf 11141128230) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96217938927759) (lf 3260747) (lf 8560199075189475590194) (lf 96217938927759)) (node (lf 64324987412517) (lf 6715371531134182948888) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810645) (lf 9298059828740921819182) (lf 1810645) (lf 1810645)) (node (lf 16577880275) (lf 1157562559563251828) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893321) (lf 3277173) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 9372062965723380514840) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066955) (lf 9372062994310682837068) (lf 122610245066955) (lf 122610245066955)) (node (lf 113643749955258445950943320) (lf 6051225687487578062860) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 29140078370853) (lf 927828389891956766) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515681) (lf 7379508364282998194206) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 1157516373229092878) (lf 761937) (lf 761937)) (node (lf 140204310388927) (lf 115458251046926) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 92919001391241) (lf 3326245) (lf 91270471270436) (lf 92919001391241)) (node (lf 7449485359) (lf 7600833256674315042832) (lf 7449485359) (lf 7449485359)) (node (lf 7583965263) (lf 7822230229749414133804) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 1044932980890206258) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 3375445) (lf 137452510462026) (lf 44533509398537)) (node (lf 16443154597) (lf 6641611576436974796824) (lf 16443154597) (lf 16443154597)) (node (lf 122609976631447) (lf 9372062977818008420398) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641320629) (lf 82472499068936) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 119857371906203) (lf 3219847) (lf 119857371906203) (lf 119857371906203)) (node (lf 499741) (lf 9371657643955939688476) (lf 499741) (lf 499741)) (node (lf 1810525) (lf 9372081014206750490710) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 6567788564747913576460) (lf 8389615707) (lf 8389615707))) (node (node (lf 30239724216359) (lf 783720897659125804) (lf 30239724216359) (lf 30239724216359)) (node (lf 15302557900) (lf 8043708244528061857822) (lf 15302557900) (lf 15302557900)) (node (lf 1777825) (lf 1157522970835828758) (lf 1777825) (lf 1777825)) (node (lf 3162371) (lf 8781695092272004923406) (lf 3162371) (lf 3162371)))) (node (node (node (lf 15944059559941) (lf 3457325) (lf 9224281854147646013476) (lf 15944059559941)) (node (lf 1071961176731410574) (lf 7600977371862391160848) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027399313) (lf 8043699245025388494892) (lf 14027399313) (lf 14027399313)) (node (lf 140203773485231) (lf 17248927854) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295670941) (lf 3473761) (lf 135255903092846) (lf 14295670941)) (node (lf 135802102669479) (lf 7527091320773662916632) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 9150485880549023481910) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 7453286321284087955464) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (node (lf 516143) (lf 9371765730346996776988) (lf 516143) (lf 516143)) (node (lf 16980353237) (lf 747686057956655112) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084845) (lf 9002920912068589207564) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 22542605918217) (lf 1116992771199623222) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 8855220874082240544808) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443547813) (lf 1157522971104264218) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 7453286328980669349910) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 2483101701) (lf 3490065) (lf 8560027925209495666714) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 1135039055815114819) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980237) (lf 8043681228427855724584) (lf 13758980237) (lf 13758980237)) (node (lf 136904835915977) (lf 1044925280483049505) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3506497) (lf 8781596026274342125606) (lf 1171471)) (node (lf 1466419) (lf 7526983234382605828120) (lf 1466419) (lf 1466419)) (node (lf 1531287651155116117) (lf 7527091332868290822190) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 132507192074417) (lf 1157562558757945448) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782161559) (lf 3244399) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639541) (lf 7896134288639582126104) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694811) (lf 9150548940839411433544) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204310192311) (lf 5682236762817187397644) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140627843104910) (lf 819740898585133084) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1056817) (lf 6715389548831227346974) (lf 1056817) (lf 1056817)) (node (lf 14967038159) (lf 1157522970164740108) (lf 14967038159) (lf 14967038159)) (node (lf 69827243663455) (lf 9224110705267177717774) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 40133852274697) (lf 3522845) (lf 127553684439066) (lf 40133852274697)) (node (lf 90673421238059478307602444) (lf 6420178585559972954128) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131406606491851) (lf 6641611587432091074604) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846282987) (lf 141298385125414) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892837519) (lf 3391821) (lf 8560235103986494619698) (lf 13892837519)) (node (lf 11363716799950966136868) (lf 7822176175558769311768) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48934106587159) (lf 8855364992568851546158) (lf 48934106587159) (lf 48934106587159)) (node (lf 16309182643) (lf 76974940848136) (lf 16309182643) (lf 16309182643))) (node (node (lf 7969822190145161576584) (lf 3228023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 499739) (lf 6420178592157042720796) (lf 499739) (lf 499739)) (node (lf 122610245001371) (lf 9371927887421373104206) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775554793) (lf 7748326142271943819276) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315075283132653572) (lf 1080950779504255006) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 2105505) (lf 9150404802561591132190) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 945833992576573454) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 9445881521099733975230) (lf 134149948997646) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 900812294652559497) (lf 3260711) (lf 7748434241857140441124) (lf 900812294652559497)) (node (lf 4228243471) (lf 9150359758868735950864) (lf 4228243471) (lf 4228243471)) (node (lf 5436448785) (lf 9150395803058917769260) (lf 5436448785) (lf 5436448785)) (node (lf 69826438094895) (lf 1157559256599134258) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79724190736521) (lf 3539285) (lf 134154512400466) (lf 79724190736521)) (node (lf 65424767508531) (lf 7600842268271616311320) (lf 65424767508531) (lf 65424767508531)) (node (lf 999917878962176150) (lf 7822320306140008218676) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139104933028021) (lf 84671522357256) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478020867438799962124) (lf 3391869) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8389107765) (lf 6641602571436743295004) (lf 8389107765) (lf 8389107765)) (node (lf 6241869853) (lf 9298276025712291807322) (lf 6241869853) (lf 6241869853)) (node (lf 140204713140459) (lf 7453286323483111211020) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 161631833489447) (lf 963864884029186092) (lf 161631833489447) (lf 161631833489447)) (node (lf 12101532535098593320968) (lf 8855419026968287068190) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2900034) (lf 1157536164975558678) (lf 2900034) (lf 2900034)) (node (lf 3227907) (lf 1125977980356362254) (lf 3227907) (lf 3227907)))) (node (node (node (lf 42334217707533) (lf 3195187) (lf 1044925280752042020) (lf 42334217707533)) (node (lf 7583703087) (lf 9372026932528314974224) (lf 7583703087) (lf 7583703087)) (node (lf 12470404365078758056002) (lf 8855364991469339918380) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140203773255855) (lf 16778535034) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14228553884) (lf 3162467) (lf 137455463252086) (lf 14228553884)) (node (lf 135801968418983) (lf 8043600154838469885976) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384981) (lf 9150512902146787754038) (lf 14564384981) (lf 14564384981)) (node (lf 69826975031351) (lf 115457848393736) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882915343) (lf 756683906732064784) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 8043708243428550230044) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 17248092168) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 1044912086612508684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112241161) (lf 1135017065582231619) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 7600869298665473605672) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257831) (lf 945844442769276954) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 111060741341206) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1237129) (lf 3408153) (lf 9224110711864247484442) (lf 1237129)) (node (lf 385069) (lf 1144052852273938499) (lf 385069) (lf 385069)) (node (lf 990906280989769868) (lf 9371864816135868874792) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136904835899561) (lf 1098968476816801825) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43433863667727) (lf 3408201) (lf 115460666966066) (lf 43433863667727)) (node (lf 12215287987) (lf 8043492068447412797464) (lf 12215287987) (lf 12215287987)) (node (lf 14832804051) (lf 9371765740242601426990) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731607728) (lf 137449758998636) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14429905047) (lf 3375473) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 9298086838244058185752) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357961242) (lf 9372081006510169096264) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372063017957968232630) (lf 7453124193896525578252) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270365) (lf 1080949679992627228) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 8043555122140730982430) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 141296640294924) (lf 14966972575) (lf 14966972575)) (node (lf 115457138711704186634747966) (lf 7453286324582622838798) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740205152083120300036) (lf 3473695) (lf 135250265948186) (lf 9740205152083120300036)) (node (lf 103365905588388) (lf 8043492064049366286352) (lf 103365905588388) (lf 103365905588388)) (node (lf 999913480378728590) (lf 7895990184446622285868) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727060930637) (lf 1157555957258895398) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 3440975) (lf 9224317890641246437426) (lf 1187857)) (node (lf 12685058227) (lf 9150341748868272947224) (lf 12685058227) (lf 12685058227)) (node (lf 65427317907479) (lf 9371900848231422787630) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727597867061) (lf 78074452492296) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107144219) (lf 3375481) (lf 6107144219) (lf 6107144219)) (node (lf 417819) (lf 7526983236581629083676) (lf 417819) (lf 417819)) (node (lf 138003407855771) (lf 9372062995410194464846) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360920) (lf 90169349013516) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 125906229469349) (lf 774711499381112872) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295867593) (lf 7822320294045380313118) (lf 14295867593) (lf 14295867593)) (node (lf 2105567) (lf 141296774512654) (lf 2105567) (lf 2105567)) (node (lf 1056895) (lf 909805197302775822) (lf 1056895) (lf 1056895)))) (node (node (node (lf 5033271307) (lf 3457321) (lf 115459727441956) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 7895990169053459496976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 9297978762848117375020) (lf 14027448525) (lf 14027448525)) (node (lf 1648386740299874350) (lf 17248632906) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 6493974569610265067656) (lf 3359067) (lf 130857453863016) (lf 6493974569610265067656)) (node (lf 30239992635415) (lf 9150368770466037219352) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 9371864822732938641460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664461493) (lf 90169080578056) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020239958028) (lf 3506557) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685058221) (lf 7379481341585722294300) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 9372081028500401651824) (lf 8389369933) (lf 8389369933)) (node (lf 140204578791643) (lf 115458116829196) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 127005338443943) (lf 1135001672419401772) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638143177) (lf 9372026940224896368670) (lf 15638143177) (lf 15638143177)) (node (lf 1925351) (lf 1071945232067444758) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 7748326147769501958166) (lf 3293443) (lf 3293443)))) (node (node (node (lf 80999653353768227677749252) (lf 3375413) (lf 97867675353126) (lf 80999653353768227677749252)) (node (lf 7583703081) (lf 6420169582758764707864) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 9150548925446248644652) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372026984762365821102) (lf 111061479817290) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47830836387863) (lf 3309923) (lf 9224416983027188301898) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 7527172385566955733016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 9150548930943806783542) (lf 14564368585) (lf 14564368585)) (node (lf 1684415537855774774) (lf 134149546344456) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 86441664369572614550798358) (lf 963849490866397200) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 9298140883638609985564) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 141296371859464) (lf 8523604059) (lf 8523604059)) (node (lf 114852675792886373586534460) (lf 7748308128972945932302) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 97318121824421) (lf 981897974504865859) (lf 97318121824421) (lf 97318121824421)) (node (lf 128657491853515) (lf 7379517376979811090472) (lf 128657491853515) (lf 128657491853515)) (node (lf 1108016365787996326) (lf 1157559254988521498) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3195149) (lf 130851950936086) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1368215) (lf 3522841) (lf 97866870046746) (lf 1368215)) (node (lf 1417261) (lf 7895891089861657165840) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 7896161319033439420456) (lf 61028197556239) (lf 61028197556239)) (node (lf 132506789159081) (lf 1157562554194542628) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961593105864873598986) (lf 3539273) (lf 134152364916786) (lf 9961593105864873598986)) (node (lf 16241836211) (lf 9371657641756916432920) (lf 16241836211) (lf 16241836211)) (node (lf 16443449557) (lf 7896107279136445759534) (lf 16443449557) (lf 16443449557)) (node (lf 16846332147) (lf 1126030759531855982) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573015638421454856) (lf 3482023) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416622761) (lf 9150548914451132366872) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439131) (lf 8855419052257054507084) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 9224011624975863758860) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 774706001822973982) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 8043564129339985739806) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 1157560353560641548) (lf 778329) (lf 778329)) (node (lf 140204578889967) (lf 8781451897892126474254) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13490069641) (lf 3195173) (lf 8781695098869074690074) (lf 13490069641)) (node (lf 846773498580074636) (lf 6420241635954756255760) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1071978770998050958) (lf 6715425585324827770924) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1639378441600868428) (lf 1157562554328760358) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 26939175854089) (lf 3227987) (lf 13556875338) (lf 26939175854089)) (node (lf 12416622757) (lf 6641602569237720039448) (lf 12416622757) (lf 12416622757)) (node (lf 12618104422856248672278) (lf 9371927869829187059758) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1675407239156768820) (lf 639585921125171208) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10404368998033204142090) (lf 3473785) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 11585104751533025017882) (lf 8043492070646436053020) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 9224371956933029675162) (lf 8855419057754612645974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854496202495295672) (lf 738667311950757900) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125355869667493) (lf 963862685005930536) (lf 125355869667493) (lf 125355869667493)) (node (lf 125358554317000) (lf 9298059819944828796958) (lf 125358554317000) (lf 125358554317000)) (node (lf 2105565) (lf 1125988427059118094) (lf 2105565) (lf 2105565)) (node (lf 2105599) (lf 945833994321805326) (lf 2105599) (lf 2105599)))) (node (node (node (lf 221195) (lf 3244331) (lf 134151425392676) (lf 221195)) (node (lf 131404458745999) (lf 7896026197850478526480) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 8043681230626878980140) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735759) (lf 17248698450) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252833928) (lf 3318163) (lf 16375513196) (lf 7674638256168252833928)) (node (lf 65425170161687) (lf 7379508360984463310872) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901719) (lf 7822320307239519846454) (lf 8120901719) (lf 8120901719)) (node (lf 9298276040563618382004) (lf 7748380183268449107976) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 121506572230797) (lf 3408255) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091053) (lf 8043564128240474112028) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 141303753916449) (lf 14832853197) (lf 14832853197)) (node (lf 1144052860663447770) (lf 134149814779916) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 12282355879) (lf 1080959575597277230) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 9297933724652820332584) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 1125988427595989014) (lf 16443580645) (lf 16443580645)) (node (lf 3375365) (lf 8781388851895389683734) (lf 3375365) (lf 3375365)))) (node (node (node (lf 112710479126669) (lf 3359035) (lf 111061815083046) (lf 112710479126669)) (node (lf 11879702673) (lf 7895909108658213191704) (lf 11879702673) (lf 11879702673)) (node (lf 133055269994707) (lf 9298140892434703007788) (lf 133055269994707) (lf 133055269994707)) (node (lf 62129856946281) (lf 1157559258746617938) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1252047977422454807) (lf 3260777) (lf 1108000964973789266) (lf 1252047977422454807)) (node (lf 9076653868811560468630) (lf 8043681219631762702360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 9372062982216054931510) (lf 14564270233) (lf 14564270233)) (node (lf 140204444672215) (lf 9224281838754483224584) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 122606218076311) (lf 1143993478645571600) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325167) (lf 6715371534432717832222) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 1157507577001721868) (lf 6376054815) (lf 6376054815)) (node (lf 139104664395965) (lf 84671925010446) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 128104984289447) (lf 981902372551442499) (lf 128104984289447) (lf 128104984289447)) (node (lf 59929625469003) (lf 8043600163634562908200) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129453998121) (lf 801730896981164065) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162383) (lf 9076707893861119770646) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548875) (lf 3408145) (lf 90170288537626) (lf 548875)) (node (lf 128104447385737) (lf 1135026961187029059) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432139) (lf 7600959370658021179432) (lf 14027432139) (lf 14027432139)) (node (lf 1621361843598065704) (lf 17248321572) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 112161729937549) (lf 3408193) (lf 134151559610406) (lf 112161729937549)) (node (lf 11879653521) (lf 6641539518842936737816) (lf 11879653521) (lf 11879653521)) (node (lf 1531274456747122770) (lf 9372080991117006307372) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 111225898279995991998988336) (lf 1157559260223012968) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118208171548823) (lf 3309933) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639543) (lf 7600977376260437671960) (lf 8120639543) (lf 8120639543)) (node (lf 52232909905995) (lf 9371873840927309676616) (lf 52232909905995) (lf 52232909905995)) (node (lf 135805995245751) (lf 8781695088973470040072) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7010483411371519295630) (lf 711654507528044572) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 499761) (lf 9297915704756752678942) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 1157515273583230988) (lf 14967070927) (lf 14967070927)) (node (lf 1153060609204125884) (lf 7748371179367729233934) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 40133315338245) (lf 3440925) (lf 9224173762259030786074) (lf 40133315338245)) (node (lf 7315365933) (lf 7895909104260166680592) (lf 7315365933) (lf 7315365933)) (node (lf 131405666967755) (lf 9372026945722454507560) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150634525732254580904) (lf 17248337958) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124972175) (lf 3293515) (lf 909824988512075826) (lf 113810124972175)) (node (lf 64325255864357) (lf 7379454317788934766616) (lf 64325255864357) (lf 64325255864357)) (node (lf 2007253) (lf 9371846805035894243374) (lf 2007253) (lf 2007253)) (node (lf 16577880243) (lf 1126035157578367094) (lf 16577880243) (lf 16577880243))) (node (node (lf 14563877015) (lf 3309941) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 9372080980121890029592) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356819) (lf 9372081008709192351820) (lf 138003676356819) (lf 138003676356819)) (node (lf 113643749955258445950812216) (lf 6125012663782550487052) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 24741763391493) (lf 954849988058832926) (lf 24741763391493) (lf 24741763391493)) (node (lf 2105529) (lf 8043591150937750011934) (lf 2105529) (lf 2105529)) (node (lf 1056861) (lf 1157522970298957838) (lf 1056861) (lf 1056861)) (node (lf 140204310257855) (lf 127552879132686) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 110511187435657) (lf 3162407) (lf 9076545771971115532324) (lf 110511187435657)) (node (lf 4228243495) (lf 7895981161854204739600) (lf 4228243495) (lf 4228243495)) (node (lf 5436465169) (lf 7896017206044386557996) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 1157552659529269298) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072140) (lf 3391829) (lf 127557442535506) (lf 82209907429036952849072140)) (node (lf 9002857885867424759972) (lf 6715398552731947221016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 9372080992216517935150) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576213) (lf 8559964864919107715080) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14631010459) (lf 3244411) (lf 14631010459) (lf 14631010459)) (node (lf 1024061) (lf 7379454319987958022172) (lf 1024061) (lf 1024061)) (node (lf 6241869909) (lf 9150666044325327929434) (lf 6241869909) (lf 6241869909)) (node (lf 8523833435) (lf 91268860657676) (lf 8523833435) (lf 8523833435))) (node (node (lf 1324087980348211239) (lf 900814488306475052) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 8043735266125826129950) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 10066599958) (lf 2105553) (lf 2105553)) (node (lf 3187075) (lf 9076842997451894620174) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42332338626565) (lf 3506477) (lf 8560235096289913225252) (lf 42332338626565)) (node (lf 8781505959783715618958) (lf 7896125277042280857616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948497) (lf 9150503889449974857772) (lf 16174948497) (lf 16174948497)) (node (lf 131407411798191) (lf 17248977012) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 12080873624) (lf 3490145) (lf 137454926381166) (lf 12080873624)) (node (lf 105015642841255) (lf 7600878297068635340824) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 9371846809433940754486) (lf 8120901705) (lf 8120901705)) (node (lf 69827109511255) (lf 7748434226463977652232) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 17044242358287) (lf 684626312694005776) (lf 17044242358287) (lf 17044242358287)) (node (lf 516127) (lf 8043681221830785957916) (lf 516127) (lf 516127)) (node (lf 14832803997) (lf 1157516372826439688) (lf 14832803997) (lf 14832803997)) (node (lf 68727732019261) (lf 8560235083095773691916) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 57727112241189) (lf 1135007169977540662) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 9150368779262130241576) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876133) (lf 10805788698) (lf 1876133) (lf 1876133)) (node (lf 3547567) (lf 7748434234160559046678) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 2483134469) (lf 3211543) (lf 738675008532152346) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 1144046255204073539) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793849485) (lf 9150485872852442087464) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108608430249) (lf 1044925282161328164) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603766799) (lf 3522881) (lf 9003083055948826001446) (lf 25840603766799)) (node (lf 3691421747) (lf 7600770210677578252312) (lf 3691421747) (lf 3691421747)) (node (lf 14564368595) (lf 7600878309163263246382) (lf 14564368595) (lf 14564368595)) (node (lf 132507191877809) (lf 141303216980076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282224791) (lf 3260783) (lf 12282224791) (lf 12282224791)) (node (lf 3825541145) (lf 8043708241229526974488) (lf 3825541145) (lf 3825541145)) (node (lf 67626072629275) (lf 9298239987019668127816) (lf 67626072629275) (lf 67626072629275)) (node (lf 135805189939383) (lf 6051171644292049518604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191210140627843072142) (lf 918820090991370268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 7379472335485979164702) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 10805673996) (lf 17114587351) (lf 17114587351)) (node (lf 69827243663423) (lf 91268994875406) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 40134926016521) (lf 3359007) (lf 10335649818) (lf 40134926016521)) (node (lf 97318390243469) (lf 7379409277394614468624) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439694991) (lf 6715398563727063498796) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040943819) (lf 1071947978161569825) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 3457357) (lf 945853785531105330) (lf 13892968591)) (node (lf 101716973740197) (lf 7895963151853741735960) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907539) (lf 9150512897748741242926) (lf 65427317907539) (lf 65427317907539)) (node (lf 9224480056519836713138) (lf 7453115184498247565320) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 1007677) (lf 6641539521041959993372) (lf 1007677) (lf 1007677)) (node (lf 138003676356763) (lf 9150666037728258162766) (lf 138003676356763) (lf 138003676356763)) (node (lf 136905775554777) (lf 9076491715581447454732) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1315079681179164676) (lf 1116979577060089886) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 9445588753034933305504) (lf 9371765731446508404766) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 945844441963970574) (lf 1827037) (lf 1827037)) (node (lf 9445881521099197104318) (lf 135249460641806) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1006739467) (lf 3309863) (lf 801730900873592868) (lf 1006739467)) (node (lf 7449600047) (lf 6715398548333900709904) (lf 7449600047) (lf 7449600047)) (node (lf 7583965257) (lf 9297969755648862617644) (lf 7583965257) (lf 7583965257)) (node (lf 1648386740367253582) (lf 1157560356110778418) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 97316511015053) (lf 3424599) (lf 135254024044626) (lf 97316511015053)) (node (lf 65424767508519) (lf 7822203197156533583896) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 7896107282434980642868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205941) (lf 7748326140072920563720) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164982626875817996) (lf 3416479) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4094009373) (lf 7379472334386467536924) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 9372063002007264231514) (lf 6241820749) (lf 6241820749)) (node (lf 140204713140443) (lf 7748434228663000907788) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 161631833538599) (lf 981879282807103532) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101532535098593320968) (lf 9150566932148176764958) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1892581) (lf 1044923634303172630) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 9003083042754686468110) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42333143932933) (lf 3277107) (lf 1071946878650515492) (lf 42333143932933)) (node (lf 3288702993) (lf 9372080975723843518480) (lf 3288702993) (lf 3288702993)) (node (lf 1522263958689046594) (lf 9298086849239174463532) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9372026984762366017742) (lf 17249026170) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116560313417880) (lf 3195235) (lf 8560235117180634153034) (lf 116560313417880)) (node (lf 135801968418967) (lf 9150404799263056248856) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384969) (lf 9371873831031705026614) (lf 14564384969) (lf 14564384969)) (node (lf 1684415537923154006) (lf 127552476479496) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 34636696838159) (lf 774698305241579536) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 8043735265026314502172) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1157536164036034568) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 9003056020057410568204) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57727112224777) (lf 1080976068271767619) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398221003) (lf 7822230227550390878248) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577847527) (lf 1157540563290570778) (lf 16577847527) (lf 16577847527)) (node (lf 3260681) (lf 115458787917846) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1368201) (lf 3424537) (lf 91269800181786) (lf 1368201)) (node (lf 3154485259) (lf 5829855753602429288464) (lf 3154485259) (lf 3154485259)) (node (lf 1695823) (lf 7896134297435675148328) (lf 1695823) (lf 1695823)) (node (lf 128108474212521) (lf 1157559255659610148) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961448981879765196810) (lf 3424585) (lf 127555295051826) (lf 9961448981879765196810)) (node (lf 133053122248883) (lf 8855148807692109463576) (lf 133053122248883) (lf 133053122248883)) (node (lf 16443416787) (lf 7527172397661583638574) (lf 16443416787) (lf 16443416787)) (node (lf 9445818464106941382832) (lf 141304022384748) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963870386419859607) (lf 3408241) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639145) (lf 9371873814539030609944) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 8855365009061525962828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9150697582724241866934) (lf 7748272099076415275020) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270361) (lf 1116978477548462108) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 6715398556030482104350) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 1071945231396356108) (lf 17114587295) (lf 17114587295)) (node (lf 115457138711704186634616894) (lf 7748434229762512535566) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9740205152083657170948) (lf 3490079) (lf 137449289236506) (lf 9740205152083657170948)) (node (lf 96768634421388) (lf 6420223621556246741008) (lf 96768634421388) (lf 96768634421388)) (node (lf 1071971074416656526) (lf 8855220876281263800364) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727060930605) (lf 1098969576328445985) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9346855575561) (lf 3457359) (lf 1044932977333436466) (lf 9346855575561)) (node (lf 12148170917) (lf 9297915701458217795608) (lf 12148170917) (lf 12148170917)) (node (lf 12618104422856315822162) (lf 9150548926545760272430) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528305913909) (lf 7453124191697502322696) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080595979) (lf 3408249) (lf 2080595979) (lf 2080595979)) (node (lf 1007667) (lf 7600770212876601507868) (lf 1007667) (lf 1007667)) (node (lf 138003407790235) (lf 9372081009808703979598) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 7453223273088327909388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125906229502117) (lf 783718698635870248) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609417) (lf 7896107270340352737310) (lf 15369609417) (lf 15369609417)) (node (lf 1826977) (lf 1157555955648282638) (lf 1826977) (lf 1826977)) (node (lf 1056893) (lf 9002920913168100835342) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1812062219) (lf 3522857) (lf 127554355527716) (lf 1812062219)) (node (lf 131403519221927) (lf 8855220860888101011472) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 9371765739143089799212) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735787) (lf 14093533217) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674566190327676371080) (lf 3391835) (lf 134155988795496) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 9297942723055982067736) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 9150548929844295155764) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 7748371176069194350600) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10537361549) (lf 3539325) (lf 10537361549) (lf 10537361549)) (node (lf 12685058205) (lf 7527055294175667142684) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 9372081032898448162936) (lf 6241755165) (lf 6241755165)) (node (lf 9372081034555501134042) (lf 127552744914956) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 12282306727) (lf 1144008871808360492) (lf 12282306727) (lf 12282306727)) (node (lf 14564270217) (lf 9372080983420424912926) (lf 14564270217) (lf 14564270217)) (node (lf 1990887) (lf 1157555956185153558) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 8559982887014198624278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017446539126980612) (lf 3391797) (lf 801732000385220646) (lf 81000834017446539126980612)) (node (lf 7583703057) (lf 6715317487938654404632) (lf 7583703057) (lf 7583703057)) (node (lf 133605361361107) (lf 9298122878036193493036) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372026984762097385646) (lf 1157559258209747018) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832447000599) (lf 3342691) (lf 9224471026222716846154) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 7600959361861928157208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 9298122883533751631926) (lf 16711885013) (lf 16711885013)) (node (lf 140204444672243) (lf 135249057988616) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 86441664369572614550798350) (lf 981863889644314640) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 9371927859933582409756) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 1157559253780561928) (lf 6376087583) (lf 6376087583)) (node (lf 139105067245789) (lf 9224047654872394416142) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101716168335525) (lf 1135020364117164099) (lf 101716168335525) (lf 101716168335525)) (node (lf 128657491869899) (lf 7600878305864728363048) (lf 128657491869899) (lf 128657491869899)) (node (lf 1908841) (lf 1157560354500165658) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 134150485868566) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 91269532598408) (lf 3195163) (lf 7748434236359582302234) (lf 91269532598408)) (node (lf 7315267629) (lf 5829873768000938803216) (lf 7315267629) (lf 7315267629)) (node (lf 12322920488879407095882) (lf 8043744278822639026216) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 136904835670185) (lf 1157522971909570598) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671497359) (lf 3162443) (lf 135251876560946) (lf 10671497359)) (node (lf 1482805) (lf 6346436649659320827928) (lf 1482805) (lf 1482805)) (node (lf 1777877) (lf 8043681231726390607918) (lf 1777877) (lf 1777877)) (node (lf 16443662547) (lf 1157562559160598638) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028833030774806) (lf 3506545) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416622745) (lf 9371909843336049639448) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139083) (lf 9298140910026889052236) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393833) (lf 6051207673089068548108) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319065) (lf 783713201077731358) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 8855220868584682405918) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 1157562552583929868) (lf 778321) (lf 778321)) (node (lf 140204578889951) (lf 9002812826777043746830) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 11342651529) (lf 3227941) (lf 9003056027753991962650) (lf 11342651529)) (node (lf 1433647) (lf 6641602564839673528336) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7379508371979579588652) (lf 1712209) (lf 1712209)) (node (lf 1639378441600868396) (lf 11946696754) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 44531361898505) (lf 3277139) (lf 130855440597066) (lf 44531361898505)) (node (lf 16443187381) (lf 7379472332187444281368) (lf 16443187381) (lf 16443187381)) (node (lf 135804250415315) (lf 9150666020136072118318) (lf 135804250415315) (lf 135804250415315)) (node (lf 1675405039931916340) (lf 8781289765007005958152) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 120407194837147) (lf 3506553) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548349) (lf 8855148809891132719132) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 9150666042126304673878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 9002749775282748817420) (lf 2056315) (lf 2056315))) (node (node (lf 125356406538405) (lf 1080956277062393896) (lf 125356406538405) (lf 125356406538405)) (node (lf 14228750536) (lf 7600977379558972555294) (lf 14228750536) (lf 14228750536)) (node (lf 1810593) (lf 1157562552718147598) (lf 1810593) (lf 1810593)) (node (lf 2105597) (lf 8781596013080202592270) (lf 2105597) (lf 2105597)))) (node (node (node (lf 5033385995) (lf 3309867) (lf 135250937036836) (lf 5033385995)) (node (lf 855780697969049742) (lf 9150404794865009737744) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 8855337969871575646252) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 17248878696) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147990681) (lf 3375457) (lf 16509747308) (lf 12147990681)) (node (lf 65424633159703) (lf 7600869289869380583448) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 7896107283534492270646) (lf 5973401625) (lf 5973401625)) (node (lf 9150688575524852891828) (lf 747672312182259720) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12684861581) (lf 3441023) (lf 12684861581) (lf 12684861581)) (node (lf 16980091037) (lf 8043591149838238384156) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 725156514947497992) (lf 16980353243) (lf 16980353243)) (node (lf 1135045111048913114) (lf 135249326424076) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 1035927981531660455) (lf 1116988373153112110) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 50033081294923) (lf 6715398561528040243240) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908965) (lf 1157562553255018518) (lf 1908965) (lf 1908965)) (node (lf 3416479) (lf 91269531746326) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112711552868493) (lf 3391803) (lf 115459861659686) (lf 112711552868493)) (node (lf 16174686383) (lf 8043483061248158040088) (lf 16174686383) (lf 16174686383)) (node (lf 133055538430163) (lf 9371927868729675431980) (lf 133055538430163) (lf 133055538430163)) (node (lf 62129856946257) (lf 1157560358258262098) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1252047979033067543) (lf 3342697) (lf 1126027458379612264) (lf 1252047979033067543)) (node (lf 1515577) (lf 8855337958876459368472) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 9372080996614564446262) (lf 16711884953) (lf 16711884953)) (node (lf 140204444672183) (lf 8560235080896750436360) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 105014032031887) (lf 711652308504789016) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 7379454321087469649950) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 725164211797442572) (lf 8523604047) (lf 8523604047)) (node (lf 1153060609606975708) (lf 7748326143371455447054) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 128104447402121) (lf 1080981565829988419) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 8855256902879259574312) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500509225) (lf 801730902282879012) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211535) (lf 9224281846451064619030) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 141841429250052) (lf 3440913) (lf 7453223280784909303834) (lf 141841429250052)) (node (lf 6789194545579406164104) (lf 1144034160575987779) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082829) (lf 7822320299542938452008) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 1157536165915082788) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112161730035853) (lf 3440961) (lf 135251071254566) (lf 112161730035853)) (node (lf 16174686377) (lf 6715326495137909162008) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230546) (lf 7379508373079091216430) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 111225898279995991730552880) (lf 1157560359734657128) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12282175639) (lf 3342701) (lf 12282175639) (lf 12282175639)) (node (lf 3825639465) (lf 9371864807339775852568) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694859) (lf 9150539933640156676168) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204310323415) (lf 9003056017858387312648) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8191075032088930599054) (lf 774704902311346204) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 466993) (lf 6420241643651337650206) (lf 466993) (lf 466993)) (node (lf 17114587355) (lf 747686058225090572) (lf 17114587355) (lf 17114587355)) (node (lf 2089087) (lf 738668411462385678) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133852209157) (lf 3473693) (lf 111061009776666) (lf 40133852209157)) (node (lf 7315234829) (lf 8043483056850111528976) (lf 7315234829) (lf 7315234829)) (node (lf 114912858300559) (lf 9372062974519473537064) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052579047833768) (lf 1157536166049300518) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198713999) (lf 3342667) (lf 9076707909254282559538) (lf 113811198713999)) (node (lf 11363464596172608782372) (lf 7527028270378879615000) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1761367) (lf 9298077843139431333934) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 1157562559697469558) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416393353) (lf 3162487) (lf 12416393353) (lf 12416393353)) (node (lf 499763) (lf 6198817663272125448220) (lf 499763) (lf 499763)) (node (lf 122610245066907) (lf 9150548944137946316878) (lf 122610245066907) (lf 122610245066907)) (node (lf 113643749955258445145505848) (lf 6567734521552385032204) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29139809902597) (lf 963857187447791646) (lf 29139809902597) (lf 29139809902597)) (node (lf 1450145) (lf 7379517371482252951582) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 10805690382) (lf 1056857) (lf 1056857)) (node (lf 140203773386943) (lf 9530343438) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 110512261177481) (lf 3211559) (lf 97867541135396) (lf 110512261177481)) (node (lf 3154436111) (lf 8043555114444149587984) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 8043591158634331406380) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 141299190431794) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849072136) (lf 3424597) (lf 14093746258) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 7379481339386699038744) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 7379517383576880857140) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576181) (lf 6051225685288554807304) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14631026843) (lf 3277179) (lf 14631026843) (lf 14631026843)) (node (lf 4094074925) (lf 7600815248872875294748) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 9298239996915272777818) (lf 6241869901) (lf 6241869901)) (node (lf 1702429936701104218) (lf 9076545758776975998988) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1324087980348211239) (lf 918828887084392492) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1477237858288402505) (lf 8043744273325080887326) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 1712289) (lf 10805755926) (lf 1712289) (lf 1712289)) (node (lf 3195139) (lf 9224416950041839468558) (lf 3195139) (lf 3195139)))) (node (node (node (lf 24740957921293) (lf 3359023) (lf 945846088949710884) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 9371864802941729341456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 9371864818334892130348) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 16510099574) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14228357272) (lf 3514795) (lf 135256305746036) (lf 14228357272)) (node (lf 135802505322675) (lf 7822239225953552613400) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 9371864823832450269238) (lf 5973286937) (lf 5973286937)) (node (lf 69827109511223) (lf 8560090965708674318344) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52228882915351) (lf 702640711203520528) (lf 52228882915351) (lf 52228882915351)) (node (lf 1040447) (lf 8043699236229295472668) (lf 1040447) (lf 1040447)) (node (lf 16980353229) (lf 9127075848) (lf 16980353229) (lf 16980353229)) (node (lf 68727731888189) (lf 945832894810177548) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 26940786663433) (lf 1080973869248479299) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 6715425583125804515368) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040927463) (lf 10335821850) (lf 16040927463) (lf 16040927463)) (node (lf 3383707) (lf 8560090973405255712790) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1170955695131000837) (lf 3277079) (lf 8781388854094412939290) (lf 1170955695131000837)) (node (lf 8560118009301034123400) (lf 1135043453861691459) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432077) (lf 9298059825442386935848) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803301) (lf 1157552658589745188) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43432789811215) (lf 3547567) (lf 9224443984833743274022) (lf 43432789811215)) (node (lf 168228903354419) (lf 7822131139562495524888) (lf 168228903354419) (lf 168228903354419)) (node (lf 14564368595) (lf 7896026214343152943150) (lf 14564368595) (lf 14564368595)) (node (lf 1153054011731804368) (lf 141303619682412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429708439) (lf 3285391) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 8855364980474223640600) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961290) (lf 9372026963314640552008) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9372063017957968363734) (lf 6567680478356856487948) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1318945) (lf 963856087936163868) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 7600833264370896437278) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 945844441829752844) (lf 14967038111) (lf 14967038111)) (node (lf 69826975227999) (lf 8781397854696597929998) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 40134926082057) (lf 3408159) (lf 130852219371546) (lf 40134926082057)) (node (lf 103915460010125) (lf 7526983229984559317008) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717199) (lf 7527055302971760164908) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250187) (lf 1071947981584711718) (lf 16846250187) (lf 16846250187))) (node (node (lf 113811198828687) (lf 3490125) (lf 9002956961756329164850) (lf 113811198828687)) (node (lf 12416622771) (lf 8043537104443686584344) (lf 12416622771) (lf 12416622771)) (node (lf 52232641470487) (lf 9298086850338686091310) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007157) (lf 6051171642093026263048) (lf 2007157) (lf 2007157))) (node (node (lf 2080612379) (lf 3277175) (lf 2080612379) (lf 2080612379)) (node (lf 516147) (lf 6715326497336932417564) (lf 516147) (lf 516147)) (node (lf 138003407855819) (lf 9298239990318203011150) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456473) (lf 6125057699778824273932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1315079681447600132) (lf 1134993975838007326) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 614467) (lf 7527172388865490616350) (lf 614467) (lf 614467)) (node (lf 1827033) (lf 945833995731091470) (lf 1827033) (lf 1827033)) (node (lf 9445881518900173848766) (lf 137448483930126) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1812045835) (lf 3326247) (lf 9076599815166644076580) (lf 1812045835)) (node (lf 7449468943) (lf 7379481334988652527632) (lf 7449468943) (lf 7449468943)) (node (lf 5436416017) (lf 9371756731943835041836) (lf 5436416017) (lf 5436416017)) (node (lf 1648386740367253550) (lf 1157562555134066738) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 114908697059469) (lf 3490135) (lf 137453047332946) (lf 114908697059469)) (node (lf 65424767508503) (lf 7895990173451506008088) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108004270019068054) (lf 8043681235024925491252) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905641074869) (lf 8559982879317617229832) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020239958042) (lf 3441021) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107757) (lf 8043555121041219354652) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 9298276037806919712880) (lf 8389369941) (lf 8389369941)) (node (lf 139105067229403) (lf 9076599801972504543244) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 100617059377319) (lf 1080958476085649452) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638077641) (lf 9298140884738121613342) (lf 15638077641) (lf 15638077641)) (node (lf 1925349) (lf 1157552657650221078) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 6567734527049943171094) (lf 3260675) (lf 3260675)))) (node (node (node (lf 42334217674757) (lf 3309875) (lf 1098968476817391652) (lf 42334217674757)) (node (lf 7583703085) (lf 5829873772398985314328) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157712302146) (lf 9371873825534146887724) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9372026984762366017710) (lf 1157540566511796298) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1237015) (lf 3228003) (lf 945866979670638666) (lf 1237015)) (node (lf 135802505322663) (lf 9297978751853001097240) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 9371900852629469298742) (lf 16711885015) (lf 16711885015)) (node (lf 1684415537923153974) (lf 9127690248) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 52228882882575) (lf 783705504496336912) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 8855419025868775440412) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 945844441561317384) (lf 6376087639) (lf 6376087639)) (node (lf 114852675792889672658288700) (lf 6567716508253387145230) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57728185999369) (lf 1117004865827602499) (lf 57728185999369) (lf 57728185999369)) (node (lf 119860593524939) (lf 7896017203845363302440) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040911015) (lf 1157552657918656538) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 127553416003606) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1237135) (lf 3473689) (lf 8560036932408750424090) (lf 1237135)) (node (lf 385035) (lf 6420151563962208682000) (lf 385035) (lf 385035)) (node (lf 44535523139599) (lf 8855364989270316662824) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905372803273) (lf 1157560355171254308) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593097067841052682) (lf 3457353) (lf 11946262578) (lf 9961593097067841052682)) (node (lf 133053122248883) (lf 9150296712871999160344) (lf 133053122248883) (lf 133053122248883)) (node (lf 1745107) (lf 7600959373956556062766) (lf 1745107) (lf 1745107)) (node (lf 1153054011328954544) (lf 1157559260625666158) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 7896161310237346398232) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439179) (lf 9298086866831360507980) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372063017957162926262) (lf 639588120148426764) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270353) (lf 1144000075715338268) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 7379481342685233922078) (lf 2105535) (lf 2105535)) (node (lf 9371950412022486253726) (lf 1157555955514064908) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186097745982) (lf 8560090969007209201678) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 10268844169) (lf 3522847) (lf 9002956948562189631514) (lf 10268844169)) (node (lf 103365905588364) (lf 6715371526736136437776) (lf 103365905588364) (lf 103365905588364)) (node (lf 8781650092566125297806) (lf 9297942734051098345516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 1157559255793827878) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854093) (lf 3539279) (lf 115462277578826) (lf 26939175854093)) (node (lf 134702322573477) (lf 9371702677753190219800) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 9371909855430677545006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 7748272096877392019464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107160603) (lf 3424633) (lf 6107160603) (lf 6107160603)) (node (lf 8254808091) (lf 7822131141761518780444) (lf 8254808091) (lf 8254808091)) (node (lf 9224371956933029675210) (lf 9372026969911710318676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812229816) (lf 7748371178268217606156) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 98967590600869) (lf 900812289283219496) (lf 98967590600869) (lf 98967590600869)) (node (lf 15369674953) (lf 8043681222930297585694) (lf 15369674953) (lf 15369674953)) (node (lf 1810649) (lf 1157559254183215118) (lf 1810649) (lf 1810649)) (node (lf 1056889) (lf 9224281842053018107918) (lf 1056889) (lf 1056889)))) (node (node (node (lf 122891) (lf 3162411) (lf 11006738468) (lf 122891)) (node (lf 131403519221903) (lf 7379517363785671557136) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948559) (lf 7822320301741961707564) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090831) (lf 14094180434) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638256168252850316) (lf 3440987) (lf 137454523727976) (lf 7674638256168252850316)) (node (lf 65424633258007) (lf 9371729699350954491928) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401685) (lf 9298239976024551850036) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040563618513108) (lf 9224110701968642834440) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (node (lf 16980091061) (lf 7600842270470639566876) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 88520216551438) (lf 8389369885) (lf 8389369885)) (node (lf 1144052860663513322) (lf 9396125708) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 127005875314855) (lf 918829986596020270) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012041) (lf 6641602578033813061672) (lf 15638012041) (lf 15638012041)) (node (lf 1990891) (lf 1157559254720086038) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 90170020102166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 81000834017453136196747268) (lf 3424565) (lf 8781451911086266007590) (lf 81000834017453136196747268)) (node (lf 11879702701) (lf 7379400274593406222360) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954121427) (lf 9371909854331165917228) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372022478413690945710) (lf 1157552661676752978) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47832447049751) (lf 3178857) (lf 9224480033421971603530) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 7822320290746845429784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 9150666024534118629430) (lf 14564368537) (lf 14564368537)) (node (lf 136905775538391) (lf 137448081276936) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 86441664369572614550765582) (lf 1116971880478695440) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325175) (lf 9372026939125384740892) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 1157560353292206088) (lf 6376054863) (lf 6376054863)) (node (lf 139105067245757) (lf 6051225688587089690638) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 92919941079177) (lf 1117009263874179139) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 7822239234749645635624) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 1157562553523453978) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293453) (lf 135249997512726) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1122313) (lf 3244315) (lf 8560090975604278968346) (lf 1122313)) (node (lf 4094009381) (lf 6420169578360718196752) (lf 4094009381) (lf 4094009381)) (node (lf 12322848423588720623630) (lf 8855401018067335692328) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 9150666052579048063176) (lf 11140382753) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11745239183) (lf 3195211) (lf 137450899849266) (lf 11745239183)) (node (lf 31339638579237) (lf 6420223625954293252120) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443449557) (lf 8855337970971087274030) (lf 16443449557) (lf 16443449557)) (node (lf 16443662515) (lf 1157560360539963508) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107210760) (lf 3539313) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 9298140881439586730008) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 9372026965513663807564) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440295513) (lf 82472767504396) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319057) (lf 819741998096760862) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 9297942726354516951070) (lf 2105533) (lf 2105533)) (node (lf 1056863) (lf 1157509776159227918) (lf 1056863) (lf 1056863)) (node (lf 140204578824415) (lf 9224173755661961019406) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13490135177) (lf 3260709) (lf 1125984577426128922) (lf 13490135177)) (node (lf 3288719399) (lf 6715389541134645952528) (lf 3288719399) (lf 3288719399)) (node (lf 5436465229) (lf 7527082324569524437036) (lf 5436465229) (lf 5436465229)) (node (lf 1639371844329504812) (lf 17248436274) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 26939175837705) (lf 3293523) (lf 134153975529546) (lf 26939175837705)) (node (lf 12685058213) (lf 7600833261072361553944) (lf 12685058213) (lf 12685058213)) (node (lf 119311441748119) (lf 9298239972726016966702) (lf 119311441748119) (lf 119311441748119)) (node (lf 1675407238955171892) (lf 9076437670186895654920) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10604478619) (lf 3539321) (lf 10604478619) (lf 10604478619)) (node (lf 499765) (lf 9150296715071022415900) (lf 499765) (lf 499765)) (node (lf 9224362949183415074970) (lf 9372026971011221946454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69827377979483) (lf 9076536751577721241612) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125356406571173) (lf 1116985074618228776) (lf 125356406571173) (lf 125356406571173)) (node (lf 15302492360) (lf 8043699237328807100446) (lf 15302492360) (lf 15302492360)) (node (lf 1777873) (lf 1157509776696098838) (lf 1777873) (lf 1777873)) (node (lf 2105593) (lf 9002956941965119864846) (lf 2105593) (lf 2105593)))) (node (node (node (lf 614411) (lf 3326251) (lf 137449960325156) (lf 614411)) (node (lf 1071961176731410598) (lf 9371765723749927010320) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432081) (lf 9150485875051465343020) (lf 14027432081) (lf 14027432081)) (node (lf 132507191861423) (lf 2105452) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14295474329) (lf 3408225) (lf 16778215532) (lf 14295474329)) (node (lf 93696104730989123407855638) (lf 7896017195049270280216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 8043681236124437119030) (lf 5973385289) (lf 5973385289)) (node (lf 9298262528114529304756) (lf 9076545756577952743432) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345229) (lf 3473791) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 7896026204447548293148) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 1157502079175065608) (lf 14832853149) (lf 14832853149)) (node (lf 1144052310303654106) (lf 137448349712396) (lf 1144052310303654106) (lf 1144052310303654106))) (node (node (lf 1384489) (lf 1135002771931029550) (lf 1384489) (lf 1384489)) (node (lf 12175202411205714526218) (lf 7379481348182792060968) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15638241445) (lf 738678859909857306) (lf 15638241445) (lf 15638241445)) (node (lf 3449251) (lf 8781397859094644441110) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552966797) (lf 3522875) (lf 127554489745446) (lf 112711552966797)) (node (lf 11879686313) (lf 6198817661073102192664) (lf 11879686313) (lf 11879686313)) (node (lf 133055538446547) (lf 9150666019036560490540) (lf 133055538446547) (lf 133055538446547)) (node (lf 62129856946225) (lf 1157562557281550418) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1252047979033116695) (lf 3178861) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825655861) (lf 9150485864056349065240) (lf 3825655861) (lf 3825655861)) (node (lf 9150562459341049888920) (lf 9371864833728054919240) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775440087) (lf 945830695786921992) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 122606218076303) (lf 783709902542848024) (lf 122606218076303) (lf 122606218076303)) (node (lf 1144019320927797406) (lf 7822176178857304195102) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6375989279) (lf 693631317086257164) (lf 6375989279) (lf 6375989279)) (node (lf 1153060609606975676) (lf 9002704740385986658318) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 97318121808009) (lf 1117010363385823299) (lf 97318121808009) (lf 97318121808009)) (node (lf 59929625468941) (lf 9150404808059149271080) (lf 59929625468941) (lf 59929625468941)) (node (lf 1621361844068098120) (lf 11006148641) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3244303) (lf 9076743922658138800150) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p37639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc945c18b7901d608dc0db84a3094a3cf435987851709465e270848a9c37186c34b4d83803e002c0048197017a02ec0118021004a465c07d80ef23de360c1cb838f0292059470d8a8923c603948fb814901ca039c8fe84a5058947f654082c310c70d3425183b3151615540a988270fc2218c11586390f0a2a628fbc2b51e823cec79751e38042007c07791ef02ca008c0058009032e02f401280fb232e360c70d8a7f0292478c0d88f411e5e039c79d84a523d9478e00f802101de47bc0b2800b0012065c05e8023004a03ec8cb8d831c3605240724f3b85ca3cc6354829a9c37052407791c909aa13dc27d84fd09e203ac5be8bb517662ee42a887b71e622e341a68e1a9e630e4c1c791f69b0705946c14d898c3a1cea6c1c14923c629fc54491fd01ca360c6c482bf1e61362679d91ff1b120eb40f98f3186663cc26c4c3331b1147fe1998f429e770ccc6c54d8381ca2a0407382b5056636146c183ad07660a1c5458a950c6e3cea8fec0e523f709fc1a981b11b0a360c1d651f984fe0d4c8fbc1b10461478e0a480ef2392478c26a84f709f613f42788b8d176a2ecc5dc834d0aa21edc70dc153104620943ee87df11be231c25584849c33386470d83aca3eb06748e485c1075947ce0a982ab104a24e443b51f18d4217628f7c12d011606640c2812d0266477a8f6c1b1231f0d4c16240fb8292059409680ef0042008c05d81970116002400580fb072247648c791eb94fe47a618d80e4a31f0d0c17e831d06420c5c5bc8b7b051a0d848c782a6a3cb17ac2ec40fb81f605240b280ef004a008401180b3003e0204096808b23ca479e1c78393046547968ec91e301ca29fc1a9827f0465478e0ce91c90b8213dc27d80eb16fa47861a9827f075903ee0a480b301f602028efc3950116061c1bc85af0b12164c8e48ad101222c328ecc199030923fe414838d0fc6222a3eac62b0bde09643d0867681f7052407d82bb01ca0c843e2c5e5037903ee059814901060fdc00f808b0046008401280ef025a05941178133068603ec116821b017602f40cb8009000600048b982c3036247641af839723ba476c3da85572366054c411882907c21f743f1889d113e229448a89530f8a1f243ea877111ee23fc406885d01f2086431f8305049e181434351dd8ace1e128edcab52396303a8ecd1d9030a0eb453f85c1239147660cc819d14fd03ee07d91d3016605248ebc40b0105474e1999090a3870aec0fa81bca2e703948e980eaa0e32e5c8e58a8281f704cc0a4816501de0084005801f0006470c2e886a50d521aac8eb907120d212c407d847122e620328ebc2b501ca03ac0de832123a5470e099814902ca0084001800123ae476404891c2a3b30084059800300020a6c16380f9101a1f2442c889f23b2000410d8218a3b302241fb83e0a3af47540a480b30106002c2059050a3ab0ad414c51d389ee47228e8c2b501c9473e2f781dca39b1aa42ec51cb833a13ec09551c9833a04aa3fec7fd1286227a8e3c5f10039471645088baa3870f8c44f87c90536203416380f8a3830d448d951bf8bda1762257c92d0ffd12ae25784ab0b5546f615a8296a3771e6c2f68718a373256443d51b78c5617623ccc7b30afa1e628dac7b30f3146ce3da8557071a054c44291b1929a208a8d7c7b90d0e46b61c68919123622228d5c7b50f7218f28d4c49708f925164968944a34f1a942ec51a59226468e4ac88b0a3430a4c14d86a50d520ad4838519f928223fa8ced1250431466e3e288ff0c75466616181bea32f008c1238003232b455c0e4519391da172a8c8c5ed0e29463e43a88770fba1f7c4428825071a16940a9518d9096203e487880e9a5f1f043de87bb1a6a191c6974ca78f7a447c653514f8d46453a3e5c7cb000d1f6642784710fb223028c5c2b5037946268a28844a30f039c09184d0a30b004410751758f821efc8ba485f8fb2217a8c1c7bd0f761aa43ab518190ba45fe003917d8faa1f4a8bdc7d9109d45e64a187fca2ef0ccc6f44cf78f821efc2fd85fd19ed45d62fd85fd1a7945ce4a188b8914324b445047c38f86001a8b8c00d035d210e3ec8842a2df102c1e1516d8baa1d5a8b5c3b108dd45a68a28856a22f001c88b81aea2cf004c107516591b622fa8b1c06b1b25458635a9154a2bf243c45e515d849208628adc3b10b9545660e391578b96211c4a188eca2ab11bc3e8c8bd0fa2451a8a9c251039945460f281caa29f1efc3dd83a5072e1c3c38884c505e14536881886aa2970a3c8a4c86b0f92211c0e5514791e2172a434c869228b250441c47f192821fc28a1c49701d5449e1d79126a2834424450513f8f7e1ef424c86d6a27b243c436513b800e228489cc92d0f9544de01d80d8a26b125c1e151338dd6330a898c3af00be0f82897c6e91a6544a633d9128a25b1efc3de82b70db144863e683e2a23f1f043de9121223d44ae46d88a4a2531f044ed85caa24f1f341f0512590b21f2442381c88f9b1f34450512385360b1c0e651218f821ef431b8639197d35b60088d6ca23f30dc3198c34a23b0ae436c511b835a44660039117907225043e15115925a216a3e6c7cd222723bc2e551118f92211c0e6510f8492398a886c6370c72351a885c85b221324b44775107839a441642c91039286211a880c3af1ca511ae1d8846aa1ff113413985fb0d0d) (ReplayFast.packedGroup 6 0x7c8ec818d0b5a16bc2d885b30b12163c2c985952412484c7a78ab7155e2ab43d98b7f01c62aaa7a7c355075a03bc045827923ee3d3c683921f0522486c8d0d1c70e1d3d3e13c8bbb06aa2ed46839069163e05547a787138e26175438b4f4f9e9e3cfc16981f31e8d2c7e14d91a10d3e1aa43a287410f022c7a909c19724262a8455b8aa90f6602444308a9f1546076c90ec2f105f248663528298a427484c90c4bf1a43a2fc290cc197243209e453c8861176a487490fc1d505e1487614c86a52437075417c521982ae0eb2909c7b31646341c581520981de022c8ec8199031a16240a24d8383660f0a55fc6a10e1d2ae655c8091157d341e30e83d896471ecc3db8b2299bf1f944744cdd830a039266dc6c90f012fb63d98bec97e3073c1784bed95c2218456d4185833203ec0778025004602ec05e819701160024005801f030a0e4418e8321062e0c948ec818d0b12163c2ca8cdb028a037c5f6886117f62fe45bf8bf697db2fc45f68b7f17dd336e3d987b7184d333e321826299971f7c49b4ca3829a2d362d58823129a237a0c2c19901de472426a85af0b6e170427b84fb09fa13c40c3818d06be0dd41bc837d169a04f406e8c57030a1ecc3db8d10830b328c2a28185199a47ac66e4ca3999e47ac66f4c579a0e332c66d87b723d52dfe2a28184969b0d7c5a68c0d17e62d141a187b7060a2d4e47f814a969b03ac1c98b7f16a6360c0d8821316992dfe1c9838f0686052c41188250fba1f7c46f88c71b0606c41618b7f0aa212142458c5704261e1465086b11945315e62c8c5f0f6e12aa5bfcc570426326216dc5430abe15945498a8f030b15bc90c40fb832e02ec011802102ca03ec0c2808b01de04b41c891d905b629fc1918a9700160c6c5428315150e2a2e3db886186c247aa244c1d104b90b6e17e800b063a0c8418b8325164e2dec5bc8b8301be2dfc35a84e1067e1edc15588750fba221449a838d05b61c920c2c1650042007c0058197017a02ec0118025025a03ec1a3818514de29fc430838f072612245458a8101de022c00e81d12411484620584329517038c0b28a89025a06c41088615078621960cd856900fe0582244c01f0016065c05e80bb00460084012812d02ca03ec1a3818501de2184542920f20e212241098a80903b2194545448990c20e3c0b28021003e002c0048197017a02ec0118025025a03ec1a3818514de066c9088a8f103a05842a1855f0ad215ac5498a8b15320cfc3da86b70e861dbc4a789510fbe1f8446388ad09121424200481d82ca00840c2801f0016065c05e80bb0046009409680fb068e48445478a8901de2184907907101222a3422a839714de066c000815f00fe2a2c2a6921315360dfc3d982c701f220343e4881d027615cc90c8a9109da162c2e4521989ae11a42d58485242f237c90ac94d1189484e22a839706be0ddc2c88a870b9247ac27c87b7152d23963f188e50b554846430839702ca008400f800b032e02f405d8023004a04b407d8347030a29bc0cd8a8914fe03bc045856509e6483c8388091151a115400e85c903aa16441bf520f86be0dcc1bd8a87153648063d991ea90c30594010801f001600240cb80bd0176008c012812d01f60d1c0c28a6f24020d540cd8a8914fe03bc04580e3151e47ec540822b075a0a1c13c8a9520e20244546886110ca2a2c2b4920f02c121962a6863710c9483e22a801d03f60f64205920d8b5e10ca430c01f004200940118a7f14de002c0048a8901c647ec1a08a8084571ef43df87c115322a5c54a854f069e1ac42708635091608ac463893910c147ee13f91fb036201fc108920b8c2a0f0a900c1650042007c0058009032e02f405d8023004a04b407d8347030a2a145448a7f14de480419e839b06b20d740ae8a81153222bc54583b3076a2a3c0df86b704223cf430e86e0915f154c31c88658456100c43288e7115d48060cb80bb0042059407d801f001602f40118025025a0d1c0c28a85240229bc0cd8a7f01de0eb413f8279150248261099070a40f220c902c95912ad480e27980e8a403002c3d887bb0f7a1efc54d8a99152e0d2c359830b055621d43ee888506ce0e328ffc943101947f63d887bb0f7a1efc54d8a99152e0dbc8efc34b0616413e35991ee830b007c0058197017a02ec0118021004a04b40b280fb068e03bc0458199030a061c1ba837906fa477c1af838f0b5a16bc2d885890b1e164c5398161176a2eec3d991eb14f247dc8278a9f01222aa28fbcac701222bd2827c0e30e8a0e4c010800b003e47dc10382110c1a185430e871708f245bc8318f3b20d20ccc82750698dce1bac58d5063a0d2142483151f781de007c5d751eb867e0bfc146838d23d60a9a5ddcad701222c525dacac501222b925d7c3d9171b07e400e4a799586024456e4a7394e6024453c434781de022c0ce91c909aa16bc2db85c109ee13ec27e84f1030e2df45da8bb317722cc43db80dd17461ad418591e3096615342a78baf17760d741d6816106be01fc5c6834723df0aac1c691eb90ea253444244b38f6e122c46287dd11be24d42d584b30e49478e13f8279171a41c41a382ab10ea1f74442824b0719207e496881e81f70ce407d4d8384222e162ee83c081f7059409680ef0042008c0458009001603ec6c1839123b205248f583a507420e640a4831d0642)) (q (ReplayFast.packedGroup 6 0xd245508313063e2a8c13180f70cd62ab4276858b238e13425c6c455074a0e843d987b70f722adc5598ab10cd60b4630b8694854f0e941d182fd032e02cc04584fb063a0c5c19282a702da023c1688455171a05041ec85dd15e92e365c687c51e452e3658f8082968f177c0de4b1f876603aa581c6a9052d0b465f58c1915722d1a153cb2716f22e0c5bd83490f6e052c41188250fba1f7c4428877071a0b441534afb82da2ae61a487b716a52a0e048808f1505053607c832123d103e60c080fb01de00940108023017a065c004801f01f205345528b7d168a47240b784d509ee13f46038c0d0aa21edc651414d81f2060407d80ef0042008c0cb80b301160024005801f239629fc046816d02de023c54f8aa901de472c5388ab915f60532580c277046d2bee07384f314fe03bc0a0801d03b61614551849701ee132c556414d9afa36047918d7f0bca06f40dd8af5057e0ad413b8aaf075a3c9c2a5837b06e6053455b8aa310421d1416b87e712ae1e5255cc0ef23962ae257cc5850b912a3654682ce95eb11542c2886315f617241f284f3078503e607c8181027d1a5e3e084610d2d29ce13c8a7315e707441034acb8f821a5a546c091011e41c2431c5590ab60f0a3e4c45b0b0a2182167ca8d011a2b2a0e2c885071906162e5910b043103e60c2818101f6009401080bb032e002400582cf06be0e3c1cb80f915120234563837b06e62c045f640f995e60a741678397072a061407d8021004602cc004800b01ce13cc431845515723c8c16182b50946125c6c48f270b923cac2c8858b01f21c4c9128f2c81f30b1c147886b0f92203442380fd01f212c40468f2d038a0bbc7924ab995ea039a431c18501ce2bcc1678393030203ec07780210176022c004800b003e2c0c79181b10586218c539cb8d03a2083a431c397071e065c5398ab910c6023457c4b0381ce02cc1c9838f0766022457ec1b104652bd61d9808295e706140724ae18cf6194255ec5d70e1d2ad607b8ae4859f06140c080fb004a008405d8197011600240058af3151229dc046816d02de023c5638af501ca0b3c55e81b11bc22ad2167c279069a052c41088230fce1f744ab888504ba098c0e786430cd62b8458187b3236a0b3c1c64af3830a060407d80210012002c57980e495f711542194af381de02cc0738af31afa360479182bf056a0eb4793827903e63c9417882d315ef2a1c0468ac495e72bcc57b8de095e72ad45794af9811e2b2a57bc1b115e70ecc0444ab58362377c8f0418581de007c8e484f709f606141c98b8507821794108486187ca10ca255c47908f61a9c29e4185803e03bc0c080fb0012002c09f818485930f942094185a39213ec27b85c1033a02cc0c241b3836602440478b9683672ec40468c96830b03ac8f080811e4606cc1e0418181f603bc0108023017602f40cb808b0012002c0cc818503020bf41c8818d0ada16242c785930b2a0b242558ab7155e2ab43d983670e8a218418c831315662a84372833f14f31e54454d2070719218655b87b3155a2dfc5558aa310c2038c55044ab87420e44045831b062a0c8c5918489032e29e44308bb4859303bc0458199072206342ca858f0b1216b42b683a50732065c8f48a71156e2abc55687b30a962dfc0a68aab1042208c3f387dd11a6237c2d584ab09b6144c559873d0e7e336c55a4181830a03bc01280210046022c00f8f4f06ea0de40c08aa5153e0244554859308aa10e48e7801c83030b247a7837d06f20dd41cb8393071e0d7c0c2819901de009401080bb017a065c04580090016007c0c08593030e04f45dd8b03158e2b845f68afb0f661d142b981591152172426a8af315fe1b9c1828b1f0f2a255c3f3888312660e3439283410d5e47b455e4af389ea13bc57b8b7f15f122a62b987b308ae114c57e8af30c8e151c3cb89570fce22a448984030d0e18dc2fa8abd19bb06c41084bbb88aa10cc21c862d003a076470d866e83033d3c1be837906ea061407d80ef004a0084045800b003e2ed48fb8bbb19ba16bc2d8858f0302341c8348713175f2ebc8084cdd804206147a783790016065c05d8375176a0df45dd87b310c229e401291f7003e0e4c1648397033203bc0458009030e04f466e84ed09f241a438981551eb933765dd8bb50116337490f921b238e116c3738d82a38f1c4c8e38f3f8e221a8c2654d8381c605546c18f3ea43f05642e44cdd8c3a362410787390d9e1b0c2f8871908fa132a164cf4f06fa0de41ba839706be06140cc80fb004a008401180bb032e002466e8aa514e22adc5518a9f0f660d0c048814b15522084411859308aa1f9c3ee887b110a0e3418282c915660cec27c87450e821724557855d156933767a7837d06ea0e5c1c7835f030a066407d80ef004a008405d81970116002400f8cdd1602487c2c99221030d487e1be837906ea0e5c1c9835f243d2c0653b8b0315c21ecc1a1814b1042208c3f387dd10f622141c6830505922bfc19d873d0e8a1d0457d8b010d9615743c05221a4464882912c4b105ae2ba2911c4f301cd488622a85c9028a1564073521f832e2ed48fb8bbb14e61ecc1a1814b10461f74442838d060a486c30e821109f20b0c6c4521b962202445694bed97da2c0a909c43308724826316866e9e9f06140cc80ef004a008401180bb017a065c04580090016) (q (ReplayFast.packedGroup 6 0x3ee07c818101f603bc0128021004602ec05e819701160024005801f029a074c53f8aa5011a05b40b7808f153e2aa416d82d10f621ef43df91db1566038c3328aaa85a303bc16880e30c2a13b4457caad01ee2a8c0ed801c85b703bc55082db0f621ef43df91db23be2aca16dcaa1154a115416882db1556185426a85af09da13e45568ab316fe0c2c35a8aaf096615344308aa6903b1a941784615955611541af8373155e2dfc55642db954a13cc16d42d18f6e0b44559437388aa066c2c585c907b215a41a3c5dd07850b4622a87b30f722adc558866b04fa0b4216dcaa508aa066c07785650b92162c55680f715460dcc16d83ad04ee06dc80281551e650b6e552833d06b20d7454e91db115e0ecc55341d3833603bc0cb808b2392472c06e80df09aa16bc2db85bf0b8213f42788b7d17d2301c6068c09011a023c35a87b7061603dc5bf8bdf180a12cc5f98c0b0a9e15341b98c0f18060d741f283ad086e0a9c13b866b04aa05540db82f905e23cf434f91a0829b03e40c080ef004a008401180bb017a022c005801f029a074c544808d158e08ae0e8801c83a7007c0058009017a02ec0118021004a060407c814d01f603bc04582db0456074c2768a73011a03bc0458acf01ee29c457b41d3811e05bc0b680ef032e022c40e81d30f621ef43df80e3068e18545888b13161219962708a80868f19943df87bb0e260d1c5748b1d20d22b621a3c7bf0f76171407780f715e22bb43728ad7175d074e13c8355033603bc1d6837b06e6074c59183470c2a2c545728b110dce0c140718b0909c20dbc586855f0b06172422d8461160a2c3c2a685ab11ba237c47087e70fba1f7c4ab88ab126e46d453b8402868f0d540cd8279075a0dec077837303a62c8c4a4845506be038c1a38ae916362c7458b8b1909c241a41b7434781ee2b9c5bf8aea83a718746c486cf03a61ce435786cb0c2a1b8c5898b1516121ed41a3481d82de0234077819701162a341a48acf01c62b3426b881d0f621ef43df8ad515a62a06358854f14f316ac90b848a903b11541af8ad116fe1ed43db8ad515a61b2c6c4422b811629cc115436f8f6615143a285ab06de1e521a3c3450e82153c1a347a38c8a1b0e2d591b506df481446e41d384f218746c486c30e72083c0e987188457065c059808b151a08ac2d785b70b8213b427c84f315222a5c54787b716fe2a4c3d18a71152e2a4454386e906de0dfa3d1ca8f06aa066c1d691e1050e2a0454a87c9068220721b7c45506de1f246c187a308710dbe22a83550336058415383e5010a10e40d887a3202108ae22a834915220dbc54b87b701c62a3c5bf8a9306be0e5c11591fb150129c60ea801c86df11543df8d890d9e0d7c3658a8f15262a643da8b7e86bf066c56442db803e002c00480bd0176008c0108025030203e40a680fb032e022c16d816d02de023c1b7835f09aa13b427c84f314e225243328ac301ee2bb457387b706161ad45bf84b315d615343e48ae292932c2c3328ab486bf09e40778a9b1292115453c86150cca0d7c561cae915162c6a1afc0f715da2b0c1af87bb15e21c4c3728ad99bea2b5e0aa8d9a86bf066c1d6837b15e21b941af8aeb1593157c57c4ac386161edc19e835d071a2bbc44286b30fba2ae643a82aa929309e43328ae5157225245458b1095730dec9008b14953703bc56e861514e32b7c07b8ad90ccb0dcc538461588aa162c26584d107b210e435185e90c2a19942ec4a7988aa341a1b7c08d01de065c0458a8d15860dbc26a84ed09f213cc5678ad3159a1edc18586b516fe12cc568854d0f922b221b7c455011a05bc0b680ef032e022c1b78ad30f6e0c2c1a48acf153629e43de8ad50696413a53cc19b14f2172254dc55f0aca2b445bf8acc94f316142c88ad115ae1b941af4a778cf61c9a1afc30b0f6e0d7a1a4c4550b1613441a483d9086610e42f487bb0f8248221b7c08d02de05b40cd819701161efc30e8d8906921ce43578acf0dc6178407b8af515ee2b4437e8ad70f662dfc56686c906de2b5216dc01f001602f405d8023004200940c080f9029a065c0458a8505b609e49078a71150e29dc54b84f9129129de05d819700162a2a538c279039e09724a4c19b0f7e18746c483ad0422178c1ac81be85b703bc0cb8a8d05b641c21b7c34b0a921cfc1a3c7950ede255c4ac894885b7480c0cd8a8523fa0d1c54b87b708aa0d24548836f05b617221b7c30b0f6e15b42c2859115262a6c372836f06bf0cfc3a28a78869311540cd858b0b920f642b2856924150d1e27c8d8903671294074414d81de065c8e491cb01ba037c26a85af0b6e16fc27e84f1029a02340b681b306be0d1c1a482ff0616338a1afc37317e10d261a383490f6e342c07b8ce2869347ac62b833f19c61ad48f74347998e03dc66641b3832e06cc64c8c9b190e328435a830b0f6e12cc5bf854d193a32541f282a702aa104a153c4ab0a71053607791c909fa037c06e91cb02922ecc1a38ba317721ad40ab830b0f6e478c8fa835f067e47ba07cc18101f6009401080230176065c00480f905fa05341538aa516fa2d1418e832502da2fa455c8c0c854f0bf418d832106462b6c5448a7715f62bfa0a6c0f907420e4417e818101f603bc01080230176065c04580090016007c0a682a714fe29c4046816d011e2a7c5548b8d16a6) (ReplayFast.packedGroup 6 0x2a3474787c90db2391c2ea86990c423a440fc8a9b1c552a363dd87bd1a4a1f0468f83a9073e2a3254dc2f305aa027a547c39f07521eec3e08d1f0f7a34947408a8d8c6a08dc6334a8591d6172a52fc5cb22820f7a48ace970f760ea41cb825f1c6e0924654489781c62da242ac823129a204a370c7e112311b6e1d4839f046518a60a4821b0c6a019c0448d928c4f18a42e68626879b246c44b426f8dc2174436d417187520e948c2409f8f821efc3de87bb0f6233f467c8cfb013e339422684e50bee2a34578819506220f3462a826f0c6a1a2448b87df102a04840b880610f762a34578809f19ca17141d583a9003e00ac06d8a5e82e31eec3e08cf9013e339422687bf19f617dc3de8cfd079a315431a87b104de1a2448c87e111c6222448b87df102a24543ee8823153e3a3c3598cc9151a2bc41888195153a1394071811d02e22d8a1e6c7bb0f8233e43df8cfb013e33942fb87bd19fa0ea41cf8a9b0d6633241e68ce70c663a0411987c10f7e06d40d88628879b1eec3df8cfb151a2bc41888195013e339427287c119f2113454283cd00c201fc03e8b6314be09d45478805100e20243ee87df0fc2208c40a888911c605c408f43cd950a1eec3df8cfb0f7a33f454d86b319922a3457883110f8233e404f8ce50bee139422683a9073e08ec0d081b1079a300444d827303e21f9442a4a9b8f761efc67d8a8d15e20c4454f87c119f2027c67285f709ca11343de8cfd0f623a3c39486331276339c3f08897079a2a163dd8a8d15e2027c672801f00562a1452f4a8d953a1eec3e08cf90f7e33ec04f8ce50bee13943de8cfd0f620ea41cf8aa11536038406f8cc916c60d2c1858729151a24d411d87dd03422ae254dca9d0f761efc67d87bd153633f2550ca9f153a1eec3e08cf90f7e33ec3de8cfd18aa18d47478a9b8d662a82546c0610f761f0467c87bf19f6027c67285f709ca1ef467e87b1151a2a6c3198a5f00fa339a550c0e119912a7e2528a9d8f761f0467c87bf19f6027c67285f70f7a33f467786b115230f045c285e11d09074e3e087bf0f7a176c36b85d50c3d027e3dd87bf19f61f0467c87bd19fa074c6738633013e33bc3588e8f080717841e1409f8f761f0467c81d319ce11243de8cfd0c66154c548801f0f7e33ec3d885c50b820f642fa809f14be09d434489150fba22ac201806916c6038c2528cc90d663a3a04fc7bb0f8233e43de8cfd03a6339c3198a91003e17141d583a901b2027c0508c9319da19cc3248e8c83a7074c72f4a9b8f7a1eec67e83510aae1f0467c845104ea065c3df8cfb0f620eac3948935126e1f743ef8823100e23840a880c50b5604b40b5808b01f22eb20e9c7bb0f7a33f40e987bf19f61ec41d98cef0d6213842a78a9b0bea1ca449a87dd118a122a54dca91003e17142e083d895231eec3df8cfb0f8233e43de8cfd07520e9454885f50bf2300454d8d73042218d431985e518aa339c0d883b319921b843598d7495371eec3e08cf90f7e33ec54885f90082300254bc0c9152b201c3ef8815024105c607787bd0f7633f43d885b307560e5c2ab83510b5605441c68171025a06245d64a919cbe074c5488a9483a71eec3e08cf90f7a33f431a8c550f7e33ec2e083a5061e0c441858a9718022bc466481d30036472254ac7bb0f7e33ec67784e10f7a33f435887c119f2397c3198ce70c6a31543d883a9073e1ca449b87df100e2a546b88a851aea297c2ed82750dc21b5c54785d504762a660d88620952b1eec3df8cfb19de13843de8cfd0d621ec4394893b0fc2214c49b87df100e1f0467c8e5f0c66339c31a8c5507520e7c54a8a8f04760ed41eb81a11d0a07c437081b118012a3e030807d14be065c5474a97861e0c44600804915e12a5613982751802011c52f4a918f761f0467c87bd19fa0ecc67386331ae60f5c7404a8f88a20322546c3510aae1ca43b98935151725344a54a858b8a0eac1d4807d01b52a0e35884e10a9e1ca4243921512692a0634e913e94ff46240e54a798fca206a53bce45066a3a2a539c4a50dad29c62ab815292af3a8c19a8e4a9293250447546759b26088470846738cea174c33948bd8ba20a6a457c3af00b20f7a3f4ce8d049238aa3e4c5e30d3e44b2332c471000e22f448787ce8c2b17b433644b38f821efc3dd85ed157a19b21b9c033108a25043f44349a2ae073217ec3a9072e006c00b825c85b7086c0c242d18f7616442e442cf8c321cea115c54b0ade05320e9c27f0362081a0c0c7b709b615bc2d5416f871a1c9c6658886829b2d340a940fb8b661eec90940f9872e16cc0c54023804a008401180bb017a065c045800b003e060407c80fb05fa0e940a6816f14fe2a94046808f153e2aa45c681d31556185426a84ed09f22ab455980f716fe2a8c557831315421ad4259854d0f922a9a0e9c455074a066c077856509e617242c588ae82df03bc045822b062a0534077808b15062bdc167816f011a03dc5638acf09da0d220b7c14d062a2bdc191831b032e2a145458a96829b065c18e8321062e0c940a6816f011e074c5f48bf3151630320e9c325062e0c8418e83a505fa13ec06f81d308aa0d7c168837317de308460d8c1d0f6e138435a854514f10b4607b8bfb17ce2fdc5ff854509c21ad425941d398322fac5458bf4829b0c9418b8321063a2de45bd8a8b1705)))) (q (q (ReplayFast.packedGroup 6 0x2bae2e285c107520e9410783d9154d2ba63e087bb0b8216cc1d2839709a20be4573cd3f01ea027a56cc8ab0f761f040618b210b8216cc1d58397031a2f4c56c8ae701e634fc26584d10d462ba424b80c30f7a1eec3e08d530f7e354469b80e70d6205546f981651b6d2ba62f0913e95cf1eec3df87c11aa2030c590831109d2065403087bd1aa61ec42dd85b31b96047457188130d5e1f74411894b15921dbc5bb873d02aa14f46df850d1a912b66455840b0f761f042d98397075606345e980c316422a9457180f31a7e2b9c56c83ee95cf17142d98ad908722b9631683f295c71eec3df87c11aa2030c590831109d2065403087bd1aa6375c08e86b10d66204c69b8cd90fba038c4118ac916ed2b663dd87c10b660e5c1d5818d17a61ef46a987bf1aa2170426584730a6234dc3588df31b6e05946eb48ab8f761efc3e08d5101862c8418884e9032a01843de8d530f6217142d983ab01de004c00b811d102620543ee87df104622ac4708ac916ee055407c8bd315b216ac2ba857f1a9234c421983e507b610040da4ad98f761f042e283a90756036453585b3088a112c69892110369030e03087bd0f761f046a987bf1aa21ec42e283ab07522b645618013020e042400b8adb17a6027c3898d3f01b22ddc0c8830506d6136c2bd86e914d6155c1a891c1029a030c6bb4adf8f7a1eec3e08d530f7e354435886b31a6e038466c4add849e38ca43cc95910f12b6e3de87bb0f82354c3df8d5101be037469b86b115b52b661d483a5073e0e5c56c91f495b71eec3df87c11aa2041c084809f0e2634fc3748e9e95b301843e087bb0f7a354c3df8d51007a00fc5618037002230943138aaf17a629ac1878d591b9e36c4138816d02ca47046f7815516ed2b5e29d873d0edd2b561888725024224f4569c8e710312b468878e24959f1f043df87bb1aa234cc66186491cc52b3608591c895930d440a9476b9c9638dc1d283970ed6375a559c7e3032a2064090476b85e21daa557c7c10f762abc2fb8ab2955f1f043dd8aaf1a1d2b1e1d483a519b9202640a893911c11f863f08808958717042d983ab074a0e5c08091c900220632416c95910592af601f810123912ae6104801504212ade090885502a52ad64358aab928624a23e7c7cf000d1b663df87bd0586178c36c4a678f821ef43dd8a671556354a402c7bf0f7a2012559c5fd18492ac62f181bc955f17e460840dd8f7e1ef406f80dd04dd2ab63df87bd0f7635543748d42955718dc6424a678f821eec5334aa987520e941cf8397002a006c8fa4aa78f821efc31387bb1aa22c846128d0f0bfa00bc6b84a678c6618e464141d38bb61f043df87bd03a6187c0718a66954b12942014a9f8d660d2c154872910ea253449a4a7182aa14ea0dac7bb0f7a34940da87c11a3e397c31a86db18cd24561eb83be83fb1f043df85eb03fa1882402c69f22391dae169809e8c530ea40da87bb0f7a34943e08d1f073e08ec63386350ce90da61888a94836b1eec3df8d230f7a34943e08d1f100a304c2fc81b518ce06ec31a85df1d0106d60da82c314e106d653881b50c521efc3dd8d230f82347c4028c130bf209cc18780610f7a349448a86b11a320da47408d590ec61dac7458a9d153e32a4551862b0bb21aa472280e316d20cbc8d94aa387520e5c550c25f0032098a54fc7bf0f76348c3e08d1f100a304c2fc8a9f0c563a0c12782491b6200647144a9f847a1efc3dd8d230f82347c4028c130bf235645388273061e18a403087bd1a4a19bc741824d01c646cc5b44a9d8f7a1eec2e9916c86d31eec3df8d230f7a349448a86b11a3229c40da86290f82347c4028c1304e60c3c03083a9074a0e5c54d86210bce17a412f8ca90fd21dac15a80e305e62da404f819306d246ca48aca71036a1efc3dd8d230f82347c4028c130bf23a1454d86210bce2452538c7bf0f76348c3e08d1f100a304c2fc87bd1a4a334c0de86b30bc6177c7424a678baa1b62402c6290f761efc69187bd1a4a201435986b119a634640d880e3010d2016314806103421efc3dd8d230f7a34944028a6714e22da4043855706a206c4669830b151b064c8f94a718c521eec3de8d250f82347c03c8a8c900b1eec3de8d250f82347c40281b118ce18d41618e8e900b1f043dd8d1f08a209d40cb862900c206843df8d230f7a34943d88cd306960c2c54e8b07055621d443b87dd0fbe20144428825018a0e3454f8a7116d12a7e04587bf0f7a1eec1d5815501be03e41378bc102d237ca54ec7bf0f76348c274830b0f7a34941a587c11a3e114413a81970c5201840d087b10b660eac1cb82ab10ea1f744028813110a031408e838d011603bc0b6818d178118a61d4839f046e18a2547c5c50b8201041ec46298c521eec3e08d1f0f7a3494546cc670c6a3a3c44bc5e3233118a63dd87bf1a461f0468f8a8d0bee33fc2fc8c13151e299c3de8d250d661ac46698d190362319c3148896951f17141d583a9008e036a546c7bf0f76348c3de8d250f82347c5468cd3153e2a3c0d88a9d18ce2da431a8e8f01c61ac468c4a8f951e177c1d4839f046e06ea54fc7bb151a0b0c6694a9d8f762a346698a8f0f7a34943e08d1f0b8a0eac1d481b1040a319c06d862914cd2a6e2ef87c10f7e17ac0fc8620951b2a3c2ef87bf0f76348c3de8d250f820e941cb829d0d66) (ReplayFast.packedGroup 6 0xe5c1cf83a501de47d459085c5075601e406d8a6b1a1e00ac6b5410b816e03bc3dd87c10b660eac1cb810b0ae215d46988bd301560632085c501017605240a0812d07b602dc3de87bb0f82354c1a885570326053c41087e711a61444233810b0ba6175c382c5b301de0e5c1d5818d0f821efc3dd85c11586006459084cb0e1e2ba2085c5b3016e03bc1cb83ab017605240a0818d01560fd205ec3a5072e0bc42f882f481770f6c3e087bb017635243dd87c1072e16cc05b80ef075606245e9857502621ef46a983510aae064c0a788210fce234c3a1851481771ef43dd87c11aa60d442ab8193021602f45908adf029e37cc41487e312a602ea05ec10b0f761f041cb85b3016e03bc1d5818917a61ef46a987bf1aa217042dd80f301e234fc04f80bd1a6e11cc29d84cd0c5e1c143ab40bd862213a41a8855703261efc3de87b1074a0e5c24086b11be6053c13782b9104602f417a4487918e121a085c7bb0f820e5c2d980b701de0eac0c4812f17a502f63ee86e3126a1c9205dc3510aae1ec42dd85b30d5e17845408ad6816f1eec3e0807907520e7c05e80bb0f7a1eec3e08d530aae064c05b87dd10462b2403c85c507560ea40338a6b01ae004406d40bd821602dc3ee88c50f7a1eec3e08d530aae1efc6a88885076602f469b48858f761f043de8d53016e1f740da88230aae064c03c83a9073e2b2403882371905042e08588758bca0f02409c41314ce06d2085c10b034202dc3ee887510461ef43dd87c11aa60d442ab819300f21efc6a885c507560ea456482ab19b2204c535801101ad204e3e087bb0166019c4098c8285571acc18582aa902706c41c1c0e10095042e05b87dd10461ef43dd87c11aa6155c0c980790f7e35442e283ab0752036c535810b1a6e0e0c3598cd91592019c64181b110260384553481380f21eec3e085c507520eac06d8a6b0f7a354c2ab8193016e1f744118ac900d218a408583b31a6d0e0e3e087bb016e1f740858d371296208c3de8d5306a2155c3d8876f0e7a1eec3e087bd1aa60d442ab81930b7616cc0a7812d094a125c29d8e7b0a163522085c7bb0f8223143de8d530aae1efc6a880bd8d62465a05cc19302a502de3dd87c103261efc6a88813016e2c842748311023902de3dd87c1016e336449a87bf1aa20ea41d2839f072e02e48fa8adf01c2375c69b82c309c202f4187803d184902f61d28adf00f235ec1d48397073e47d43dd87bf0f8235443d88729153e29ac03380bb8476320a05cc0790f761f042e283ab075202e4535812301b502e63dd87bf0f8235440858d3f09b6237c41787bd1aa6155c0c980790f6202ec1c08305013e040c0918bd30af616ac0bb80bd0172357a05dc9350f761f0405b8cd90f7e35440858d3f09b602ec44287bd1aa60d440c987b1071a2b7c39286e9013e040c1b28bd281771f043dd838704e209b46128c830f761efc3e08d510f622b7c09180bb0e51042e3dd87c1016e336449a88850f7a354c1a8819300f21efc6a887b10b8a0eac1d4810502162f4c04f830506d60e3456f812301c2036c69b8a6b09c209c41368729184a320c05dc5f5158d02de442882f10261ef43dd87c11aa60d440c980790f7e35443d885c507560ea4185893716422a0c2cd84db09ca34fc6878383020a042c5e9809f06d60e340bb808b01ae29ac05b80ba87070ea41d2839f072e00fc8fa40b78f821eec2e083a5070609c405b8c2502ee01245e98105239102ee3dd87c10f7e354454184e51a1e136c69f859b102624dc590830b110a20bc3de8d5306a2064c03c87b11af604140858bd3013e0dac1c6817704e202ec61280491abd2a7e0218045155d2a0e3dd87bf0f82354418587bd1aa61acc3d889350e52204c49b8a8316412a3669f86e9013d2a0e54187bd0f761f046a987bf1aa21acc14e8a8d1bae2a5e252826e951b17d43dd87bf0f82354414e814900f217141d583a9074a048c06d8a6b00d218a458f8aaf0036083a541c5f50f761efc3e08d5106161ef46a986b306a2155c03c83a9074a35ec54681230342357c10881ed184924de185819309d20472455c7bf0f7617c417586a50e21214e48d8852902b065455b444b8f7a1eec3e08d530aae153c5bb80e31a6d0e1649c8814869f221c1c6434b84ba33020b6c7c10f76171407d867281871f043df87bb07520e942f3861f0b9e177c579866e80ff0ea41cb848880f31eec3df87c11aa2030c590831109d201843de8d53073e01fc1c2835106960d3c5bb8cd919060554071886500f206d4535844b100e00ac0148d0f184a0d1c547407f8f761efc3e08d5101862c8418884e900c21ef46a987b1075622ac2d185570a9e154c5bb8d37036a0554071807f00f633646418a6b0d6609b40e980f917a605b439485f5100e00ac0148d0f151e3092403c195152d05b60ca8937127a1f7c3f18807110e2064062838d02da04720e9c7bd0f761f046a987bf1aa2038c66c86b31642004400c83b315d6343c0e9802b1ae922ae3dd87bf0f8235440618b21062213a43d888ab15b2004400c8aeb0bea2a0c39387290dc61abc5748ae295071eec3df87c11aa2030c590831109d2065403087bd1aa61ec42e085b307560e941cb8935127a1f743f1882310322b2408e8b7702aa06245e980f301e234fc04f84cb05e2119c1458a83153e2bb669b80e319b1)) (q (ReplayFast.packedGroup 6 0xbc467e836901ea350c26584d10bd2453a1b4c4e9062206543d8811d1b86370440c82d511ce24f439340c38076022c3de87bb0f7e355403c85c50b82112469c84e1104617dc2fc8d1318520f640238049003e030c5368b25032e11441b480c6904700ec3de87bb075617142e083a9074a004400c80171ae20f64107812b1a2630a40178b248893397401d808b0f7a1eec3df8d5500f217142e085f70bf2344c61483d90766011c00f80c3009234945368b250892065c18884e9152a031a3f2c4130779122618781f08897179c31042fd911e226a07dc5511029030e03c87bd0f7609cc13a8c29008e29b203fc531099100ee3de87bb0f7e355403c803b1a2617dc72e87bd0f7616cc1cb807f002a007c03c87bf1aaa00ec68985f7089a1ec42e283a9007229b413a80fb0d0e190c21c8265018503ee3de87bb0f7e355427280790bee113448e88e711320f2a03fc0790f7a1eec3df8d550076344c2fb8e5d0f761ef42e283a907560364536803b0f821efc2d983970c4e01fc21c80c303a20992061c7bd0f7634d403c8cc50c92208a03fc7c10f7e030c313403b8f8217142e0807f0076112c1ec85e705fa03ea225c07f0076190c03c87bb0f7a1f9c536845104ea065c3df8d550f620eac2e085b3072e007c0098041007e06346148b2517aa17e418784e90d0e246448d893b102e1c9c08f86e30fc90bf63e087bf0b8a17041d4839707b21774244862080ff1eec3de87e714da34d4225807f05fa208e3de87bb1a6a1f046628673012236d203fc7bd0f7634d4411844b0fce29b43e083ab0b8216cc1d28397025606345928bd5011e35846da80290ce601fc6144823889601e422187bb0f7a1f9c5368275032e1efc6aa87b1075616cc1cb801f002601040c68c2917aa17e40478687018e204e48e880b91ce202a3f3c3ab0b8a0ea489b444b8f7a1eec03c87bf0b8216cc1d483970c86192466282651552076c00d8015164a33f48e3844a807717142d9843880731f043df83ab0b8a0ea406c803b0072189a062c27508a203123f2c0f309a2350a3f1c7bf0f7617a438747df8d321c3a225c4d108951f7625283c08ee71c4c225476b8d32176c2f485d88e0b088c707468984463822314c5e11501112e3de87bb155a112c6a1451191ce20a2243c6990bb1112e07a8dd8869717842ec40bb81762dd409b8b4283a7074c19c83331c9d0aae3f2883683a737dc19a8de281bb46b434440bb826604bc5e840b7838638a203cc7bb0f7e1f046a880b716ee0aac03c80dd1642065405d801f0f6213a456a86e30b8216cc1d28397002a004c17c84d1151901e605d82ab00f20eac3dd87c10b8a16cc1d483970022005400980d71b6e06345358bd3011a0d2a05dc2ab00f2074c05d8d9883a71ef43df8a970f821eec05b8b7701c634dc22587bf1aa20374590831109d20aac3d885c50b82178424583c1118a0f643ee85f5126a1ca205dc7bb0f8217141d483ab00f2036c53582ab1aea02d46db87bb0f8217141d483ab00f2036c53582ab1aea02dc5bb8487164200a461280bb074a00640e980170ed6081c15a80e8890f1eec3e080b716ee17041d2848681771eec3e085c507520eac03c80db14d60aac05b8b770b820e945528d75017630940148b21090f2b6c8e442ab8f761f0405b8b770f7a354c3df8d510d621acc57640bb8f761f042e283a9075601e406d8a6b01761ef46a987bf1aa247e466c86b3154a399205dc1b500f21f043dd8c8314ce458a05bc0790f7a1eec3e08d530f7e35442e283ab07520e941cf8397016e03bc15580db23ea29ac59080bb036a01a46af8029184a2a946cc86b319b247e45338d928177171403c80bb0b76104a155c7bd0f761f046a983510aae1efc6a8801f090e34dc31482ab164213a4288410b8326042a155c62901761ef43dd87c11aa60d442ab819300f21efc6a887b10b8a16ec1d4839f15be038466c814f104a20a43ef87e310ee254c1558773034208ec4094629817602dc07787c10f7616ec2d983ab072e04b40c48bd30262352424b8538890f02ec05b80ef0f7a1eec3e08d5306a2155c3df8d510f6216ec2d983ab072e1ac42708629025a06245e981311a9214f429c873d08ce1dbc4a787df090d18a63dd87bf0f82354427087048c1b1384288c1930622042e0908855029d02ee3dd87bf0f8235440858d3709c21ef46a986b10a2202ec09683510aae064c0a487b1029e039c411803d007e1f746128aaf126a0c3c394410b8a2202ec3e087bb0216352429880b701de1f043dd85c10b660eac1cb8011031a132c5e98d3f01e62c8456f84a51cc9144605b85110f821eec05d812d0fce34dc31487c10f7602ec09687e71a6e18343df8d5107520e5c1cf83a5016e03bc8fa8b21062213a42e283ab00f2036c535810b1a9214c429a87bd1aa60d442ab81930f6217042d98029029e309441187dd126a2a3c2fa87290e4e1abc35986e319b21ab4266829115cd1f9e3dd87bf0f8235441d48397073e0e9405b80ef23ea2c8427487058f7a354c1a8855703261ac40a788250fbe231c245460d8f761f041d48397073e0e9405b80ef23ea2c842e283ab00f2036c53580bb0216352429885c10b6614443148029184a2a3c30684cb0e0a34fc0798bd28c531eec3e085c507520eac03c80db14d6357c03483b30c5114463dd87c10752) (q (ReplayFast.packedGroup 6 0x16cc26485d515d202dc1638e25048e0734423894310b2475403f80571cbe08641118e048f9b1efc3e68b96816f2c3c2f383a9072e01fc045825d126e2c1c5d18b1115d602da5d1c2471c512ba62e085b309920e941cb82f915d2175414b82b50752179c3e087bf0f7a0e9410486db15f231446788cf519e62fe431a85f91d012e7620d8e5295f3389416e8dc88f9b1efc3e6917515f129865dc8ca1011a2982575c7bf02e21b9c3758aea816f1efc3dd8b9d02e202dc6084b9d8dce1bac6854b978f9a342c2fc8c08971b06bc4a4c5cb129220e25bfc7c10f7a01e43a08d4696fb1d8c33d8a0a96f3143c3ca88d911ce2582536c7c10f7629b25bbc92d12152dd64a0883903552c963df87bb0b8216cc5924b1b8f821efc58d4b69839a2d8e003917d10992d3672782d31bb92d162e5800722fa23ca5a1cae91cd12c9605e84cb0e252c7667486e71a4d2bfe3e087bf1a7a1b9c6784aeba2ea3082574ce5b096237223e6c7c10f9901fe54e807e9593105411e8672955f05c43a087c10f7e1ef457547cd983e45d4684407f80fe00646d441718f7e1eec03c8aaf15fe17ec688407f82e22ba456487cd00fe36a458e82c70e1a2c5c5688b239c4a396c590c3b106912c762ea85d30f7e1eec2e085b30e260a5c00b84cb0a620fd458e847c963f17e42fd8ca0963b02ac0718140963732f45f185fd193d01fe1cb83a500fe0be400b8da880ff0ea41cb817104be2ba43e685c10b6601fc00b84d115a22c6649b8e68962f1754298847e80ff174c2e285c10b6636d46d18db90872092449b807f07e92bc600b84d095932b245788019066a3692564c171072e0ea412f8e631cda2b242f48b1716321f043de8335163a1d0458d8cbe963b01e458dc67b1c8d2c660b88e6315de39b258bc3351c892b263e6817115d20e5c1d4825f1cda398c1d282f315de2b2457dc3351c992b262e085b30f1224dc03f8ac895df092419a8e1c82f305e40a34ae982e22ba45778afb1cc617c4734878900f22c5633d8e5e95f72bbc578c0191b792bbe574817115aa0ea41cb825f1d3a38ec57d81d315de0b1c0e6884f110223d48948e9495d32ba400c8af10bd23972578cae915e2074a577c5d505352ba66de83391b3d05c62f785ed0bce36a40b88e248fa31f44238417195d205c472e8e6915de0b7400b8dc895df0e941cb8aef16231f043df8b1119ee33842fc8ce2962722fc2384b118f821efc5fe8bff0bee2fca587c5e7161717142e0801307b12c1e2f785e715cf0ea41d29166959f455c0e547cd8f9a17142d983a9072e2b9c2f485f104be10c46d48b0702e22ba47368b0b1cba398c3e087bd159e1914586c741197d2c2e3de87bb19621d046574b099cda0cd471f4b078be22b42582cc17183217dc6024aff8f7e1eec5578c2695f73a741248e3a95cf36a400c8ae695e71e2432949378f7e1eec49b4acf955e2b3a573c7cd1b521efc3dd85c10b660ea41d2839704be005c26882f915a239a449bc93715ce1b9c3728c8e95cf1eec3df8937013e1ba465b4909928624223e6c5e70bde2a0488087cd047a2b9c5798e2695f317dc6104af395e64652573c7cd047a440454085ed0bde179c5738af895db3a7c3148e7c95cf2b8c574817100be0cd45788e1d1c8a172c47688f311de250c46d892d108e229442d81cd226208645768ae695f317bc71d85ed1d4e440457c8e4f15e317541d2839715e12be616a834895ef23d42e547cd8f9a394a579ce7103d635b2578c29b15df005c17c47cd8f821eec339841522022a042f3805f0f992bb63e087bf0f7a18e431b8aeb9a9e308c2fe8d0c95d317142e08ade95cf38ac74882d51c8d2b8e3a2874300751f362e685c50b821f341ef83f7077e2b7e00883d895b72b547364ad987ee44c256bc5cd077d2b5619c8de894bf017c52f4ac98f7600ec3a18cba94ab191452a808f17392b1e61a864518612ab63dd8aad18dd2b0e1238184955b17141ed85bb08261f046308c6b1862191c5564ab78b8a16cc5408436955b365c1fe8e8c955336741fe8e94954f192c3248078953f37c419c8e9c952f0ebc3e64a6394a2298c0498a2e952b023c0488b9a951f0ad40754a8d9a3a346c31a8c62950706d43e087bd1a2a191463086351a2d2a062e985c50b6610cc40d4a6d992e34143238d008fff059404d800722721ffa40dc7c10f760ea41cb86730cda17bc12e42fd82420f2c17e881a94d700ac1368067100d1b1636286d10bb1299e14080d6929f161c3d7494b8b1a132249bcc91226632d2093c12701d104ae01e812a9233119414480d8922b0d743c1486188a6218244dc45b0ab61722343c7b90d0d22660ce810503192216135868490ef1ef418f86cb0e6d21561408236906f1a9423f482986a21dc2411c5dd122920663dc836304d60e32404c5ad0b62104a3f1c4ed0b1611542e4477383260d0c099814e88931374079811c82a7065c034855502a50da634e849908f9030e18884e90b56202408e403b87560e9401d80170b8200440958019018617743e087bf0b660ea41cb836908920be42f486a50c421f8c10384cb056a125c07444498f761ef41d583a50076005c2e0801102562c9406187bf19fa1dcc3df87bb0b8216cc26584d10d5617a438843698f761ef41d583a50076005c2e0801102562c9400c80c30bea1efc6aa85b3072e) (ReplayFast.packedGroup 6 0x1bcc37887870e3a1d7c34d906e83e30ebc23884b1002e3f62007c2d5075e219c0f885cb11da250c423800f039a0ebc2e588ed1286211c1238f85039607ac0088ed4801f0ebc2e588ed1286211c16a800f101b084c0e6400f875e0ccc16a85cb11de24b442d88f311b622fc4768943101a219c02f8219048e003c7c4900f118614040bc8fdb096203fc0b1c163028d230e1d784710962005c7ed400f80be0ebc2e588ef125a216c10c823d120223b44a18929108e18ac0078501110e1e1c377871d039617e431e87610eba1a6c82d48878c561d6c3af87610baa18f4428c6790cdd1f6e7eb81792009003e12383af0b9623cc46d88bf114a1f4c4768943108e017c238913107c612b421f83fd084622c44ac87db0396001c0f5800e83e30b54433906505aa219c1d785cb11da23cc4788327065e0ccc4a188db121e402c42387d3117e21b414781cd00be0ebc11f81cb053a382c7068307000e0e34443893910a207c40048f3902aa03ac0a284810a0211ba433c05f075e213e2e5881b91da23cc478894311b6243c42387d310da072c14781a7000d200e02f83af226211c41f1843b087e12b421191a3118510ee1d7913108e211bc1fd84a9091510d62e591091215099e21d85b108690986130839304cd1ffe02a87fe813f16cc2e284391d3236d447a809e900305945cc47e7813e2a9c49b47cd92b2219a38bc4a70fa1027e04f87bf0f762c3a36dc5cb11e6236c5718b1287571d8c74242659cc639a472e8e6d162a1e2403c41d980fe1efc3dd85c10b660e941cb82f109961c5a0e9c6b71a8105c615181a881f3220440140bd91b6200205bc3b11cb501fe07c81d904ca02dc03f808b0ba617142d983a9072e097454e81710bea0eac0e980bd08722b743e686db11e91f363de87bb196232bc6468741169a38ea0e9c265153a05c42fa83ab016e01fc04585c10b6617b454084d1162e074a1d5cae701f1099607c81d9075602dc03f808b0ba617142d9843904ca23d458e86db96462b6a132c07f07562b742d985c5011610e43de83970752099465787bb19622a7436d874118622ba474a46db8baa0a6407c81b10db50eae07c85d507520e941cb85e70bde17b4573820905f246f204fc7bf0f760eac897809e87571b943758cea81f303e42d985c500fe022c2f784390bd62c441d58b1d11ea2c1472e43ab81f22c441d4839700fe022c2f782630bd62c1c07c85ef0bd601fc1d5824f1d050eae07c80b7162216cc2e2807f011617bc21c85d3160a23d45538b23153d05c603f817115ba16cc2e2808b08720ea41cb825d016e174c3de87bb074a074c59188f5196232bc72e87410bd23a9c1798b1e81f302dc03f808b0baa174c3de87bb0b8a16cc07c843907562c8c3e685330ea91f3603f808b07520e5c12e8add11ea16cc2e2807f011610e457543ab8baa174c3de87bb0eae2b6a07cc0f902e3179c72e410f858e0a6a07cc3a9072e01fc045825d021e03e40b88add109e17d405b85d30b8a16cc21c87cd11ea2c7459187e682e301fc04585ed1502393458e83351d4d03e605b83a9072e01fc045825d0ba617142d980f902e210e456e8b250f9905c608785f507520e5c03f808b04ba02dc2e085b30bda2a0471c8b17048e1344585884e81f317d41d4839700fe022c12e85c50b6603e421c8add14aa1f3458e88f481f301fc04585ed15022c7407c410f8dc605c42fa807f011602dc2e085b30be62a0458e81d3162e14c4268810f028d05c637185f500fe022c2e98171103617ca0b8c07f01162adc58e86e301f202dc29885d5235103e62fa83a9072e01fc045825d0baa0eac2e283a501f20a6c17c8b0b109e28e40b8801301b128e61238e3a82e3213c3df8aaf02e217dc2fd8a3882e32abc0b887bf0f7a2e5c5304b15962a398a588c5eb0b8a17045884b978bf21d046074b838e3a1bc2582c7c1160a2e0c2fe85f91a012e0e3e087bf1a5a17ec6814a55960e1f9e2d985c500fe022c21c83ab01f22c2c3f38a550f9a2e646f781651b9d295605b8629075601fc04580f90f821eec5c18a551bd237240b28ba097070eac04580f90f7a3a746f88dd51d2e3a340b28763173d2c9647a8b238a620fd258fcc8d0f7e1eec65886e719592c7605b85d50ba62c6e3de87bb0a5e1d52497c90f125d251e487894694732e0c0468a388f9b1f043df8be1195a17e465540b7816e17c43e6801b16851f3605b85b30b8217c426481d90b8a17ac72e85c10f9a2c4600a83d8961f2c746944afb8122024c51840b780fe2bec2f68add01160e5c1d48265016e2c942f48b0b15ce2c1e72e884f8f7e213a582c7c10f7e2c1257dc0b7072e0e9417985c10b66132403f808b0baa174c3de87bb075209743ab8e6d1c4a091c49b8afa8fb314d43aa40b780fe17042d980b70bda17a456e8b07094e132c5738b0f1c4a174c2d985c500fe022c21c88f507ea140472e8e5b07621f640e481eb002635aa587c07f15ba022c1cb83a904ca16cc2e284390f821efc6558cad17c217e472e4b0780fe02dc2f68add0f7e1eec38982c716452bae3de87bb196232bc3a08e6c91eb2e7473140b7816e39a2427cb1b163e2f942fb8bde816f17042d984c900fe022c1d4839704ba02dc56e8937058e398c7129153109e220447a915b1cb52ba63e087bd195618d46574add848e2b7205bc07f0b82))))) (q (q (q (ReplayFast.packedGroup 6 0x1af44a0d07312730ad447649378bca06fa35ec62b07622a1446191131192172c8b2912b23262aac02f8937210a1c7449c91310a0211a435c86bd0ec20a343ad87870ddd24e61fe8f450bca206c2808922926f017c34d85e3124614043ae8761125224b640d8f449253089c1fe864092470f848b5892187ee246e24083c2830306048214919882a0f7a48ad16508d9243e1e2890187ee0efa47cc3fd07bd06060c0908091e33cc416388e08303060447882c71e6241ca47bc5fb0c7d23c6111818100be0ec48c985cb22262aac8b291151192086411e907f11e21bc438e82a920ee423435488f385720a62478c223076212c47ee90730d520a6414e8b8d001623be0098ed891db1aa414c48eb853a0a62474c50908e1239e89583e28303060484048e382aa03aa470c6f3147211c20c0c18105ae088c1d88a85228a0a340d7800b1db2237e0098fdc8303088c02f83b10e7a06040c242fd89ce0bf20a6c1930299236e0c98b528457064c115436f86ce0dba401c44f14d5030e0ca80c281f7138c07d460d8aa218320ecc80303b122163dc888482570c8409548d995fe01e2224c195089120a63da8828859f1efc167488f8f7e3622394c7b70e511c9e3db87268e471edc3914151832605420a7c193029d052e0c9814a8f2b1ecc3ca47978f661e5a3c9c7b30f251c963db87248edb1ed43b640c9832e0322090c1950241046e0ca811a823b065408e411f832a047a3b7c7b50edd1dc63da877087bf0ebc1ef43e1875e0f821f1c3af07c51a163dc86849057223c41548cf91ce2362440c8e7119d20d64738834800f22040034871910221c2408c88110211fe644087f88fdf22043f747f791b61fda45ac91b116922b648d88ac919b24e446648c79272231a44ac939112923564a688d490fb253443e48d392b2234a46ec90f1245232649689008feb24b43fa48c5928623e23f5c9430fd5230e4a08920917f250447b45cb91e6172a2d5c8e90b5522c647185aa914b23842d5488b91be16aa444c8dd0b550e36445838c8faf22241c640078fae001a3e3c7c7000d22663e0807f0f7619b2448c7b50ae61cfc2a48b7888db0ec42364471876211c20b9c19102e505d60c88174818f065c0634177832205da446c58f113121862c2886091071eec4a7487f8f7a245243dc19f14cd03160cb80c48ee7152c3b9416d80fe05b2436c7bd23b9219618d91ec908f2a9c69740db833e036a06ac19f01a9034e0cf80d281b3067c06c40d7833e035a0b0c19b02c1200e03f914e831b06640c641898332062234ac7c10d291a4e3e086928d231f04348468f8f821a3a3e9c7b921fd1e163de87848e771efc39d47af8f761eba39cc7bf0e711cde3df87368e6b1efc39a47338f7e1cca0c3c199030d062e0cc818a8f5b1eec3d647ab8f761eaa3d4c7bb0f511e0e3de87828f031ef43c0477f8f7a1dfa3bec7bd0ef915360cf891888770d64432429f8ec21d720c0c223075e172c4788327065e243c436828f053e0a8c21d818120fd10ee1d785cb11e2243c436828f053a23bc496890111e6236c45f88a511da250c4948333065e0c9c80c908d0d3610ec23686f30de211c424087870e36140436e846f8b9e1d7a21dce311c5a12b425484b11fbe10ec280850302f23e3c120838d0fa62234320888f12aa1dba21dc3af08de44c4401854d04821f4a0c0c3af0b9623bc496890111e6236c45f88ed128624a411e82230c560aa425484b1108e10ec2808503110e1e1c3778f8d04820602439c679082a19c23e9c3f707f21f4c40cc38d0b56337c44647d3954a38d20c0c7b70a02421470f869b071a1d744468761111e190447483f9030110ee1d785cb11e6236c45f88a50fa623b44a188f900be44c421d83f91192231400388e7129a002c0d3888b11260f243018e1f1031211e00b8fdc9073140440dc1550289003e007881b2142428c82490a50762079411185cb11da23ac4a18941108e20e48a881ab05ba002c7f180131dc5206e16a881b10e62c8487790ed0446079449b81c7000621165ba884490e7206c16a8b2120c1206e16a9051103643bc876822303ca230c001885b94fe06aa40dc2d50762172c10b881a85531bcc23887870a02221a007c3af001e0aa485a904d03ca46541d785cb11da250c42382471f32072c16e80171fd10aa602f83af055242ac82582230b9623b44778943125a211c42d821922a2091c16e8f95002e3f92154c05f075e0aa44398223030921ce02f83af1bf637f42e588f311de236c49688a5117e216c10c821d044a0d2416c82cd071a220c4468959111e21ec474833b0a1211c42379131095a12a42a683f90b550d261d783488553017c1d78245048e411c11185cb11da23cc475894311b6250442388f91252229445f883914aa0b3416e81c3035606a400582a91f2e005c7f342a9867e0ebc44884710a0a142419d887f10f6223c4ac896310e60aa438e86010dda1ee43cb4891875e12b425486e90c0a180422683c911222564458887b08460cec28483e294ab091c8a881cb1f2e078c0088ee694731e1c280875e83e3220c1c6400f801e213c0f8493783ca4562427c3af05aa017c427490b871a223c44648c385aa079456741f185aa0ebc836906b20ce0d2431582471f0e0b541d785cb11da23cc199894311b6403449488bf03e214040bc8fd90962) (ReplayFast.packedGroup 6 0x12a412483f703de41544118ed300be0ebc8c99113232a440c88a81e7043208940f441ef875e464c88988c51212445446481ee9763217c10c475b862220623acc75b0bae1d62590c24900be0ebc88991150432172c8b29193121218dc5d9865095ff4164561c46700be0ebc1ed873d0446464c2e59113150a440c8b29115228a08641238249153e2b0c57f800f0d522e8c7e180111e092bfe77883d716422e12561c223075e017c88991150432092412384b11f52005c7f94a9f83c62ada3c8c1790f22410a011c41b049e464c2e5917922fe008c04c479180be0ebc11185cb2226445410c9083049e3e3400882a91db11c867c6801111e117fe00b8f8c8833093c10c43cd849e061210ec50508320f8a0f7c67b07920f3410e822507f607ba1e6c24d0f22193a1e4c67b00be086431e863f06c6090c2a9834503df0fe440c88b10e420f342ff860103de0f22478d07f14ce3b62406c3df0c9218fa154c00b22fd0a7e111805f053d06062e5911322564454464887282f306042f3862b110e23c40bc82a9075e20324a5c2dd03990aa631585e7110e05e415483af1296203682382d51019252e02f83af2226445410c824715862c420bcc5e70c560d2c443805f075e088c0bc85cb22262a14258912b222a23248a2821910e6091c1fb8823176a005c4278f9091e3060482185e70c560d2c44382230bce0ebc2e59113150a44ac88a88c9228a21cc1fb8823176123a67989046901b464c881880c916b332c4ae42a980be0ebc8c985cb22262aac8b29115119223a410c823d048e0aa47c18a9f0fb5221e35488e085b3091c0e642cda20e08620f4c3fb07f20b340e681cb048a07a440c42cd85b20b3440c41798c56179c11183af0b9644ac8899115119221cc1fb91650bba23c41d7822323262aac2e591652226232402f9115043208f4154862b0bce44ac4398a85228a0f4c0bc823d0bce119c37186770ce21e1c4a5861b0de6070c5d98c1485530b74154487380be21ca3cfc8b5116105e61e783d70446179c315805f07b610541f185010a12221c3cf843311c21aa434d8bb502f23b2c80d81e315fd2ed67fa8ec31fc2078c0b84bb387ba11c25d8ced920e6421400582a3035d2ebe2ee8b85077e13ac2b085c8955f13bc39b4a9f8a0211c2478cb21077523862ee85d886930a8c14741818c56190c23383db0e7a060400788f10d520ebc8c98a85220645145d18a9f11c22abc1a482471fae2b0e00b8f8291c30ebc2e5916523262aac31582dd11c12a7e588801700263e0c769824703d64652478ca9f0d520ebc8c985cb155645944784a9f80be0ebc54f9055002e088c5618fa4975b078c8ca4ba383ca088c8a881a9052b0b1c14e8294853f0a7c5d0c50107c12e7e11181ae973b091c10c4b998a061e5a14fc29f0c812e5e8b2912b0a1244c44a6916a971b222c5bcd1b10ee52d362f2821b169a2d4e0ef81ba969b0fdc31b83bf078a180a48ac9150b952c968bf886f051d2c86240846c963f13f40744b1d87be0f8c1fd83f90a0a206258bc5e5162710441e14b0b86ea0632575c0b500e921461d88851002a434c54291451de24164533c22315b52466240829d0db921461d8862b14ce464c2e58aab22ca2bac00d8b1111d24014428821d044e089448c81db1e622c2c82382d708e220e478e491990a2089410e8aeb16220ec42e5916523262aac315805f16160ec48c98b110b9644ac55588c50c5617bc16381dd03be2c5c48c485187622bac889911500be086411e8b110762444c46485cb22ca464c55588c50c5617bc58982c703ba077c4288b178e3a0d2c82d485190a21bb2589c3b105512c462588fd692331bb430087870cf218dc48c866c96171bcc37883670e3a11c42828b0a961f1e1c33b4b0b8e7a1bcc37888e10f661e5c390869b12c6384c4854b07850e2b2a575c3b1150a451488988c9222a172c8b291931556017c1118219047a2b6c575801b002a0ec476182a9058e0b5c7988ee095d70ec4542914504462baa57fc34b15fd2146300878710a12bfe199817120612bae2588adb00362b9e00a8ec295b707b455bc00b0355299e82a822300be0ec48899115043208f454291451192172c8b291931556299c00d8015153e45fc1d8800b05523b9c557c2c71e612a7e2588fee94cf17bc5338a9d858e0a340ee81df0351299e31585ef14cd2a061f191c511d129ae28488e9238a44c23e1c7c3228a23ac0d74a6786964354151886900160054776487384320f7c31f823d10e529861ad878494ab08f433c8670947302d400487cb0fea01d24acc2a310d30a3c43481ae92830ba414d492385d23cc238fc00d03550d2e34d834a8303060484046bd8e3a0b2e8c98aab0de1060683f818105961a0e1d885cb22ca44ac02f90150a12179449142cb8596420a20bc12301cd0b2e35e82cb082e2502281c8e512c1105e1d891931556105c38e86f105ae3f7220bc3b10b96464c8b28aab0c563f7484282d70d362382165c9410c561af41d885cb22ca25641d885cb2256017c1ef916508e2140454288c3222623248c98aab064e0cbc0bc82cb0e3a1bc4376828d0f0e1aec3b0875a859711c428185050a02388c70f90851f1a1a6c20b875d0ebe23843b08787059618ec37686830e3e20624acc46d129b12044a6494f82aa021a4a6c3f7128717941e146bda106)) (q (ReplayFast.packedGroup 6 0x4652606c76f15160712236c4b108d9302e5bb88a1222a017c20d824f0e431c8410c42db848e0b6a604c2d50395301e16e81ca980b03640424b5384362d4a601c27f046d30063b08bf497ff1d7c3ab855d17a52ff66c88d8f07592fee6f68deb07592fe68c0821897ef0b541474bf58e3a1aea5f8c219043606ec0ef81c885b72fc416d4bf388ba2b2a5f8c1df075e465216dc05f075e0b6c0dd4bef844e06125f6c6a905620a625f5c2830d252fa614e81bc82f30b540e581df02f1212e497884a82f305e40de4be7839641f25f2c8ed1e620ab417c48a991521e5a5f1c5e50d2e0a1c14181ba97c3052403b4bc1890214048b5487b88be21ea011c22700e9003e011800f00be0ebc8899193222a22845bb910317820864390841b1f06006400b904312963f5a5e0c249049e3e0c00c904297632ec4453472187be18dc32842fb90be2442011c00f0046017c1d786e30446444c5429115114223248a282190492093c40683f717420bec00d8bc085f71c847128e21092e0bea5d0d07d15b300647d14a6b892e11ea474c3d71709003e474800f00be1b8c00d83af2226228424b86a708fa2e8453542fb8bba1a9c17d8ad897bf44640d54bd58eba1d5c1bb888297a70d5c3c24bd186321cda5dccbb901052f0624b8a6b8d4e11f423d83bd0a4a29aa5dac6a708f52e861fb8ba091d3003c011905311d2432254ec2a9108123a62f78223176a1aa447490930546017c1d79113150a451c88a9145227a0a3c10c823d15392eee00a8eea976b17bc31588e1075e43145428015228a2c865338eea91d318ac2f7834b21950bee23e847b09da0f3c45d42f785f60e4417b400f976a2c840079059075e464c8818bbb0bce23a25ddc62b0d4e0ebc8c9910311c223a682a8bbb05ba3f5c00b88e91f052eee0e581cd03d6091c76980111f052b6623e83bb0a022b625dcc359046523a612381cd058e0b544744bb5801e008c8294ba3826e026a590c00f20852b0e24a83c091e307ac0e548b9892611f214fc5e1092a0f0a007c00f158623c4111805f075e444c88a8219048e2a148a291932206232445086a70dc622e4008801317463f0c3158b2107ee0a7a5d1c2230432091c8a88ba305ba0b547b748b9875e444c02f9115150a45148c99103176a005c1118a9f1d8622e47764bb5844608641238a9f1d7245445d182d51d6123c602f83af22262a148a288a10d4e23c41f08bb38a0246a2478c6a70dc60fdc47880131643125c23d83bd08fa160c1ea84d0909f125c5c2400f8446008c02f83af22262a1488a91450432003c5908a9f048e213c7de80111e012c86427908a801f088c02f83af0046444c88a8219150a45148c9910307b61cf483e800f153e091c3548ba31f72004477e4b1d85ae256257fc6a70c56179c2ec4ac38d4e0ebc2ee84972226228423e850122620fdc1e148738d4e46da427c3af150a451431585e7110e179c11183af15862a7c88991151142232443983f71046213c7724ac38bce088c02f83af2226172c88a88a1119221cc1fb882305523b6a54bc3c114d713b426848bb8a3214942e448b985ba4542428c63d07f7467c54243f9892e0ef21e4d145153d0cbe24a847a864f1a9c23f4307819a0202150c05f03cf0ebc5a24179853a0a3a08cca9707bd008e0f381790046046210ec4570d25008e1d7805f0032006c00a8f831fae008c7694181a38a45aa08cc1e720b205e400a801b0032087437181e710a20464113821b0bd6119c3158887030229ac0fd8f33200a0554126c0870102103c06c41fb8bd60e4c1d0825503f6090e17a81dc8303086c2ee86e307ee18dc1e183bf09e60f3c26786e31e66411c7eb808505ae153406c8cf107260e8417a411982f221442f581e702320fdc1d7818120b104660bc88510bba0f0c2408179002a006c00c821d10a217ac0f3805f20b237fc7018ed304863e0c7eb862b110e11b482388b91176230416b91ff222a2284438828f01fe03f410c832f064e0a84049811904822c72121d05920b60896315834a843b05e40f3801b1621079e0bc81e700be088c1d785cb2256444c4649115043220341fc83fb07ee090c127824d23560874542914522ca0f242ee8823044a12a42588ac3035606bc183833f1032006c6e24ac38016006475943c980be0ebc2e5917f00be088c1d785cb2256459488988c9222a086440683f7049e0f2423882250a02173c2e8875d0ec218f433d80191f490f26005805f04460ebc8c988c50b9644ac88988c9222a087425480152356359c1e48eec950319ec30147db8d36176c2ec44ad8a122a020f3c17910a217ac2fa822300be0ebc39e81e7095a29ac8c985cb22262a14555912b222a23248a283e107be086431f86410a0208f41b1826b08861d841a286870eb2244c3c391b90de62a7419d479185ae0d22256c4b103de17ac11183af030318ac0c041e782f221442ee8223075e0fdc0f385cb22ca089648d846c83cf12c40f381ef80363fca0f3c4b10bd6017c1d7862b110e0d2c8898a85228e44548a2913d043208f400d8fe1153a3f841a48ff482f305e43c88ac315fe079c5908249075e464c881894b03dd079e25881e703df017c1d785cb22560f7c1f0841b0a0214243ed8f8283d3017c1d7867b2326172c88989092256232432783e10c761e1c28087610eb1079e7018dff095a) (q (ReplayFast.packedGroup 6 0x16ec731866f0cda10bc6d48057047a397c1d89113222a086411185e51c091c163828e808e2f015c04c46db96363a42344ca5f1cb516ee52f8e5f0fb21c5c36d85bb0ec61cfc73d45bb8db61c5c72f8a5f0b7619ec73b85df0d1116ee3ec86db14be1cf401d8bef0e2e086c72f85cf0b7616cc1d483a5073e0e5c31d83f7044e2ff41f98a71010d1cfe2f186888db71c5c72f85cf07621b6c33d873f222623245bb863b07ee0fc420a82130ca11cfe3ec8e5f0db619ec03c87890e2e1d8c39f8e9f0bc62c6e1118e168e7f19ec03c873f16351b6e2ee86da95ab00ec3e087bd193e32ba36dc7d90762397c2e8807f0f7e1eec56a86af07561e2436d8e8695ab1c5c72f8e850bc61c1238bc7d914be397c38b80790cf600ec3b18c610762174403f87bb0f7e2b5436dc70f094e1b6a630ce770bb639ea38bca5f1cbe1f6438b8bef0bba39dc33d863d0ec6178473d4bef94be23243ec8e5f0f821ef488987410bba282c33d8e768e2f2b543ec8e5f0e2e2c6c39f8641119232d258dc5d100fe1eec3df870f094e1f4238bc5cf07ee0fcc28083b10ba201fc3dd87bf15aa1c5c3874ad58fb2397c52f873d15aa2c5464b83b10f12178474f87630bba2146743867b10a12c5603c863300752b5656a87890bba17841d54ad59cfa0ec456a43ab80f200ec33d83aa95ab2a1460e919f1d0e19042ed87631d3d1f662e887bb0f7a173c3ec875514be39fc72f83f307ee179463383b1183a17747454aa98cf6273a3ecca5f0ba2173c3de87bb0b7616cc3ec87570a751f663ec8e6c8fa30ec43e847d98ba2173c3de87bb0fb129ce25887d094bf1f7c56a85cf163639b23efc5cf0ba214c43ef8a5e94db02f44204a5f8a620fca3efc3b908f919d620583f08c53093c5744265849e0f7a0f4c05f07ee0462065c26503d2397c72985f50b8a17042d9862907ee0efc1ec8675082a10cc64280cb1cda021410d8ac88ceb440403f87c10f7619b43158e6d23262b244628223169a3812314c1e91ca6440403f87c10f7618a4336862b199a39b2314ce532202105452f426583d2397c729910104ca105464e83fd0c5232146ce426580fe1f043dd86730cda08f43158265155218a68c98ac9118a2d3433a426584ca334c6ce426580a62fba0f4c5c50b6610c41328e531cbe18a42fa85c10fbe0f641df83f70f821ef458a8e631a1a07a468047df8f820ea41cb8b151cc600446d4826308361f7a0f4c763154e07a4736426584ca399236cc6ab14d5099672f8e5314da099411186d91c09099602f910100fe1f043dd85d70d321a6c88988a104ca19b420a8c9307c509962fa826494db394c02f91010c5201fc3e087bb0b8a16cc53985d72226445410c823d0cde10c45368e6294e71efc3de8a7294db17d42e285c12226445410c823d18c20f645364add95ba36d2642c05f075e1ef43dd85cb225632141f142cb85ae0b2a633c3a9074a0e7c1cb8e950446386233ac6750446089c6c247df849e32aa314c6290fbe39b2576cc671cc91f7e3de87df0a021eec3ac4901926648143ca47df878a240466d8e528c530f1439e8cb700f2397c664873f0ec6243c66c8cbf078233742e5912b0c5244c473a4629997e172c895914722be120431487df094e11ac8988e6e8fbf01e403f87c10f7e1eec69d86e50fbe45ac5764cdd8e7a16ec2d985370c5239d466dc05f224d33663e087bf0b7616cc6a28537092e0f02664c7bd0f8232dc50583c51cbe2a148cf89010c7532de7298cc91cbe17dc33d86350ec632dc39f8cd90e7a16ec2d98cbd0c5214da65bc73d0b7616cc66c86290a6e32da66ccac91d2d332672983af0bee0f146648e5f0c6e3332669c3af199b444c4508ae3226133263df87bd0f7635546648ccd19a63a443c48ac91d19334e39e807f0d4617645648630999b1cf43df87bd0b7616cc73c85370a0e352a664c3af12020fee1fd864095930ebc57b911310be228457187c10f76017c10c8ac907c5331e20a8672998b07940e44cc1815a10ca1efc05f07bd2fa60e488fda2f623f25d8c1df17d10f7e5d883de997f0ec41d78e6f0c5239d265ec7bf0f7a1d046a54cb78f7e1eec5718d4c996b0ec48894cb180fe1f043dd83a9072e097c12e842f0cd91bb638e86ec96371a9c58d4cad82ca026a654c2510391326612481c8961b1f043de8b0c96ff1ef45bf86471931239e473885c994b09240e64ca38a0e11c2650c3af0a0e1f4264fc645197d1bbe377892f228d32761d78a5e9937017c1ef4c998e8232e2575c04d15d528e60268a38992f39f43c48e7e910b3a2c3c48e868ecf09ac4428913123a247c902890b11ca1d9c3cb4c95a32623143024c9395c639b2648c41b1b51323e12782491b452b1e3e087bb158d06161248184990f1b844af4c858a021d62641c38502412ace559838c98d7017c1f14c678e3a39a2630c24f002236a2563cc57158e30e262bcaa70f821eec635864718dd29b63e087bb14da2a9c64f8645194931560288218986b088457b88430e3d30a66148d7103ca3592614c1e303da38a255cc3a9074a2ae2613c66b0f5d309618c8738984705841aa80e898430d6411b4c1f84fa1a4a60ec67b07f618fa60dc41b049e1c8260cc6a70a6611f260bc71d0c011c8602f83af222644544508b770e41305613d80da982716bc1ec4c119b9e37341d64c0f8492) (ReplayFast.packedGroup 6 0x22148c98a850c42440c46181df086e0a4c16381c71c722a6c0e782330db630da21bc16d08ce1abc3568e911cda1d8c01c8d5b0b761ef43d883a9073e0a7414886bf0d7612042708483103245bc1828237086e314a560cac102da396c3518e6d0d5629ee19a8a7a910b19ec4424a7b94f63922560c03b1cda05b45608e790ec639ec34f83351c812b060b68e6d0d562ab40b686ab0d3a00ec736876312ad2ab619a8e4695231d8c74b4a8d8f821ef458d8cd094f71e247264a71809a45fa492c62d0bb105b60b68e5e91571eec571874118f920162e285b3014210e20b6c16d007216ec03f85d90c5a398a3e4d165124905b67368ae30c8639b401c85bb00fe1f043de83a9072e2c242ec8a7b100a22ac12f816d0f9229c442383eb1972191c6a34847908e2b52538ce6d0ec639920b6c64307520e5c58488051156097c03f8e6d0b76176453d839f046605b456382231bf209243a08ad4900b39b458485bb00fe176453d878907520e7c54682330db605b45388763100a3a7a538c7bd14e231b2546ce6d14f61e2432180390f821ef41d483970f923a7c3b18a8d1a8e0fac4238aa115a92a3632180390f7a0ea41cb867b0c8e19144428a9b04be32bc1f58cb894f7190c01c87bb07520e7c1cb80790076064431a83e707d234ac63e8aa7046632ec3e4825f15360eaa53acb0d00f105b601c83e707d605b24a4c60316a618fa47ac40b104523660d880e8903b1aac23f47e7844e31523b3d193118a2a023b2cb3901e229ea382cb2f01e629d2314cb67025e2efa2e0cb2902662e4a259c4730a710f7e4a982078a22053a0ecc151036b03143f0882683232c540da416d8f821ef40b68c6318f618cc63c416d84361f043de910d1519032e18884e90e4e1a1c370893a815307ac0e4409f85a60a3a01cc0a90072394c2dd83a9072e032c04f801702da08f412f80ad113218ac2eb805f0436086442c910300fe1efc3dd83a9074a0e7c1cb81911c5230440e682c705ba1c44743419180be086c10c8859220616ec03f87c10f7e18840ef81c9032105b605480390436394c03f87c10f7605b4337862b159239b20c8cac91c7505b60b68e531cbe17142d9843115a21f043de81d9195d05b62dd80cb1ca6017c03f87c10f7e1eec20a86731cba18840ef8e2515a2467204fc0a90072086c729805f0b7601fc3e087bf0b8a16cc1d4839704ba10cc0b6819104322164881809f0c42077c5488ad51922397c0ecc3df0c6632aa04fc5bb013d02a61cf83a9007208cc2dd8a9b013f032c72e40398b7617142d98039015207640658433013e06ec54d81d11b623a040b688f50c523a0a04fc5bb03b2032c00d80a9007201fc3e087bf0f7617042d987050c4207540e8809f1e7e134204fc16d0b8a16cc21987bf0f761c4c36d87e7013d076605483a9072e097401c85c50b6610cc0b681911cbe36a447a8ae88323323c56e40a9807216ec2e085b30032005c00880cb032206fc054820703b21342103c81d1cd20e941cb881d05f223643de8e5f15f218d467a41918b7601fc3e087bf07520e9438282070c4102a61d283970032005c253881d05f2064458c8ad103221f0403f80170032129c40e8b430f7602a433744379d22089c6cd4191802e0064253881d16860e5c1d4825f015a2264054c5d714d500e62dd83a9072e10dc0df80390032005c008819104be02b405488990bae1d9c25384b30ec91d9e2e083a5239201fc3df87bb0b661d9c38884d1172231dc6398ac118a203c43738dd88ecf0e941cb82b505e1064601c80110b8216ec3e0807f086e06ec1d280172392032c00c81df037e1eec4a48ad10c8619bc33985d70c5602ac050819103b30ad40ec41918b8216cc1d2839709a20be40c8876594d62d0a0c8c7c10f7e1ef43dd87b11722291463b8c7518e631c45608c5103220dc42c0845104ea13a418891af01e21d9c3b28ddc9293394c02f85c50b66086442c9103129210c45638a91839238ca4a4c7bb18721ef461b807f0f8219bc339862b082a0f7c3a0911f1d2910de21b80390b7601fc3e087bf07520e9400c80110196081c3108e0e886f394c1d785bb00fe1f043df87bd0b8a17041d483a50072006400880cb040e18841ec8c291ae22f6c5ec800b12922a442528e8483d32a7454f40398b7601fc3e087bf07520e5c065803902da09740e886211cb900e62e285b3086616ec0658e5307520e5c21b82631b6a3a0c47a8039155a07a4042481d80fe1efc3dd83a5072e1c4c40e870e989b01546564721a2f202622ddc5cf0f821eec03f87210cde19b42dd85c50b6633025f7c50d224d2a363e087bd15192c6e626863719ad10de2e285b307520e5c21b8263158d1c862ee8720960b074412f49498d6625240d647218bca1c8255cc7bf0f7a348431a8c648e432ae43904aa380ba0f8a541cccb11491c862e885cf0f7a1eec3ab85e5073e0ea411985bb0b8a16cc2188e5f1cc61c84703822315462b1a538c7c10f7a2a0a390c5e51cbe398c3908aa71c0a017c1118219222a29c2541c03b0c8a3202538c5bb2202444a390c5e5073e0ea411985bb0b8a16cc2188e5f1cc61c8462b884718ce18e43b18a83076a0ee45828a908e43397c3908e62886b10d457947e9849e1fa400c8db294bf451c3ecd13d051d1cfe1d785ca8d130fdc04445bb8d12173c3e087bb00fe)))) (q (q (ReplayFast.packedGroup 6 0x2dbc32d8b6a952704bc2ab8bce94fb06640cd819d152604bc53e4a838f6e0c442748a830e4d32be2e383a70c322b2a3ebc0c70fc21f5a656c2eb19571a9414d4ca7844206aa5cec0571739207e2c184ca8277207c09d4c9f849e1942392c4e10d621c9264bc13d0abe0582649c7ab0cfe1eba648c1110b1e0622647c4d90aee16aa642c31f0d9e1cea640c28101b531f602a80068943126c2508078895b01742564c7ba2d206ba63bc3f308a60fd263ac55b082531ce462883a98e3179489a4c6f8b2a1eaa636c55b10ea116c5504c67964614c42eb847e98cb102c1f74c638c5e1d7a3d8c3eb07ca2a62193c4530d4e0eac35383270f6211f2630c48d1709315e24784bf08f1314e31683f485cf0b9c14d4c518bd2238261cc5670ef930de8898b7715c1309e1d8915496ff309c5bf471f84521c7a613c19f0336475c6134c298f361852613c0511b1930462648114981b067c0cd91d697b7066c0cc813e97b3395c2988de4977f067c0cd8080975f17b435185d897231d8c1fd4b7f80be39425b3c58106e205d25a1c3510edd2c6e34f82969633067c0ce81df0052012c6ae4b15890203b2560c29d01d928c622c8ac094370ad45a344b38ab2160c2594239946203c450d4235846a0e6c11c41b787420e641898237036d134e13a84510d0d133e26985af099d0db62df84c884f313b42644177811a0db40bb41cf862a09e40e7820e961b0c443924b098b2a0632582c50b22d52b5e2058ad695f3157c29d4af5845a08bc01d437786ee163438587ae95df17c48f84aed8c5a10bc1f84ae989de1cca571c48101cd2b760aa813e95ab115c3474ad19f22426420d909095930df42ca818a958f07e42ef831f03792b0613d80a701ad2ae627c84f510e92ade3ac875f0d361e12556c66d154f19dc13e8aca9543160c03c84ed09d621d254dc1910b1621d42758078953317944a183f3077e13cc2c2855908aa01e244dc58311352a4633d863e951b141c8b54a7b837e0c6c0dd4a77816a00ca53ac4610d29255e2b08078925f06ec1a981bc921b16443d648fd8b22309a45dc4c108fd22ae2c2858b08fd226e27681fc9133106c1f1488f925e2432442c375022221462c7818c8ffb106c1f187fd0135211e0fc85eb0c4920160fc81ba8fd3066c0ce91d08fc7015c00347c18d5611ea3dfc4570cbe09f434a47bd88c21a3a3ddc58f030d1ec6275878d8b1601e23c5c5ed0f361c3a389c3af22411b6e3808bd08d8f13bc39c46ad89d611cc266467f8c56179c3ed45a98b42169c2d4874106ce303233ec4c50d4611ea17fc323111d07161b082ff03890c2e18586b30e4919662c683770e161eaa31dc35b0f05182614480da8b9307ac30288fd0395171632c86928b772b2c34987830c1218ac3ed878482bb057407245b389fa1cea0dcc5df0371159636383570bb218ac3c1448387a6189221bc52f07e510d635091be875b16e42db85ad0032134426586a307560ea42af856508f90eae2ad856108f90ea60438083050203621d2c5b702be0e7e249839781d6039c18e91c8807300e45d7435f807222ea0fec0391135064601c87e282db00e457a40b780720d7a03cc0390b9100ee1d6803980f238fc01c803b0f7a1eec3ac853522ed01fe111817080f300e401d862f230500ee01c816d0bae1f043dd807f00f219bc65887bf0b7600ec0e88620807739b419a8e3f02da1a7c732816d0bae00e403c86ab016e1a9434f8e5f1cda2b8c3e087bb00fe19bc11e8899085e1efc3de87630076444c88a8e5d1b522bb402b8d4f197a086431b83e504362ae203cc16d1cda07f434f848303fa0e9401d80791cda00e43dd83a9073e10d41cb81910cf618d41d58437046631bc1f288aa886f05b434f8a771cda2a6c5774435954e0eae56083b1222644541cb816d03fa1a7c1d2803b00f239b401c81910c6a315419a840b1b150e5e0b681fd0d3e2ab473641fd9cda0e9401d843700f22b041d885bb00fe1f043df83971d1e064431a83ab0c42077c8898af7222a210c21a82491c6e2a6c0fe8e15156e35d221ac03918aa102c6cc43979cda0e9401d843702da0ea41cb8763066a391c3528e910b662a8473683a5007610dc3b18ac1076205b42eb80390b7601fc3e087bf0f76330c358871d086a32cc74084150c3e0ecc1f845b3874a00ec73687630fd110de5488e8c874b39b40b684370d4a2ab47368741074a129c7368ae30fa22b021d2c03902da10dc352867d15820ec42eb83a514ee19ec88988c916ee18ec31e83f707e210541098ae0874b10dc3dd87bf0e2605b4352867d072e17142d983a9074a19fc12f82f1108e005c21c467f8f7e1f0403f85bb0c4210dc3dd871302da1a6435289571cda2b8c33e839f15820ec401c87bd07520e9454d81cf04660b144238b7f07ca329c546864722c2353a33ec16d086e1a947368483866a392221bce631cda1e240b684371d3e1a7c53d44379cda1e247488ac1076216ec3e087bd07520e5c3b183391bea10dc241867d19021b6c1098a75160a06ea33ece910b7601fc3e087bf07520e7c10d823315322142241c16d00723a4473687630bae0ea41cf8483046e102c33a8155100a020a241c5bb0f821ef464081bf0db510de736832d02da2b0423386af0d5a1e2474887630f1a1e2c1d885bb00fe1f043df87bd07520e7c323867d0cfe) (q (ReplayFast.packedGroup 6 0x2ada0b5c6c50f0904d61ce85bd0f0619fc3c240f18672067c0cc818f033629f4078812f068628cc09a859b0b4e168427184dd09ce13a45e28bc7176e2f340b5833101760ca41a0890b04e209d45c081f117950d062e18199061a0c245c08ba50d9e0bfa194c5c3074606644b189550f2a1b8c39b86af0d920ca2198c5c30b6a0e8c1ca86fb0e7205de649873682d706640cd836106ce2ea413680ba826b0664078812f033e28cc1a18a7d031e066c09a8b81005209c4186816b017605dc5e587b908a2059c1b08ba904da2f342fc8807061a09c4014819903360e741d3806100ce1704090823b102e0684429848882cf0c340b34177833e0664519818f0b8e0e9c349865b02ee2f0c0588b9b088a2a541b18d570fad05ae53e830d033e06640978a330686063c3d9836702cd04d60cc80f1025e067c5198a7d0672063c0cd839d0b7a05ac09a838106060c441848ba9179a2e946578bcb08a209b405d83310dc61c045e385790f2a25844728a930d961e12198c199033604bc13680bb033e28cc22883430b860e8c0c788770e722f445498bcf0eb217d43578ea50ede25444a986e111ca1e3c269426d8b8616d41d183950dfa1ce46498bd0826b0cc409a41778b8e0e9c32e8692826b03c4097816b033e06645198339031e066c1ce85c70b7a0e9c09a826904ea2e6c5e585c50d2607c4321865f0cba2edc5e180bb156e113c2be87830f2e2a4c281413581e204bc0b5819f033228cc1a18a7d0672170c0c7890b069e25541c28177176e04d45d2826d179a0bfc35786cb15260ca63b78bce84db03c40978199026a2e9453e819f1466063c0b58343069e0e140bb8bb703e22f2c48588cb12aa0e742de826d0f0a1abc36a8bc50aa2122a09ac18f01e204bc0b58343069e0e1453e8135024109b60788343025e0ce40cc819b073a0e9c5498bcf10521dbc3598635174a2bf42e041f18b8e0e9c30d8aca82ef00ac090416b83321ee43db8bcb195e2f3209ac19901e204bc0cf8a3314fa0e742e385bd074e00ac5db81350f721ed45e585bb179d04d60788199025e29f40cf8a3300562edc14e8343031e066c1c6851102a618a409a83b3178904d60cd819d162903c60cd839d0b7a06740788b730f0a04d436586c901d9059e0148271156504d62de839d033603c45b987850d5e066459d813506ca067c5138a7d0b8e0e9c5b8831109d2059c5658b6f04ea1144136816b06820cfc1948b4f16ba05dc5a480290bf21ca4721893b056e1f8411d8061019105de1ce83a715f905ae0cd819f144e114413a84e906221edc35785b5031e0e5448581f1071a24fc48f882d0f9a202c3948b0d0bee17e43718b650f5e190c34281770336067c51381991676170c2e3816b018e007c1ec41778336264457b85b5072a1b8c3d786430336067c513827503322cec8bd885f02ee2d6c10c88fd044e2dac04780c482ef05dc0468c0704a509b60cd819f144e0e9c2e380f116e629f45b8831109d2059c5658b6f04ea1edc2de839d0f061e1434d86af03322cec09a83650672063c3af80bb0c5e1604195890b12c624fc3cb87290cf619143898e7282cf066c5b887b70b7a0e743c187850d361abc0cc8b3b06ca067c513818f0b8e0e9c2fa867f0bb61ca4349893f16de09d44858341067e2d3c5ae81670ebe174c57e862082cf16d41ca874b0ed6324a078c19903362cec1b2819f144e29f42e38761068a03c45b8831109d21c943ac81670bea153c136826904ea2d3c5ad8b6f0cba2faa2a7c7610eb213a418887b50336067c5138199167616d40c78395121624fc45b891f0e4e1b8c3d78643196246bc5b7865b16d615fc047842282cf1d8418884e90e4a1d643da819b033e289c2da818f0b8e0e9c1ca8acb16de09d4228890b071a24fc56981670e4e46bc37186430f5d059e4aa819b074e171c5658b6f067206642fb8b6502ce1db43b886b10aa62db41d9862882cf066c1d385c715962dbc2fb8b65033e289c22884e906221ed40cc8b3b031e18cc314854f0b56059c08e454f8336153c41b47258f6a066c0cf8a2703322cec19c85b5031e171c1d383951d261c943d580bb0b0221e42fa8acb16de09d433d88a890f306640cd8b3b0b021ed40cf8a27031e21e45b7827508a2242c40c893f0ed21ca243cc19903362cec2c087b5033e289c0c785c7074e1a4c321879712ba25844b18ccb12161ca4134876916b6239432f844516d51c963da819b033e289c19c8199031e171c37187250bea1c9c499893f240a242c136826904ea2d3c5ad8b6f17d61974321879301751c9637183391d261ed40cd819f144e06640c785c7074e2b2c7448b6f04ea17dc319890b16ca18a449f8725106f0ecc5b642df8d4a0a6c385883681e30d143da87610332066c59d8365033e289c53e83390b860e8c0c785c7074e03c43ac80bb1d260b7c56587390e763a245b786e30d5e19ec13a879312b6258c545890b0ede0c242a78b5d0d9e2db216fc3390336067c513819916760b7c6bc802b00522d9430e8b4885bf00440098dbb02ca376a078c7610b8616d41d1839501e21ebc3d587370c561a6c3ae40f1868a1ed40cc819b16760d940cf8a2714fa0ce40c785c7074e067437186fd0df62d8408a80f10606376c3cd869316de09d419981f110f20b7a25bc8a5119a12da658c643033e066c51384d3088a) (ReplayFast.packedGroup 6 0x1a8c17346ad8b061ab22e2c2770b891c262ef88048e07177c42344378c5e10da380c6a123751bf6350878a8db71aac8ea412b833a04aa369c37519211b2e27a8c848d0b0df4637466986fa2c2217fc4f905fd16ce19285b28c9f13bc36d460988ca1822314c5670c75185e355829a8b7717941df45a98d560a622a0c56b10fd14fe2a085ad0a7d16765bb88488acb1a7c36e455389ca17dc393454f8aba1e02167c4f5059d152613586868a07192434344e38ba6173420283bf08aa0fc226ec3110e4d12263a2848881bb09d422880dc89130d9c3ca4381825e2d721a7c5f10bb10d0e2f388e0868310bc629433189d21d6a195c7890de50ca634f88f28617460462a4303840a06ea136c82b029d03c6078882e84cb176c395861e8413176c3958620840f242432740bb8332066c0a180bb1bc907c620d826482df0c44274816e831f0b5452f416b923a14443b94139840e0e3209ac88b01e346c40a740bb8b860e8c0cf8199031e066c1ce85bd033a0ce40788137026629bc50e8135167a1ee413a845103e209b4321813901760ca41b387830f2e2d044ad895f240a15241a28a8b0dc222243b7868709d21abc2fa873b167d04e6136864303e2066c0788137033e06640998a1d026a2cf422887b9031e0e742de8331060604e4269891d11ca15242a28b41166e1e0c3c2874b0d8904e6078813702660cc413681f10336067c0cc8a1d026a2cf422882750f72067453781390672170c1d1818f073a16f41d385f502d61b8c3cd87831d262d042a483450c6a222c45288e50b822a2c665876f0d5e1cec59f83110bf20c2c1c68b27165a0d840d88865165e0bac104416b8bea0c0c0cd8199033a29bc2e185b507460e742de83950f561ce43158b3f06220cac1a085490a8a2d040b58b3686830cc40cd819f0332287422887b9033a29bc0c78c8311490cae0cd819f033228740ce8a6f130a0e02181c19b033e066450e86690cce2cac0588b350122369a136c199033603c409b8133026a2cf40ce8a6f0b6a0e5419585d304da0c0c3d787070ed61c2408a8b39165e03d46e98dd10cf63732181c32b0ba60ce41ce85bd156e39aa136c32b0baa174c0f8819b01e204dc0cf81990266287409a8b3d08a209d43dc819d14de0ce42e183a3073a16f43c2826d16821d7405d8549068a3a4c74d83670cf60c0c74484e90bd21cdc59f432b83e2066c0788137033e06640998a1d026a2cf422882750f7206745378339073a16f41958785168215241a2826d01761d641b38e930c662ccc18184e309ce2cdc1d98b30860706640ce819b14de170c0c788891032481418183110f2a2cbc59f86e317a109b60cd80f1026e0664099826d165a16f41ce878516820d142a481f1033e287409a8b3d08a209d43dc819d14de0ce42da818f0b8e0e9c1ca87af0f5a0cc4350875d111622c43178a8b0fc21dc4319863516661704209823300c206c40648029164d09b60cc80f1026e04cc0cd85bd073a1e145a083450a9207c40cf8a1d026a2cf422882750f72067453785b5031e0e5418483410f5e1b8c19888a51032332c1b0830b165e09b459f4331833606640ce8a6f09ba13a459c8331167d0d060788137033206740cd813314de0c242de839d0f0a2d041a2854903e2067c50e8135167a114413a87b9130a04e419c818f01761d641b38e931d363a841c688190c66191435b88cf09ba245408c850e865707c40cd80f1026e067c0cc8133143a04d459e845104ea1ee40ce8a6f0672063c357832b168215241a2876f12a6239427184dd09d22cdc59c8b3f0d9e0cc459680bb061216a2195c1f1033603c409b819f033204cc50e8135167a114413a87b9033a29bc0c7839d0b7a1e0c34d83410d961b543698b3f166e176418884e90a8a1d2c47280bb06ce0cac1c643418b7a0e743c181f1033603c409b819f033204cc50e8135167a09d43dc819d14de0ce40c785c7074e0e54596833f06120d0405d8ab706ce18bc1c6890b1016258c3cb86471656098c04580c500c2104c11b8b3300d617021a0c19b0b7a0e743c1819d0e961b1407641f181e204dc0cd8199026606742da839d0b7a0e542b785730ae22ce405d8b3503e21ebc3d687030e0e0d3c31785d90eba1e1436886d301d907c60cd80f1026604dc0cc8571166a15cc05d839d0b7a199c0f88345067e2d0459687850da615920f8c0f1026e04cc0cc819b0ae602ec2b88b350cd62cac1b18643033a29bc2b78b3906622cfc188859b033e287409a8b3d08a209d43dc85c3031e171c8d7838d0bea17dc5698b3107b2007c090413581e204cc09b81990336171c1d38693026a15cc2b880bb0cb62cd209ac0f1026e04cc24483430332066c2e383a70d262b2c09a8b41068a15243da819f143a067453783390b860e8c0c788e50b56254c53c876f0d5e07c4598802b06822cfc6578737009635e43cd8758868306640ce819b14de0c4409041f1891206640cd819f143a0674537834103e22cfc593831100520482244c199033a066c53784e709d22cc41a08b3e8687066407881370266066c2e383a70d262b2c09a8b41068a1ed4321819f143a06745378339031e1674222844f166a2cc41a1865f068202ec5958b3f06ce09a418888a8870300845a2434f8b6a171c21843438b8e0e9c32d86928683171c1d3861715950ca61ce85bd0c56))) (q (ReplayFast.packedGroup 6 0x127425180789a4f09fc10742ad83ea0ab469381bc9a5716e41ec4d29856a33ec69487348acb12942f085649a530b848e18d278ba20a5a682c6ab1a09340615a8d009a4b0bac30b49558be225523bfc77f0f0a14642b18cf491f7237447d48838f5e220c2c6881c9a4713c427b847a94df13bc53748b18d4a22c2690c56b06ba1e1268fc28501b534760c885e110c5346e19c833520050c0e2ef83029a3313ac2b180788f030d5c3c045478a12141c81a43dd87ba151c44588d50a29321e3228687190e1e5a68bc3dd0a2933f62348512984317940dd407b80f633f2566c27f1841038e67a80e302890c5e18b8acc9a2b0ec48bf4d138bba0f3c3114d118ab2161c03c450b8a16404c8048507200d142e831850d0a164182687cb1120b933d6355847c983f21dc67a465f88ae197c60f4d0d8ab60f9429e4d0b913e24245794d0990c614ea683c13f1a0b0dd414d4d038b6e1342680c6ab052d33fe2b5816099fb15a40b042b78d3e0adc14c42638d3a11ec2f08cea83b71cac34c85f10032076c0e88711041219741bd827d04c533ee0fc8b468b8b07e42f587090b8a077267cc4f90e6533de041845901420ea218cc6fd086a1c0418c85dd0e7533d6275878c99e71564275858300f133ae67583c0963f2c7c36e4cf1893214da677c5070e8d33b644d840903220fd2675c3c3113611f24abc3c1077e13ac4ab4ce988160efa673c20514352ac61618ab099cb02ac0a34b9b80b22e6a671c3af15ed19961d8866481bb1ee406e480b8c5e202a636cc6d128532be2ed8cae99c31a8c45845038886140a40cc62d1031337e88182d899bb0c74162409b813614040b14b69848e015c5b440fd81fa211c1474cd982aa0392648c1bf192206ea66bc0151dd1334e0088ed299a309fc1ad8236999b079442d4cc988c22faa423c29d108d33062f58cc09987005477a4cc18c5e1f6a65fc205168d32f600a8ef699770b5416c4179a2f605e25c0c62f17012ce63178b38842f0b4c8c98b452206085c0e64ab5956a1bc265cc5e923e132de0de81bf03ea2bd265ac58d121532ce1438692996318b4243c5ed090d32be34c872b0dad0d3e34c834e994f18b43494ca5850a0362649c58d0f51324614e81df2295323e5b19152990b14e405d4c6f80a23c4a3eec5bd0fb925464a881aa8f9f01540b28c6f0f9d320e14681ae9153464c88188a898ef467c31e4c6f901e03fa630c62f07e9252633d894897f31a645fc4c298c5e47c25fcc72b0db9056e0ad83a897e309245f84bf78d5246da5f4c40700f2147c1f74bdf8c5e47325d8d15705a6297c5d881ca8dbf1b7c5e7c6d7063e1b1a5b4c2d316d11dd620d8774978b07945e2490d86f619ac4864bcd913e08f48884bcb844608623ffc223153d1dd612787fe8eab1dd43aa4a8198e62a025e2cb6319512f0e20d90c8976f157429c4ba9848e33125d2d15705b12e6e20d8712970314d41f94b2d80ae45fc5964b7784462dca584c3c516112dce1278bf896e31c7425882ca96df12c40cb48ff91fe054a3cfc79f08392db61148a38916f017445b4b6b86321cea49dc5d10b9e24ea5b2c0111ef12d860f28bde8b3b19ec2ce46978e522a9c346869696bb16bc0c6493b927619a43af4b5b999613725a7c00d00a2088488b4b498bba3d925a1c7f500ed2d063cd875e967f01347bb484583ca21146624b3d85062b2a593c09f229a2c9a59dc67b03d62fa43014b398a6a0fd259bc2d31663078c53fca7f03592b4e0058ad2965b21745ce4b2b895e026a593c1e505a6072a58ac05516892c362e785cd15592c260f28a8092a3254431f4afd893a2a661ea83bc8ca30fdc54c459d8ca216746624aeb83ca07b476d4ad3a232299a559c2eb0e292a9e2e785cd0f362a9c3944aa384922fe254cc21b0166021254ac5ad0b6e132a0c0c509030244c2549c1e503c63ae2545c15501cd0a26141828901092a0e1a9823286ab0b141aa80e694fb055429e4a6f863e1cea519c31d09e24722513c25503b910361aa8353081a0e6c1aa835301b202024c8c3f10b0a14ea4aac2eb03b9254e0d7864112a3232441e493f8b7e1342206c08708be0202203c40708190e061c08b2d02662e921c0c13707011e361fa8c770f1924ee2c48186875b00541d6491f86f20632249c49302be03aa48ac19d0336039241fc27b01b11f660d687d9107d242e1bd87ac91fb15743be48f3886616142c5881c919f162c21c48cb802a3aca45bc50907c10c8e191873a91630bac14b48a98492252a43fc249198921e61638ca490ef15642b083f29097079442548658a122a8a425c2dd0396212c5c1485385462fda423c11701d120de08480e8905314bc23e4819884a101c1f8480b8a5e10dc19383f4900f140440e409f8546027a402c507184d200e20a823d0ced103620680788fbb14ec05d47d78aba2982198c1950661065e1d8891481bb065c06e416f832a05ba0b3c19702cd0bf60ca82fc86df15cc1b747b5832a2a0a3c7c441191d071619f81c48f172a641f8402380a2008a3b8c4e71005030e3db80c2865f1a74197450384d6140a3b7c00d194d06de18a81b68edb002457544358c5610d2241c5dd09050eb600d83ac859f0c8c16744dd89d21372132c5e904c908262f482088eb7155c5a1420d8bc21f72105c20d0742082a394c62b18511c961e98c6085cf) (q (ReplayFast.packedGroup 6 0x205c53c85c10fc21e3c0c58c690116029452380c784ea031a115c4d5032a1edc188822b02420e14452856f18b631e42fb82fc84571edc38d84a709aa16bc2df801f11e601840a6822b0af615dc5c9891518d2029406c48f3832a007c06d88f311f224542a5856f12ae1edc44591b1018603bc079814f025a06242e0495798be00ac525491598b600ac52348f991f231742288a4091f300ac2268a4891e731640158a449137125c01040e38a66038c476486b839a463407f48658836342c1f142078cf6081c8c9481586961e12405c6a10c562d023f4c4530fbb0f3c1df40398bba0efc20780388f6313ac264478d8a0e1c4a010c02108f51e2e22a84610e511dc640c851d00f100860108cea8ecb00844ab4705804234b22e3c0211a31170e0108c1e8b6b00843c642638042098a266c0211a3912860108d1088ef00846794407804233b21d1c021196d0e760108be8872b0084405435f8042101a193c02109410bce0108af485e300843d842ed8042226a168c02118d9097601083268473008455041fd80422a6a0cfc0210f1500e60108038833b00841af419b804207f20c8c021032105b6010816c833300841684079804201e201dc0210075023602c800680db0bb4655406580fa3202010cb5716fe008403280071182066c0ce8d3d15c6395a032c3b11a7a395a031c6a708ed009e2f68026804b141c1f0402185e609740108d8d073a02342e185b50746067c0cc819b072a067469e87e900c60bd4266802480c71fa469e85e5073a02342e185b50746067c0cc819b072a06745ed87dd0be20bc42658025804a0194079870500c62862032c19f03362d7c0318a5a804b0e740cf81990336067407b876500c608e2010c25d00ca00840128d68804f18b48d34025833a067c02580150fd201b448a4021833206740138021004a2a22032cd8d10d60192036c1b10bca0e7471085c71c7901960cf8199033601b450e8065166501b60cf819900da018c517466590821dba2e3c2d3192116f60ef84e7848e44945ce43a78962199209dc16502761f2a1cec08d1b8d009e0cf8199033a28b40138a1486e7014c47c434d83ca06a2147c373039509766c6800d1c0108c65b181c88227106c43240bb8bce2fda046c0bb002e16f404684670a5e2f6419c8e6a811b006c710808d0026006c2de8113181a369c0ce8199094e004c08a82c707620b646c68d69109a00245384113874e0e5412e819f033635bc5ed91d70746067c0cc819b073a0e9c1ca8dad17fa2fec12380b5143e04bc515408d803638840098d69051e006c2de819d0b8616d40cc808d058e304400983a7072a09746068da70d4a067c1ce85c71b1a091c05a8113149e0f642f4823118a229441f582371445044e0cf83a7072a09740ce8a170d4a0e8c1e2802f144a083c51a408d851e006c2de811305da004c6d383a7072a097460686a50b860e742e3808d07b217a462882310c5a0fac11b834d14c6093c6ca408d874e0e5412e8c0d0d4a0e8c512820f011a0efc52983e50bda0d341278d32869b067c0cc8a4c811b23cc2e183a303360e741d3819d0bc208dc39d80e707720d340468b51158a2f746458c2d00e22c621a6c19f0336067451f8a591442286452e8a3700e20d342aa802f09ce0c4440a408d8332066c0ce808d165e2dec5c58a8717560c3c3b84a53a34e0fa41df4a258bd2177411883be91e7067c0cc8a57191202345d3423187d22382089c5bd033e066c8eb83a7051e0e7408987e90461044e0ce85c30b6a066460883a7072a006c12e85bd033e066c4798da11b0e294c1f280130226358c05a8a25148a01c45324a538036067c0cc80130226358c52980b515f629a2479c19d0b8616d40cc88f31821298e0cf81990336288c5318b59185e019c5aa4b59811a02445de48f3874e0e5400d825d022623cc6d34a53833e066c5ac8a5300ce30ca479c19f0336091c5ac8a531866019c6c645bd8b6a06640cd85bd11e604fc29c48f39ca2005c1478b950036171c1d3839511e609746d38e210a02067c0cd889f22620fdc51180891b19227e44f910305b22ca6163861690d7066c0ce83b301cd0a3e1478e3c85e72e545df428f8036388417980171b4e0a3c66f886a851f388414782f385e606640ce82c705aa2ca408a428f9a6e0a3a69fc6550f5934f60cd819d092e039a69dc4970cf934e62f588e0990b002c0f1911a95c72b8c8b54b35809e34523eec7dd18523212179c19b033a039c2528e5705160e8c0cc819b073a0e540ce80e7122a120414e82c50bca006c00b80131c42369c6b48b35094e045416382f3051e21ac437910322ca454c8b58e610a0210d40a087dc966b16d40cf8199033616f405d813f0a022dfc29c866523ae00246c647dd8b6a1f72594c4c51ccd28ee123919494530ff48934a23833e06645118b29166a01c4514809314752cd60cf81990336287c0498a1c965306640cd806b011e01a45944a23944601a459a4a23833e066c521807114452bce20d824f15e534d60fc85eb03b9172638e85c8991b2e7488282d8972b34d45ed87e91bca0ccc71e4b578a0202ea59ac19903362d5c0468b34949b3234526808f172932162da85bd1909239e4738218908b091c4224d37853a245269ac39d074e08ca64dc05f2276326a699c2471c5d34c6092849f01cd34be00082cc9a5b) (ReplayFast.packedGroup 6 0x2d2c371872f0e561e6403c88fd12b6159c62388d5187e04cc3a28d16823b0d6c1ab80c10186313c30c8bd7023e00a461e835d1696064c360802f0dc61cbc37b8079188a159c2b1855d09b203ee61f8c43188e111c1b7402f86b60d5c1b3835d1696064c1cc833d155e1cdc5158c4509aa13d455d8579188600bc186816701f6048451e8061070a182452488a48187181c1cd80f1071e0474061411f86ae0d6c1cd838f0f721ecc3db8c49189e312c06180f101ea181c08ec72f0f561d243a585d881eb0e6c56540f18c1e2b2a061c399071e01e43bc877b0f5a1eac39d85e70caa1bd430785d881830d5c1ad835d169616842d7856d0b5a00a461e8193067a0e6c0608a3d01862e241b280f112c603d408e85ab088211346208c49033216146278c470d261d1417e411d86ae0d6c1ae8b4b0b421ecc62785870286379a07ac5af0ada0d6c1ab839909be139426c8c431896311452585830b1a1b8c6238c4f0e8a1e52078c33d073620ac15581510a2a018404580d6818716840c985950b26163c6278c41188a1ecc136878e81830d5c1ad835d169616840148c3d067a053c2278b4b0b4216bc2b685ad0326208441580c1240a234c0618b89011e31040cc858b189e31143d984d90b5500a61ae835b06ae2d2c19e80f1023e28f401480790b42053c5a580790b4215b44109205105a234c06080c317120d940478173188206440cc8585188a313c62387450f2a12c428940c38ada16242ca8593188e313c62083670971030641088d3105a48144158b4b0b4215b40c98381188a14545c485890b2a164c6238c4f18821ecc1b387450f2a111428984a90b5500a61ab835b023e28f41ae8b4b067a0e6c1c785af09aa13e427684fb1896311455d83110182022c0148121102e1f840638c4907a62b2a060c0bf029e20941c2811d089203bc0c68b88817f04b40c5402986ae0d6c27d8abb09f2312c18887b709da31141ae8b4b09aa16bc0c98399067a0e6c1c7808b005201a405f80c1187e03d40a78773025a04bc6238b89031203bc06185770af23104627874d1a1903d6412851123620e141c6888b08920d8c2bb80af971230ac0578c40805313ec55d802917ae007c27c8c4b062213b462284d50172208441288270f9a0e143f0811d018a03d46248c3b0c36073c1078a7518560704321836304d2094a2d0c12f02662e242c48c46887f234c289411f823e10fa1c0c56d0b1e160c5c483810a2b0d940ba443f86ae0d74072411f87320e6c02291cb002e0362078c35d06ae158c07540a180860d6c1ab835d169604bc19e80f080870d6c1ab83cb008631041b2835d169604bc1cd85430b4215442a58c43188e161423b8079188a13dc2798abb187a03cc188817310620e1408f801f005628f405080d887970d6c1ab836506ba2d2c097838f0b6216fc1e585550a9630fc623819b08be11742298c3d147a312462085f7011e05d441986e109a6190c3228c4f0e9a1eb21e5c35b06ae0d745a5812f067a03c421e85b906ca04bc3db819302ea0f2c8d8888b09ca136c61e8c450322118c620808f1479052e09787b703260cf462184e10269010e1ad835706ca0d745a5812f0f6e064c19e839b008631140a5843f104246c4902882d11a605d4045808f147a036400f851518861384306888b157611040228c3c8a2b0d6c1ab836506ba2d2c09784770b8e311c2c68c4f09731d143cb841b0a29052e1ab835b008631141ae8b4b0aa2052c2758c42887f0d5c1ad835d16960f2e097833d029d010e1ad835706ca0d745a5812f0f6e064c19e839b09b6010c417882d055646c41e581510f1e22240308c3d088a110c21f8a3d189230fc06d83b314890f2e1cd833d06ae0d6c1ae8b4b025e0d940218831119a136c1c785510a96310c623814b0b5e13dc55d80f309721b8c3728c4f0e9a1eaa0a5c35b06ae0d745a5854b188e150c41a80788087136c0ba81730116023c0798a3d1576035c06c804300c2007c0228bd7187a17f422083cb112646c40a5483586b60d5c1b2835d169604bc19e839b0b06161c6228c4f0dca29343cc895b12c246c441a81750116023c51e80d700c2052a526c35b06ae0e6c32186450d263122525c6c90e6d062e09781331712311c2c4818a94930d6c1ab839b088e113461f8c49148b23a45f94a41888e222c8d8815100c201a406b8a3c896f11a42b784b6864b0c9427e91c8947f16540c44a37807e472a51ac1010cd128be2b08a2d88b601e2032c45f00c928ae27e83250e6d1bee23b855908e611741f8853682ef1bec277858d02ed031e22880c6944b1b1c82b82271e651b1e11182211ead0b2622982c8823f03cc08f417782ee1b1a45dc6a31175288e28391269443123403c4a1fa2de11dc6324a1d88aa0f6250cc3f1142f05b41f94a158c5a255e205819e859b017c1664915891a13ec69185d1078123e624a826291e7013c59f45c189f2115403c43dd8e0a0f02185c221001a0c2a1c4c51d07e50bf63218796845715c421f83dc832b03640ca80a5014e2e1a0cacb8f014630c2085c4d50b7e08ac085801f032a31e448a87b901b2036c030814d0af615dc5c980a518d1065626a81950ade2e3408b87b918fe13d4076410b89aa065417e856f061216ac1c4813302150c26415877285fb13542d78195188e316c63c83090f72042c090812d025e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3041ae8b4b067a0e6c1c785b7015e13bc27e8c451576042c3a687ab0e5a1df2057c35b06ae02bc62184d5014a313c0148c3d005e312422680c1023e0d745a58193071e312c2fb80c311ca222449e891d11a6036462280db0f5a1eac32186e30d0e0e1c39340db86ba0d6c1ab8b4b0e7a1d34623813319f903661ae83570239030e1ad8357015e029462780c106ba0e3c06c86430f5a1d34623856f018503661ad8357005200bc62480af014a313c060835d01860d6c1ab8c3d189617dc26a85b7089a0e3c2b785770af6311c6208b890e9a1a143d686e30cd630ac2a48917199603d439140af86b60d5c0528c4f005230f40178c49089a03041c785c709ea052c27b8c4518961d3455d85f70f5a1eac32186e301961ed41358577185619ac62040a5818203ec03c835b06ae00a461e802f1892113408f835d16960cf41cd838f015e312c2fb80a48187047462240af89aa064c27784fd188a2aec2bc88a50b5605341c2882b00c2053c096812f17120624077811b003e00ac06d8a3c814f030c1ad8357005230f40178c49089a030408f835d1696064c19e838f014e312c06c8c4f06ce03ec03c84d50e6213bc3be8c450e7a15e447285ab12c220ac3cb814f0c8a191c09780af017d03ee060811f06b60d5c0148c3d06ba2d2c19e839b0ace158c2ae8c3f1886311c26f80fa81b30e3c3d687af0ef21cbc03c40a7818617d41ad835701820e3c0528c4f0f5a1ebc3a4874b18a102961ad8357005230f427280c1023e0d745a5833d0736029403c85670aba30fc07d8c46814b0d6c1ab80d918860d9c0148c3d09ca00bc624844d0182047c1ae8b4b03260cf41cd838f0b6e059c62284f1157604842be858118822e240528c3b0dce05bc26e827504d624d451e8c2b2362029c05f814e82430c440c988a5066205341c2827500c2048451e801f01b5059e2bc86e511ca258449e87950e461cf407ac6af0ef903661ad8357005230f40178c49089a03042b185c700f2311427b85790dca1ed455d40c38bea0d6c1ab8029187a00bc624844d0182047c1c781670aba01e40b98abb018603646278c430b8e13d46228c4b0af21b943da40d986ae0d6c01480c1023e00bc0b3855d00f205cc55d84d501ea190c61e8c49089a0d745a58193067a0e6c1c780c3189e0d9c06c873109de1df4622873d0af22e6206ccc4f06ce179c32185f5187a312422681931896187c18885cf235e19bc13a8a3d014e036405f801f0c1905ce26a864306b60d5c61e8c49089a0d745a58193071e13f42788c4b188a030c62783670af21b94361416781ea17d41ad8357188e059c0b5c64306b60d5c0148c3d005e312422680c1023e0d745a5833d073601e42b38563187e310c26f80fb189e19ac615816b0a91059e1ad835706ba2d2c623813301ea10542f386430bea00a461e802f18921134060811f03260cf41cd838f0b6e13540a58c4302ce13f4278861f188a176c234856f0efa222439e843e82cf310c26a8b4b188e04cc61e8c49089a064c55d810b0ee6311441391b109de1b844458c4b09a615242ba860d147a007c0ca414b86b60d5c0148c3d005e312422680c106ba2d2c19e839b071e171c0a540f586b60d5c0148c3d005e312422680c1023e0d745a5833d07360e3c62080f5188e02842b185c700f2052e62284f702162aea07ac55d00f215742f380c30cda173c315861f0e621df2061c55d0e9a1eac132877c8143310c26f844d0326030a017c0c1023e0d6c1ab8029187a0d745a5819307360e3c0178c4b09ca028462781730caa196c6208441159602e462380c38ae22e3205cc55d0e9a1eac3b5877c81430d6c1ab802f189603041cd836701ea01e456586930bea190c05085c709ee311455d85790dca46d445a84dc81430e6c1ad8357029630fc3498643159617d406080f500f2030c1b38029187a00bc62584e507320e3c0508c4509fe15e437291b512ba332c3938723060a0c3c3578c3b17ae1df430880bb020e0bd2050c35b06ae310c1b3835d16960e6419e838f09e22aec05c86e71876059c5c4812f0b0202843068175003e00ac045854d1479059e442811100320be205cc36709ba24cc49a920523621e643b980b91882311c03082c88297030407a807906b60d5c1ae81670295029644286d3014a04b451e802b0c19052e1ad8357005230f422380c106ce00bc62584e5023e0d745a58193067a16ac444882b240a062c32191b50dca1b9c6228c3b0b8e052c5c4814f025a1b4a0c5c35b06ae00bc625839b0d2a17d41ad835706ba2d2c0c980c1023e00a461e84e5088e229444a83c681f7111c0c981330e8a08ac2b98a41188216ac045882b055614540a88b8900d2029451e40f586b60d5c1b38029187a00bc62584e50182047c1ae8b4b03260e6c2b3855d187e1a4c62384470c861d142b98b9881870d6c1ab8029187a00bc62584e501820d745a581930dc6030c03c85670ac6157407d40c38f0e00bc060835701ea17a40b980c30bb62fe434c85c70e1d05ce1cd869282cf15e462285c7023b13c407640c38bd217d42db86e306b60d5c1b387871896190c3be873d157e1e4c278895d16b62aea017c39b15960e6c07880c1023e0d6c1ab8029187a181c30c8bd70186313c08e85d90d26190c32b862b1882059c017877b0e6201e20b3c57d06b60d5c1b380c106ba) (ReplayFast.packedGroup 6 0x311462387e10e9a05dc06286591896022c61d8305017e0d8446d40a7871e0cf41cc835d06ae0d6c01480a1005e2d2c0528c430aa210f405780bf029e20944138ccb118e22b40608c490186310422980a7187e01a424284010a0a016438940c3805216c41ab835b07320e3c2be85770ae215fc6278c45188e2e243a68177110a1eac6258c3b0dc60c142a940c1867a0d741ad835716960284621855100520e3c05780bf029e20944638399005e029422b8c410afa15c46278c4709161d3435788fc815f0e3c19e839906ba0d5c1ad8029014200bc2cf85b1087a16e45a581930116029c620857d0aee15c46278c45188e1d340bb86590f5a312c61d8643060a0d840578c4908ba197461f8aed185601a429e8269025a236a057c2750bee46ba053c45308ae30fc6248069036a054a017cb4b014a310c2a885b1087a16e40c980ed014e31243dc814d111216ac03491a3105630fc0a78773025a04bc05f8c471712022c0c48105054e0f6c20f802e814f118422e83bc814b310c2df859b09be138426b8c3d1896311422d845508c611840bb8c3f188228f46248c4f06ce19140a98821104e481437091b509a61b8c2fa8738814300a41ae835b06ae2d2c0c9833d01423124230846508ba30f451e8c3f014a169c27284d918963114364864f059e30ec5eb836104e20c0447f40a586ba0d6c1ab8b4b00520284624845d187e155422b8c4108ca28f42308c3d0b6210f40c9833d071e054c413882b0fc202942d5878f0afa15c46228c4f188e1d3469f86fa814b0d741ad8357169600a40508c4908ba30fc2328a3d00d2118461e843d0f6e0e2c62580c90d920b3c0168bd6814300a41ae835b06ae2d2c0c987b90142311c2a580a508b6114c61e8c41014e3114184878e814f0d6c1ab80a1188e0d745a5877306b60d5c0508c47005202942298c410ae2116c61e835d1696152c3dc85bf087a064c1cc838f104246c4902888b09ca312c52581770dc6122462740a586b60d5c1ae8b4b0142311c099854b005210f419e838f187e02942b785710aea31146208b8908b2115451e8c3d00d209d40a881d9104e022c3f0888d019200ac55d40a586b60d5c1ae8b4b0142311c3dc80290b7e10f41cc80a518960f2c5c4854b03261dcc8d8888b09ca13a461e8abd157502961ad8357187e0294627835d16960284623854b0f7200a42df843d03260e641c786c902ee1cec62287732362222c26c83cf187902961ad835706ba2d2c0508c47005216fc1cc83670e8a15cc0528c4b14961b8c3ca8b7912b502962b9835b06ae0d745a587b900520e6419e838f07962e242b9874506ce04cc2a5843d03261dcc060882123621e548dc888b0dc61b9c19d84e918760a2c55d810305e902863dc848100520d741ad835716961d8428080a11896029439e87770e9a313c1b380af187e15540538c4508e6030c2be8c4108b2115451e8089187a0efc03485f70bba3db47b286bf0f9211aa061c35b06ae0d9c014835d16960cf41e58b8901821e5437186e70d5a044461d40c18aaa10f40c9895b12c246c4472815309ca28f42318c3c815f10f422f845b08a628f461e8c4104ea17dc2be8c86814b00a42dc877d005216c42dc8cf10da20d6c1ab80a1189600a4052845b187a17dc22f8a3d04ea114c62085b1087a0d745a5819307320cf41c783e901721b1462783670afa19141e591af17120c14187831118762f5c55d810303ae4872052c35b06ae028462580290b7e16c42dc835d16960e641c78c3f0aaa029436880af08e614dc05c8c4f0182166c27284e9079630f455d8abd1711030623980290b7e16c4264835b06ae0d9c1ae8b4b187e15543dc8029087a064c37180c107d631042be87a281830d6c1ab86d119620d9c0508c4b005210f41ae8b4b03260cf41cd838f0d8a0d3c1f8870d099a097c61d8c3d18560c142fb864704d646ba05cc7ad19621eaa057c35b06ae312c3dc80290b6210f42dc835d1696064c19e838f188a136c0538c4f0f5a1eac243862d0cc214f4620812d0aee04d2053c4db0f7200a421e85b906ba0d6c1ab8b4b03260d9c372857902ce1b0c2fb8645187a115462040a5805216e43be40a1805216e4364877d073200a42df8a4b0d921cec3a8874f18a1010e4ae88cd096900be2298c4080530d5c1ad835d16960e641cd80290a8616642d185510a96310c623802f189e0d9c0218c4b09ea1b2403c8a4b0e76161437185f5188202846248645236a257c370868704e623f45eb87510c2632e2050c0f10d2610d447e404386b60d5c0178c4f06ce0d745a580290a96311c2a88c4308ee31142aa8c3f0b4a16642a1833d07360e3c02186e51712162403c84f309ee2aec0528c4917e602842fa873d12021372052c311187a311437283670bee154c0b7893304ea09ac9028a3d185646d40518cce81430c9c47e402f86b60d5c1ae8b4b0052152c6238555187e1544621839b071e161c250874d09e613d427b87ad187a312c55d802f18922fcc32a80b8805f0e3c1ad835706ba2d2c2a58c470b0e1d343d687ab0bda1b8c32185511886168c2fb80cb04d630ac33186c511f900a61ae835b06ae2d2c1cc838f005230f4060811f005e312405380a5189e02bc03c87790ac61dec2ae87ad0e76311c62585f702d6028462040af86b60d5c0528c4f005230f40178c49089a)) (q (ReplayFast.packedGroup 6 0xfc23a4c1f303ea00ea39fc3cf0e6317741df443182ca091c43540f58ba2173c39d84310e6203d423e473b8ba222aa398c87709e601e20d4c2230351081e3c482068e5f13d43e0472d83ca28ea395c01b1e3d1ca61d7805922fd1c9e00a8eaa8e47091c054470d8a822e0467f46fb8ba20a6216cc77f06ae23b2087c10f05b11bbe15982988dcf103c1de4177853a30040bb46e189e212a203ec07d10f51b7633d85f507ee1014548868f120a273c8bf44cb89da132a118c057048e08c22a6c0150a9911be2e8846e8da717842ee8aa70b7e0c62368c53518c51b3638e86ee8b4f1e6c38084350b4e1c42364c87709e61b1621680788d8718bc1a546c183d6326207fc4b101fd1ab602d80511e511a562058aec8d1b10ac03c468b875e0aa439f408d811a338a343c71d09620b5c55a87908cd70ccc80a444983da1122331c4110779198633d90c48cbb102c5c0464f85aa193a32bc50917351956280834085f7088c17d465388360bea2e3ca9d0b8d1136113844c8c9f45241a4418187ee0602323c5e501c20aec8e583c08c2707ac6544105820a03aa308c51700f1183e15185c68c1b002c598444b8d16112a250c4f30941182620284a88c0f156c404853c8867162c21945db9e2a08847c24127857a049a2e3c1ed0b57002c0d645a78d9a29ba06cc55d01b10c2e028830a896f135c25b45a58b9e205209dc0550275127e24f8b1e8b47015c5b945a187622dc217dc05705f505be2f6816e8b3f01745f7459b80b21ff22ccc3af1935160602c886487bf03bc687435186a20f7a115c557045515fe02f8bca8afb14a43b8457b8be22aca142c2851a5115e629881d68acb1a9c414441980ae10622abc5dd0fd1155602f82188aa70ae42b2455189e628ba2a7c3af0ee9151639586990bb61b5c1ab8bf883b717a40ed81dc8a8708d413f8bb8808f118c0238ca4818727244cd808f012625b406189c2840300ec1798201184114e61c284768a2b407c16990168a2713b423180788a23017c47344b3896610141df44b78a8a12da282c42f1671140e11190dc89ff3bc47ac80b51f5113a622d820c89c3088c79b44df825e45ca26ecfad06c33e9c0078fa0838b0d840e243df8eb6155c1ef44db9fba421c258907c89a73ffc16a8fe489730ec468a85ca81b7036c00b8ac88953156c2c1807889170ec45394383844e1db2102c3d711d232fc10283828913160c26885b70a79055e0ab813e820b041423d44699e520ccc7a4445988362e8c132444f88ba2faa226c3af07fa3072224c67b078a1ef44de8766888b2a1433d919a88870f0c1df84550e0911063f88022871716c4316838a84130bd401d8283041110fe2958c64884717945d8440182aa02021f5c0571952441420c43e9993244140c543cb80ae2f2a1d1c7450ca50bee127841905f62b821c6c37910a1035e10683bd0ace2f4c06b886c871710ac55643899ec2088c79a43878ace1e0a09ac1ed026a299a1c2c5b10b7e132a029c053224d0e06202807886f733e4399848d07810766317867519d245bc22a81d886eb079453f436f87622a121b3c251186d0d962ee889a86c70acc476435b892201e21aac52f06d10d3e4a1833f90ea116c209433d8d4e0cc62f0889a864f17342ea86dc8623109c1f8422b8bba08aa187c6ab11350c36353889a861317845614305a2de102c180c5cf07e10bf61e082cf8ba211ea164c2b916350ab615a921881ff05945c180ff102224c2148c40d05890a1615a88b084db470c13642758b0614f2139c375027d09c61bc813e84db0e8c15f803a84d70b8415642698b7e4832132c0591131071619f828d038a21f419d425f8f52161c2c6847884a713e439b422b8b161d9207ec80f227a03f2107c5df23c907663178327076614a41f941d7892e46a42eb85d107e60f041d9847d08f2175c20341cf90c601e20dac2a3001a088443441998e3a32520cac2210431062e1248c5482ef0a445ea4175850a034a0b9c2d511e105be3cd862b0e522ab43468bf282d71c745fa88fb0c09059e190820e82a723344ae4151877e0f042298704829f0d54074414d8452254a0a5c15511c60054082413598e61812099c2d50b9104be1cd83a1058904861fb8b80823f414c15190ca823b033c041411b8ec62fd2088c4971831042e61180e6820b28cc073410382aa33da07dc58510c20ef41e184550ba210cc07ac47b0a2e0642078c81d0b8633d2076c3af07fa2e4206dc37d147d03662a7878101af0d7407540cb8c5e0e22064c10d1615031e2768a1c818b110c3248503234a108a061c27b01ad03061bd87aa817f12441e185d1117102be2e8847c814f13b403c40a589a6204c06340a1850e186c53a402f87a62e12014c35b06ae00a40178a3d0142310c22f846518921ee422c838f067a0e641ae8b4b014a15442d8843d0b72064c05385ab114a20ac463814f0ee612140968c4708ce14e429d875107e1029e1ad8357005200bc51e84591882118c61e846518920d745a580a1188615442d8843d03260e6419e838f0afa15dc2b8857f189e31146238b890e9a05dc32c87ad0f56312c61d86430dc60c142fb83610aa646bc49a826b236230ac0a780a3017d00be050802906ae0d6c1ae8b4b07320cf41c7802f0b3e029c61e845b08aa118461f8c41189201a40a9857d0aee15c413a8827189e) (q (ReplayFast.packedGroup 6 0xc8c3b187650bca11f482888fd0452283c4fc89d30d6a09fc11d835313c10bfe1d780330eaa3d447d086a300523ba40ba80b5015e031e2f08764815f0ebc85d90c3217e1d8c4bc88fd08f900ce3aa8029075e00cc26084c5097a430c85d8fa1015e42fc3b18377092e09e42dc877d018d09e603c836d096617741ec40c793f21b9c1e780c7008e0bfc4fa897904f202441c689de86ef1d5401484c1097a125c1d790bb218602bc85f87630d46077c00188e906460ddc2e685e508fa414428088fd13f2283c35a81ad107a25143a387870e220b1c53f803086ef0db408b83c0815f178424a829f06da28b41e040338eaa00cc1f58377098612fc47c83af218242ec01490c3217e1d8c2648079092212cc05788e919f2157429cc0fd2171132620783d110460c9a057c491015e0db21bbc3af218242ec01490c30eaa132427683d709a242e42d6858306d233e41bb44c98eaa0c243aa884f064d0fae1d78ee8806700cc1f544b38922198a1f5c01f0eaa00a41d790c32176430485c80d709da0f642dc840f053e2ba41bbd0bf0efa0dda06bc0d70ea90c9e1d790b9218242ec01490c315d20c9c85f40d7875e42e486090bb0052430c24b820d01ae2ba485f83778ec603f638e8a0e80671d540ef83af218217741b6884f075e1c947d08029094e0f141e7843300f2160c2c784c31fd6125c1d790bb2186000c67a909105ae0da407e877d217e1fb43b1803313ea023c4d7436d89222c4a193c7630e3a283c3be85630ace0ef218bc22309cd0bc61788a0913d217ec4df42f185e226dc2fb89bc85e317f42fc89e684f3076404789770d6225e20ecc9ad0d6226ba030c165134625a4048899c8073273c4e885f9136500a601c806b005100e60148279007211bc1864039875e00a4297847305a2414485d8223005214bc1d786a708e6076401085dd2172173c85f827900724304574871d13a229843ab4039805214bc1d780391ea21a9c23982d10042177485c9051217612f40ce86e7078a06441e886971dd242f456d81ed150100e6014852f075e1a9c23981d90a660b4401085dd2172173482890bb0b0609e400180610452042c69185b30212134438882c7062e3334018c01520f500a61d783b1216e00a420480ca80530ec41d790b70052414c2f2862f218e00c42c1853505a208e417884eb0f62182418884b30cea1a84628843515de3e8c1e88f53218a432483e8eeb044e07ac1f5403187620ebc85b802920a609e463186a10062162c1b681fc80630ec41d78c61216d00a61d883af216e09e4193883b220600e40188029099e1a843688c630a721dc440f4031875e0ec485b862f04f216b42db851d09921a843af40298762431c193883b220600e47a9822903420ebc85b862f03b209e40188c630d520ddc3ac8029156d00c601883af076242dc2c183271076231431790c706aa13ac3d886090d42314421a8aef077e43148648b0920f90d561e182ed078100c61d883af216e14d42c183271076440c01c8f530fd618bc2ee90c50062004c77581ed0ee20ec41d790b7000601e41c08311077a3e8c1e28a76822f0f4403c40318762177486285d1075e42dc193883b220600e47a988410fee1fac31781d9218e09e40028003077211dc1888fa30062004c7754031845207b405a80730062052408b8bff01c900e61d783b1216e18bc33a840b0b160fcc0658191077a00e42758539002643142be80171dd6432400d8fa30c2641f2193c3af076242dc31790c7064e19d4205858b07e6032c0c883bd007214e40098b2121890c9e0d083b103b2431c0018f53045206bc14e88ed06ed09e60ec83af0762129c3c3858d064e0d5485b90c70f62432c86684c904f221d4277905307821774862871d0dda27a44958927119245141de83f708163d4c11488f70e3d0d5635383270f0e07641d78003094e0e5485d90bf21820c342ee85e521722ba4828871d0dda249c8a28497235227dc3a68a0f0d6e2e7a193c707064e30a42f286a10e160c9c1aa829d052e07641ca8376880f3f847c8816520350dde1d8811f21250d5638383271852179438383270c5e1e6c35083b100060d5486390c920a6088c47081af218a20ec41e9103222a21fc20c8ba086ab0e54193c3af076242dc24b8326867b00a43c243278e0e1c2c19383af076242dc60c90270d42176445e91d2864f0ebc1d890b71832409c3a98cf523a507660ec862b06a907661bb81d9075e0c9c24a8c19204e178419e834b0e0e474c34d8cf50e9a2f3c14c435583b20ebc19384951832409c1aa833c86ef07641d78327092a306481385e1067a2bfc1aac3770c2e474a193c75503b31784317833d0b1a1a6c1d885d90e0e0d540ec8f53064e132219ec33d080d1d561d786d7876242da266c5e103b1101e1d783b1216e18bc1068407041a0ebc1d890b70c5e0fc434d8191099a1d52193c3b10bc2431c00184ed09de13ac1dd86d7064e21d41fb8761053a0534829438188120e02223c16513390f1e22383c680d71a9c28c88b880cf01ac0338069138d01ae4c6806b130d1dd62c1858b07d91dce05a896a8ee313c4085476b8bca0c323b3c5e511351d96351889a8eb745ec0874215a32a2a1410a8b748ea3120407e46038b0e0e2a054c0a914aa180a308c5230c211d3e55680c10f5619c41c98bf28c0707ac301474b8c5a) (ReplayFast.packedGroup 6 0x1b8c27584b70bc202e225bc3b1219e396472a90c721961df43b18a051402282c2ec8681077212dc4fc44eb8dc60ec48678e591caa431c37a869921961df43b18a051402283c50586810bee12dc4f5855113f10e361fb80050762000c3cd90cd044e13ac5fb9093028a052403b87f3220632ec1c644eb8762000c2f29053108a0e320d5c3b11dd63d4c06a81ab1f45121632d868e8907158423c444f942227fc37589e2883b123423c44078eb20d7455b438b931e265c372899486f70ebc1d881651352269c4d2856f09ae143c24288c711ad0db65e8899e85e30ebc4e089f513d610748d287d282eb158c50541438ec626ba030c40504560bb40308579076633d40148143213e0ccc81a4143880a08ac17680610af20ecc67a8339066a406a061c33920590186202822b09da0e042c782ed00520ec486783b1067200e60a39028806708ac1d982ed076a13b41fb802b005200141d8800302ea102c20483810322163c01990cf1ea60bc401c89050fee01dc19c8149028640a201cc3b1218e00a486790c50b1a190431f8a910ec21d8c33c90c9219618b41c586150baa1b7a019c17504560bb4204819109da0e042c7858d08160f641d983b5005600a467a84c109860da41bd877d113617542eb838b164600443478033046a289401c80c31f4900ce49781bb160221540308033080e0ccc184c335206901867fa903100c23eaa0bac22b09da0f641da83af076242dc3b283af07660bb41d890b7005205d41b48c3906d90bc610d8c21069d08ae11584eb0ac201e422782f108160ebc1d890b70612130419342f18456125c11583b90ac2104c22784eb00f20fdc01582f109de120a178c3b1218a0c041788b3d037513be1d890c71ea6089c862858d0056001400186cb0dfe1f141c582350dba4322241c20d15d1113e11583af0762113c2058497216d113e115856109d601e42c683b908ee00a41d88497219e431c7a98227089e08d44e6874513a9113e015892f037606f411b83a10506188c31385e90d9e2aba115cb8504560ebc1d890b7078217442f0847d064e12f4254422b8456102c204844f0b6614c4370810a889f2e14204840b10ea0fdc22784a90b6a173c1e0430187620c02227c02b076213bc180d0c70906414a115c875076208ac18090530b160e0427785c308160fdc015844f09070ec40018f53218a08a41788679167a25444e285fd13a1113e277802b00520ec424186270bd2179c22790cf1ea643348648c9304521e244ea45c38762431a180c3af0dae08ae2c5822b0c260eaa115c58b00f212f4180822b0782178419343018b160f94322402b8056011c180858b0b860d6c304840907ca0644322c47d0c2717440a84609808e0c042c585c306b600ac1de84ed0322184405f435b89d60d6a2e1c30108aa114c1de830108a61154015804708e6170c1aac5cf077d0c06014802b008e0c042df85af09da13ac2d983550bc223f42e786750bba173443a84bd07e21d3c6598235144a07f64e989c9139e07f429c4355808e00ac18084eb06aa16ce23e85d707e90c06023830109cf173c2734563942619144fa430180560c0420284a907e914e687290d90ec6438227fc5cd0baa226a180c02b008e0c041f884e78bae226a270c235144a27244b689cf03fa13fa180c3010055131631989ce869f0d3c7b3822120cd0d3e11384e083fb00a4322864913aa32d44e141ab82ca02d44b44047808e00ac0ef8029000a0ec40018a95219e431c1c281ab0bca07f411c8a1f1ea6089c1f78c53219232cc1f4907d03f2431436e867b19a2282c3a18a0283570ec48298047099e431c01490cf03be0ec40018223066a06ac849883b0d4a440c14d82c705d62f9a023c01707623e8c023834f071b006c83e434f87623d4c86381df044e139a18dcf53218e077c829822909cd0bfe00d80130415011e01583b10036004c83e80470bba1794105404788160ec47d181df19d2011c042821b09cd08ee674840b1a120fcc1f784550c5a10e20ecc9b1132e04c450340d785ee02be3b189e480571d5401584bd09d613b401780d6806707644d2402b8eaa00cc24885b90b5a13141c682ff00520ebc86190bb1dd2134413c86a31a3e1d942f085dd08fa42fc05783d911fa1d8c0154033898a0e3417f8755075e0c8c7f5823b0066179443a82d1128633d4207909104f20f6426090c103f20b5c83d88d9192100ce0198755071a0c8c17f834f01d20c6c00c814f041613262ee830e869f17841aa836884770ebc262875506463fac85d82ff00523d441a790510452132426880c7075e3d4485d834f20a208a4861877d217e1d8c4e9827f04760d4c07444c9875e000c2608583218233d41b49091163a42fa262c017006512ce2f28764871b004401942ff8066005c19084f1006600448e44263875e1e7a015c983005627aa0b5c5e10d3a1b7c2ae836880670bfc3aa81df00520ebc8608323006623a485c817504c642fc19383c500920db40b58541158105d61d790bb0052430c3b08763217e178434e86de80670c8c1d780331ea23e8485d802921861d547748175016a0e344bc876307d723e485f438d8eaa00a447c80af0efa17442b383c286ef02d44bc436d875e42fc86083d719f214e2191c4970ea90bfe3aa8497075e00cc3aa8f51217600a486184bd0d460bfc47480c7217e)))) (q (q (ReplayFast.packedGroup 6 0x18c7d0802901e642ec8618033045616e42d8845f0a7a0da43be90bf005a1d8c774897913ea023c00987bb135d00ce01c83af0052430c85d902700c63e8422d84ed05da00cc1eb8ee906d242fc3b181330822159c7a880d506ed04ce1d78029218642ec85f876300f21df42c784c3135e05947f540f380c600e4229843281af02e424b855b0b0a0a9a057c0af13fd024e031898112fa098c049896503b225fa057c0f31359018e01c83af076242dc24b80af05fa00e41d780af08b604cc1e980632186005c7f582ab212242ec05c801911f211ec83d90bf11fa1a8c16980d680c70674031413380720ebc0578133065e42fa099c039075e42e41e282ab212202bc1d78011003211ec774907b0d4604cc86043018ab6120a057c017015e0aac01c83af212102be155802900720ebc85d90c3092e0d4c1158301003223e42d684c120f60bdc85f877d21820b54057435389d200e41d785b908b6117c016831b80223ba2180c2ed09da11f435184d085571b641d78301055600e40088ee908b60c6c35583ab09d200b61d78029218600ac85d90bf0efa1d8c01642ab8d560eac155828e86030c041a980290db10d4e2d886ab075600e429e91a8805b25e44f5802d13810c6e22f83018db20aae115849705da33d2147c81d0f82149c51041898162005c682818884c725f4047898083b3117c41f41ab912a22ca0b4c67b13b5054e2468610828718a43c18357126d04c67e087631f7d018603083330672427a030c3092035010e1a982368073018401c804318ce1024202840b0172125c30889150215010e20583b1218e3d4c1138042822b0ccc814407587620452021c3b1008601d48498115866640a429a80f6812f433c19c902880eb0ca4021850108160ec47a990c7007201841fb90cb00ea14d429590cf11fa0e043b189f51402274c3208235120e240c2f28ab910be251c50787e70e8e1b9432590cd004e432203ac3b121960fdc01c840b008601848148339219e14a41c0807506c624e4436823513a501d647683b1218e1da426a829d12720ec47a98e591caa431c002800320a608d40d789c91396210441e85770fee445446480750fce18fc228864904c5010e20583b1218e102401c83f70086025c0a2902881ef0cd48674097876202ac01c8c6080870ec47a98227000a000c0a480770fee217448287e70c8218fc021902902c20ce419990cf06c6424a021c3b11672314c86790c90e8619244f9403980c20ec41f280430b2602e401c806107ca02e402185910b5a0f9c1d88097080e02ae19c90ce812f0ec4021842d00c20f9405c8fa3218e102c2c985ad08a610541fb80ab219e025c00980f71fda12940b2877d0286432a07bc12d076223a4862810b0026005401f8fed20fa21d407b409787623e8c7a98eeb01aa025c05a89668173125c23c40ab87ca010c2c8859303b210b41d880ab1f461cec18640ab8e7a102c021842d0b2616442d7856d07ce0f94229841500c20fdc05c8115130a263c0b28169015504561d783b1022a26a44d3854b0a1e235c46684b509b2135c4d083b3134904560b28169026202ac4fd40b9817204544d3813113f5045605c86e307621b94375811508de0c34863809700263fb40b2836d1359025e1d88f531dd6035404b80b5026225d208ac69b0ebd02e6371898f07161bac4c58c2517a21f6c305820c81570ec425d81530f29010e1f2845300c20fdc1d8840b070210748638f53017206ac862828f0086414c1be8eeb00220e041d8806108a60f94205841d07ee431c7a981ab218a02e4147804320a60df477583d504523e8c00a907d03ca0c6c18089b309fa01f40254043883a13542f28ab9022a0ec486380ab00850a3e030845307ca102c1c0841d076206ac86280b91ea6431c26a83f7075e0a3c775837d20a62ae4021808b0682432456a867b140627f450689ab141215cc1b886e5096a2244468888114160aac4b08b670f2a04c439e85411325010e1d88eeb1ea6105421c8fa301aa190c05a809712ea25cc4bd89770aea0dc4372804323690df61d88003045207b456d8951108219ec3fb90c90eda10bc7d1428f80c20f942058381083a0ec40d590c507aa005483e801300223fb47d180f70bca054207bc3b11ea6431c0019053063608a41bd885b133203dc4dd41ab81b60e0204bc005000602d404b84410ff502e61c080db00c20f941c0841d0762431414780b9022b0f540a840b988a6121403083e508160e0420e83b1218a02e408a8fed0f0e431c20a8eeb035641f400e8341219219ec4fe89ab0c9a03dc488917b11e106ae1d8806108a60f942058381083a02e408a8fed003206ac01c437b87620dea147c06107ca102c1c0841d017204541d88f53218e0fdc2f283b90bc2414c865828f06f707940f68bbb20f90a3e11483b11fda001400189510e3e19ec420883d21921fdc464842f00ee19047d181490ed21d8c0a2837b205104561d88f5308a6036c862811502a2179482980170026006c17f8fa301aa3bac5758772822b0ec400183c507aa13ec7758115002e006c1638fa320fa02d40f5828e81b717741e9815081730ec4030845307ca0e0420e80ab0872196c33380b9218a17741e9861f09ea0f0205cc0ab0cd203bc22984390cce196c1d8806107ca102c2048381083a3e8c06d837d1ea6431c1f3838d0f56) (q (ReplayFast.packedGroup 6 0x174423d847d032213b43ba85130c2219d41e8831109c102be1de83c308aa03d2015c0f7075e02bc77480d500ea414404780390c8600b41a38071077a42e4015844881ef125c04740d5875e42ea03ac075011d02fe21386c4814300b44e984c5138d023e1d8808f0072093c56c408f8762035401c4071892e0b3c1e1406780ce25c44b3807112d901d60168c70806700b401c86430066028414387310d2100ce01c8643005a01d401680390c8602fc191802d0072190c05f84610066023c3de8cc90d26208c610828901ee054c23f85d707e503de1d8907d218e3d4c77590530452078c4d940d5849241f2047c47707de162c21c835b002e132a019c0390c8600b4019808f08c202fc23b80190646233c1f7408f8072190c0168075877a03dc1914033805a00e43218075011e03dc05f83b708c2006400a8a190a9a33242eb8c21010a00cc06a40f7877e173c2ee8ad507e1023e016808f005a00e43218323017f0f0c2ee87bc80eb00e432183af0762028403a8133216d01d601c8643005a0a1c03a821d07e101d601680390c8602842dd8287075e173c6538ce9043a1a4421e8465144a08d42fa861913a225b44e389cb1392271427280910aee107c0d583c6808f13cc27687c0807300b401c80bf0456011c201802d007202fc1158047047a01d40ba862d077a0f0c2e685d108fa11ec29184ed032201e4230867080eb0ec486583b1005a011c5768fa3048e41f41d890c7005a250c8298eeb0c5a2bb41f883f30b0a109406a916f07520ef42e885dd0abe0f140c890c50b8204d438e90cd00ea15ec84940d58762431c82982231dd63e8c7a9823501aa02d44b64047894a00b41d8804701ee2e040a6902903b30ccc84940f7892e011c1d880f72125011e0168aed047a0ec424b849d094607647d18eeb218e432c15590cf0efa1d8c147849d092e18b40168aed008e03f62ee8a19077d011e07e86a51162255417586cb008e1c5207ec3b1218a432c866873301f90aae1d890cb0c5a00b401483630632221c5fb85a5219a1ccc86285e50e3a414c4f78a0f14ce07b4319883b118a305a115c0bf00720ec486484971de20ec486488f9005a0ec48648175029a439429c877d04560cd484c422b805a250c82c822b076243243e08cf5005613b44e0861103da0f3c869422b805a0ef41d88497219105360168436817f00e401683b1045643241fc802d076243240a683d10c220fbc01683b12192184405f8191017108ae1158039005a18b4155814d05e20f4430883ed017e1a32178c02d07f10aae316802d05560fcc01683bd03b218b4411860307e2109438242ed805a1c141de42ab83b200b41d8882307aa0f4415585e1218e432c176860300f2157428e90cf0ec601044e042ed805a2b92155c3d103b200b4576862d047a0f0c15583ed0856110a155c4a102da19da0ecc02d15da0ec42f781d8851f091c83e42638c220fca115c02d104600e41d88015045643248699083029a079482c85bb12860f44248861100f2091c7d4842d07dd08ae00a802d07622bb407981d9a0fa091c7d140f3829a03ca0bac517017d05362468a9881e718b41f883f3084a184201cc3af076242dc01c8497015f0ebc1d890b7005a0a7c85f88232172250c1de83c320a20f541e885d1217611f423d819d0056430c47e80150ec641ec0f289c0807300b401c808f86460ef201cc02d00720c8c1a34039875e42f47748039005a0f6485c85b908c2023c014802b21760c8c4a1905103da26f44dc86330c6e270431d89b2811f0ebc85e8ee921720f14191808e812717542eb8670811f0ebc01683b1216e0cbc85f800312861f04828909103da183c151883b0fb2231416386050e36023a01cc3af076242dc0168003091a250c8288039078a13b41e984f9065e1f0485c90bf212207b430782a310761f6446282c70c0a023e38e90c10d46464201cc3af076242dc246802d077617442f085dd08f612f4193403382a611fa016c3af076200e485b8039075e00b41b490bf006600a401580f32176430c3b1808f21221aac67a83ab07661df411589eb140a27044fa843d08ba15c450585fb05e242e432181751a26189c37c8c92811f00e41d780330052018e19a90c2806702e4016c039075e018c7d080330ab6218429385332186024c84880af217e00b4147840f08be42ec47e8f510ec627d44bc80b50122023c77489df135e004c48f402d875e00e405790bf006614cc861855b00560bb423990bb11fa08ac3b1845d08be27ac50589c1005a17ec77488e9217102be01c83af012642443558330812700e41d783eb00720ebc019853321860fdc001809305da11cc85d822b10ea1d8c20790511ea20a8c0a64093812600e41d7849708f61a8c86082d705563faa049c0af01261a8c53540af80720ebc00182ed08e642ec1158875081e41447a8822912b2083485f409380720ebc86080330a66024c342813300660ebc01c832f217e149c031819b0e4a13e485c871d0192113a049c3af007200cc19790bf0a4e018c4308fa103b204cc0cd872509f20f5427d90b901261c7405741d9875e00e47f583af007200cc19790bf0a4e04cc00983c503363ba41e990b90b92098a019c039075e409c01981d9076a0ecc3e09091061a0cdc86142ab875e0b54131c01b20f507660198133892e0bf2019c039075e) (ReplayFast.packedGroup 6 0x2bdc4388217059209d476888531d91085e81288532081072e8138217206a000c10683c52056079457b836f228e45ec45f915f039618143748ca2842f40d413a8216835b40140d6827b1d960ae40018af722f6301c17642b983ca40aa13dc00303c62bdc8ca884304262a7a0c3ca2312422012093c69f0bc212940c385530572127c0938738835b00d480282f1204e06b413d42c9859e23a20d6c00303c6002c57b8153108606b4155c29d050f0b1c149427ba06a085e402848111d23b2a0b5c20d07ae061a01ad005006a05ac10b81ce84eb0aac0a94217a00a0bc401a9029031f1aac24b91a90f82122425f84c30a7a16e41d5855f077a105c1ec416b85e2401401a816b205100d60018275042e00d481b818f203900d601a884f07ae3b2a01ac00303c6002c4278497078a2bdc3f78843006a211c0d6421784f6407413b82171d9909d6264902882d71254197836902d609d213dc69d06c9073e13d8287059207943278013039d0b26001818f203d0a1e81e8287204509ee0019193220609ec76482d5059109ee005827a85e30bc481942fd80063212178c289204d0a560018af71086078c0058153052a06b2176c0131fa10b3e24088048593454476742ab85aa406a062c57101890a7e14e8374851f3dec0088eca84f740ac818827b2035063e151818e8513003c81641cfa03e3f3c0f281ce850f0b5413ec1e502d109ee16a82a303ca1f6213bc1e304770b540b4422b853a1832024c2c3041a01240d9421d80062e443b183f712361afa10bc3d70419082e001821681eb0a8c07a41fd80062bda0e7c2dd02d106ae1638168830f154c16482b9094a03a40838324830b0e648b9416980062b3a0a9c00303c62b3a0a6c00314bd04d62af853c822f000c64740f780062ec207ac00b166d0356001818481a7000c8a340ad87aa045a053c5ed0f361bf427a806881470cd4847406784420034422403985aa0b4c7fd402d8b06029a015c003232900a677082d31d8500165d2800380ce125c01c802d075e250c82890bb005200ac0028003044631ec10c402980ce00a4050c6ab11d500a6050806700522ed2050c039075e424401c83af00c501a63878b6b0e31019e3aa803980d200e413b80d5076202847a9802b218e08d402187e70f8a21640ef91030392074483e403981aa0ec40508f53005a028c0338039015a15ac1ae8b810f0500e606a83b100d200b486380390cbe09f41f8862d194e1cfc3484067805a019a056c35d19fd028e06a83b1005a01a40508a3104f63d4c1f8862d218e432411380a3104643143488aa88147000c059800501aa0ec40508f53005a01a451890c7044e00ac3f3885d0fee01cc0a483f10c5e0fbc13d8c1501a616e42d880a3027e14ea034c0d5076202847a9802b00d2270c11390c680d300b405688230056028407a896f005a03541d880a1015a00ac7a989d700d226241ac873f10463bac05a8fa315da431c5f589db0c661c344ef40f59902118c2dd8234815b03541d890c701aa0ec40508f53005600b405689db01ea414c1148235138503d65f185ba815b03541d890c5005a00ac4eb80a10c6e18cc4e189df19a208d44da87c5128617e436589dc814303541d8802b0142206486490c7015a03dc33a85cf19d20f3c23080f481ef02b406a83b10142431c40c90c90056115c2ab80f58cc2276a056c0d5076202848638819219200ac01680ad0c5e19d40cf84150cbe155c82990c50b3a0dec33d907d03a226f2056c0d5076202842d890c710324324867890b015a33a41e7846108c643148eb867b0a82282c3a08a0c815b0ec406a90cf0142431c40c90c90b72173c2f085dd0cea432c3be90c50f7e2df2050c0d5076200b40568b81219e0284295851f00f2431c07b90cb0efa03d43b1813509e613d41df89eb141e173c2ee8675218a1efc2fb8a0a826b03541d880ad014214ac863802d1702433c28f807901ee432c3b180f50efa0ef4182916f005e1704276890d0b9a17448628a0f0e1e1c7486640f78bc2126c8b740f581aa0ec486390cf0056432c3be876313bd02861d880d5005a2e04867802b18ca0fcc20a90c70c5a432407a89d713b2028442c890907450286015802d000a086410d8639010e150405040f581aa0ec401683f30c5a43248638c651702433c486865f01ea431433d8a0d0e8a280a07acc65005a208c08140ad81aa0ec40169029015a0fcc31780aa815b03541d8802d015a2bb43168a150cea414c863858501ea05b42f085dd218a0dec07b87bf026a26e44de86330c6e27043eb89b2826b01040e8820a81ef03541d88fa3205200ac4da82ff1fda061c22340f5815a18b433a858505d902b606a83b1005600b486480f5077e431c2e785dd0cea43143478585087202b40b440f581aa0ec4864902901ea03dc21c86750b9e18bc11d40f781aa0ec407b40f581aa0ec400c801120fa3bac07a80f78a5202aa07ac3c501aa0ec401590c7167643142ee83d3039d036676d8efd03ca3b5206ac0d5005a1d2c0168497128603541828a25046a0fbc0a68071068e0a7c1de80d90f7a07f206ac02d02ea00ca050c02b140a277c3a2890d1425023e31683ed00eb10943464039805a028401c86350c7227b201cc02d13e218dc505403380e2125c0c883bc805700ac03a808f006600e4321802d01ee05d41de83c30b9e))) (q (ReplayFast.packedGroup 6 0x135226bc2cf1081135626a8f64853f0b1c14f44d58a5e46a2265c2cf0993213408744c7834a035221bc5db03d23ada18bc1a50511062e12383ca80971144005800d0002012c0c580110d2a3bbc21b8ef083170044755404b88a2002c0c584c700963acc06fceed03ca0c5c777404b831618bc02540d183ca0c5a025c40b07e6032c29480ad077a012c06887048097102c1de91d7010a037c2a1804a898f18bc0b6446984460a220c5c451001a062c0968f1108d2100c7aa44698c5e221c234416d881619d41f985dd02da0efa25dd0970446105a248c2a306f5105e1da8f908317062c20b8491001a002c75584bb1eaa00442018f10898b092401544bb8bd223a47ae848116de004c78f44b780223bb2248c417092204b435644918972062a243c247061512161118b750649072e77781cb1dd90f261dc83c888a3016c13a43c98b9a2b5c2058a170ce90ee62e68ad722de19d427186c883b342ac7a680671f29062e1ca84511ea6013c0c590c50442019c1dc8fa283170e5422881d90bd2179c86490cd1ea608840c5848510ae0f2477544858442062c12488592206252c0098fec88a3076420bc5cd0c5e102c1f983f10a52110a1fcc24907f10a3e297862f01e107661ca81d9051d06b685681ad1dc90a3e1478395218a092420b8fa300220fe4775428f851e0e540ec43b9802207a477541d98bba2f7c0ec428f851e0e541dc90c8882f079418b90c68773100c7d182f10d2a3d4a178c1e5080d023e1dc8491011d0a3e1ca90c48513105c5ce4153806a085c16490052056100c17885d502a60a3c16a82952035085e23290270c8608ec16480350baa085c14486e30be611447e8894100c11196241902885e340cc2f6902e85131214819423b806a0a2425a8289090e00d4178900503ca406c81785ed047640ca0a9c40302a60a3a144c217204e00d480a85f1051240ca10bd005042e121a178c03505e2119425ad0150bde40ba250c29d11d9119601a82f1090a00d480282c90c8611942f942f1859200d4178900489371e1c66340a1814206ba24ac1e3180d121e164902a890b17c480a42f1a05617542018295051d0b2601a85eb204e120c1789005202a175481a902900c20b2414a8eca85e300d42f482f0890713fc01a400585aa001223fc221066d084610881dc88ef016403f431f8e6e2f4418f829688cb409c02f80151d961a2c81344578d42125c23d91a9098212f428c819d015a1b9a22ac371205511462a3848a889f002c10a44478962328a01ac035204e401402f801504ea002c765444180123c8a217c22122e1109e0068274883b141c24543e5802a3b2a1d1c2ed1212093c5cd841b07450c261a981fc83930a7414941c385ae0f920b8c22300be0cda01ac035202903d6111837a818f17842434035818e070c2178309006a401420e81e501ea113c192914505da440c19a90410392084c0b840f581ea1076805903d203e0a8c1b7814d228a14547ea8013083a3b3a03fc00b04e900d62178309006a40140f28325228a406c818807f205900d601a86a1018e10bc18484670386409c805903d203e0a8c0a682c70a2a3f54220862b0f361c044058757098e2eda184c42f204e070c213902b200a0c948a284470612113e2018b64888f111c81a4427844a109a224c8c505d9111634b83bc8883402c81c903b00be10de11180d4818f031c81441ab886e40aa09ac6a3092e46a433e847b020a130409a40f5a03640c476584410c1d031e06381ab038603d48028445002610da222d03d203e034c89e8013013e3f5207ac035018e06ac0e180f48883210c0fe40f5a00a34ec07a8437a03640c45938fd0818f031c01a41aba00a40a40e1902b03ca06ac30b40698b0e01a2115c2c704550f8e1f1842391420c9a0e1c441084610bc8138035086e111419280d303fa451489e885f03860b24223c33520421ffc76441c3a07e4094820807f0afe070c1a44445886e0e1e0b584a50a8a0e1c6574441885e409c01a84371a36404a21bc5dd086a109e80281fd10be40bc213902c8867002c150442f806a401435282ed052a440c087828e884f09242bf4423806a17743b29028883f17743b2441d83c616aa20bc85f03f908fe1698152838b07941118325005605a48a2823f038a0d3210ac223066d000e0018214880f000c61a440380061cb20f4c00303d1081e00182068463000c11843fb80061b321b3c00306cd0fe60018bac87df000c2e3408d800602321f6c0030d790f3600183cc87d7000c22243e78006108a0ccc00303310c2e001830a87cb000c592413b800604ea1e3c00314e10eee0018b68876f000c45443b580062cb21d9c00317890ec600187ce875f000c58a43ab80062db21c6c0030b450e2e0018b6086fb000c5bb437b8006445a1bbc003169d0dc60018ad286db000c5514369800631f21aec00317210d6e00183fa86af000c61b435380061f8a165c00305950aa600182a8866f000c3e1433180061f1a193c0030f950c960018a848647000c88942ff8006172a176c00323250b3e001917e800f000c00342b9800628e213ac0031689085e00181e5181d03d680f903d1faa03d476741cf80be072e111887f220a45720d6c223048e0f2c8b48a9e806b00d480a416b894a0d1a01ac0352065049e0b58126806b0bc48028035035a072c0e78003204e) (q (ReplayFast.packedGroup 6 0x3ba21a1c34304e90dae00b8fea8687078c00143198a5a05fc0a0421f97c205120e2c00b00223baa06dc3330475032626384c4817b012c05e823b0e7a0d0c10f8251063203247dc8daf1b5607147dd40c98632032406d800b06860dac75c8a9306cd0dae02580bd0476032410f80130516034c8af881b15ba0694290852d031a02b41c78391041a0b1218cc04b017a08ec06d8343043e1774000800b06323ad475d8223001e035475f84351d790d9e015832502d20a34109914506990d5e11e802a843f0d0c10f80da86973bd421a8ef08687036c18bc247062d062e54984071d51036e02583430192036c1238057059e213442e8cc50316434206dc04b01b50bf61b290c883470d9486340db848e015c1dd82cf109a217465d818b217615540d182fd01b617741a5843521b1036e02b82cf10ba062c06d434b9fee004c77a434385423e8217ec05705f90946299881a835b120454541a591c62f0440d41a383460a340e340c981923e4402580bd04760694064800b04a206b47708319904623a4207870505ab14b440d4251801a3d22064c1a5009602f411d84ef1e62032410fc00d1e21032640d8add0a5a03220e7cadd0a5a2c2a0d2c2a1034906ae2bf822318f506960258fa100964244476829d00ae05be1bd8163844642ea089c41b115d03460b783bc817b034402580bd1f42017403f40bd81a2044c75980d1017a069400686a71f4a3c4424b889b08ae11ec2f08fad094e3eac009884b1ee1044e068804b02c63e8206fc2d50299034608980d1017a069400580de82270ccc08940d1866602f435380d106ca06b2068c0bd00960694068849700d61a9c8d48525015a0ef41fb8501113e44c20d2c6a706c9044e08980bc826f04dc1f141138976015435384ca81b7106c06d40bd817a3e8c05e811300163acc05e8113034a14240658fa503ca3e9c00781cf1f5a3ea431585ed0f36087a065c823019623a20d2c0bd00963e8205ec333035602f40d284032189069631585e7110e424a05ec04b022606ac0058001216e06947728f01048e1aa426480bd225611620d2c013219242dc128841b1fda313425791791092216465481a508310c5e18b802a84bb0b1c21842318c5610d4063831904d21b4a10fc0010e26200c01541e78f361a84315880b03c31d5c2ae8784835713bc0d58333035b100c84a41ab835a06ac277862b06861a84199909d001e425a0eccf63164e3c820d6c4ef0096474a0d5c113009606b40f08657035506b602581ad0cae076486c41ad800242ec11181ac81a342e406890ba83c342e40f284c521790766005818b10ba44ac45b83f710463bc20d6c0d5217906ae20190d2830318ac1a14113875e044c7d1416380ba09d2089c2a10096044c7d0411780be12e2089c11300aa012c0f380551a2a2174426818b175243c2089c04b00aa001c4538d15022e044c2ee80551a2a21740b180bb066612ea0b1c18b21b1045e42e818b217503765ff829881b307040f180d8819712040c0404b872a012a033c5dd07a633a2025c04b00ce414a025c04b084e032a025c3950096019c81440cb872a019c02580cb0cba40a2065c06701962ce45c0853504ba045c06e8f15001a058c009820b1ee5058e78a8051086d037603380cb022e14d459c8b8104ba18bc12380dd1ece0f2c42c9103198a32ec26a8b4919723da206ec0670196037408bc53516722e0412e810d0c5e07647ca8f4d0bba32e411090b1035a323400982dd09a5037600683c68197012c03383951efa121c795406780ce19740b18067077218bc1e4834b08160fcc294867501961384008849d002e110c76583470356174414a40cb8c5e102c1f9852907920d2c33a8415019605b48158f7b206240b40f28367205e20642be8705077a0f1427685c10dfa066481940db8492015c1da84ff06a608c419883b3022e087c1b5891103c245e464f80dd0e2d019e03383b901b6109c80240db80ce3e0c0338357082e091c06d8a2509ea0b4c6974417821a411a1abc06702c70ee480240db9672105429a816309fd019e20b8b8100ce2ce42168381082a14141b68f591eae09241ab80db1ea9069e0a681a702d1109e29a8ce5167108ae476822b1e61105e1dc8f2906db0144213410d8a6a2ce4317810d0a1d019e033836d001a28941448f1086db0db451283b51e210e2e5a1832686db289420b801300a20f1c7b882d306da0e2c4ac8fa91f4a19fc7d5441780a20f1c0f48eb2878f014411083c7048e21340e6828d06f5019e3178067167214d427c850f1e922894006841689f32ce420a810d002613e2033c3b90c5e3ca47bd901b009a1aa4110806720560d0c06a902e8a2b013413a450f8d52143c2c8875e8a1f3cc4585814689ff015c1238b2b064d13e67708f911e92078c05a82470ede29b438b410d8a6a3cc408681468773119c19983b889eb3ccc7eb800900263b4a027c04f00aa3c321dcc04b208e012c82984f500960ee427c90550d2a416427ec01109d23b4a27cc04b1e66013c0088ed309cb002413a43b98d52012c31784e520b2221c1dc8f330022013c76980091a2a2134124912289eb012c7c1804b09de411a279c227051113be35484eb85da440c08744e983d61312272c62f0bce221c82344e18c5e13841f883f50a520d7a270c42d017e0d7c06544d98bda169a26acf650d4e) (ReplayFast.packedGroup 6 0xd4c1938841114e12bc04d8ef121c2183c86943ad867a048485b90b900ae23e41d7439d80ae069a19ec121035e109c22a862b03860fb4005801b002a3b0c7798eef1dda1a1c1518223073a3bd42e882310f360eb419e875687db070c02b8333047600541a982cf118221041f690d121b6183c77743ed84460fb41bd4455811a002c00a8490884f42e485d80570446071485e81c3075f42fc15183ef19ad0bee86290c9218e131417d439d9dda3bbc329834a843f12ec21a8426835f087c0d7422587ee07c210fc1c300ae0db47ac80151d561b1c154885d0831070e2f78224835f06bc31586c706da07147ac41af80ae0db47ad82a3035e3d5400a85dd197211647ae81c30e5506be1b68f5b0546015c1f78726824304847c181af1f56087c2668f10843f088400681fd0ff2087a0d7c1af1e22102c5c083331ef506be151800d044206bc42087f7043f01441998f7b0a6a2e041fb821e824304841ce840b17020eae1999004873b3ccc00a8ed307560e7480243ab9e6600241d7439d97020e741d5408f897614bc04785648243048400a8454898f238c27b8cd889233bc42638eee88ab330402b86c3099a17bc248822108aa0aa4420885d15b61064869449180ae01fc755445586563bc2090c015024211521d5c3f70571048602b862f02da11643638333092240c409083aa88ab015c26583330992102c5c084551d951326111805708b2124426444cb86663bbc265840b170240b2265c05709920a8c1f783771ea9132602b90d51de63d6c0f682a90cc9131e11181c487573d6c77983ab21b513165e18fa2809b106c02644bb8bde21ca25cc72504f112de26b8ada890f00340058eac88b300340058eaa88871e1c21fc6f315560bb221bcfeb1fee003c7f84431801e4362216c2230c810d6e111835a884f433400790c6882f08847b543ed853a069205fc529017d0f8e02e81a687a7017c0c343cd842e00d42f7900e879705fc29b43c780a211fa129c2530c450eee1c083f0877341741dac00f20ad0ea64918b10873f306c82b439d9702102c512437d86ca04d40c74373881e1f72027c04f11e63c8a1b7c5e90c450d562db85af0a6d0136026835486d70f6c299833309050d9e02f80070662229c8bc809a86c70174241429191f2125c4718a8b063a0a421aac009016a1c8419840bf817e31821a0c05109c90b4e2f08362857b0c943b18c768207213c39283cf02ea01e430884c30171019e2ee840b11ea019c674820702060f3c1ce842d087d081e20581550206475c1d4867508c60d52087c20720a2411c821862d0096417c1699053057a0dbc17f80d3118645944a3810f0bda1a94063905b20ae1d8c2388747094e1e1c90c870f053a1c6c35d410f83fa45ec35285010682043c7c142bda086411c169905d20a6411c82a82bd0652416a1b1c4a522dd0af61b18fd716220af21b1c1fd22f6005c0098f830e463b4a169c62d208641540fe917b05a63b4c59488f085a70b4c02586ab002207f43ad8f7706723e2a103d0512086411c103905486a30fdc1ae4207a0b2012c82f824909d23b4c0088f8320ae081c0fe905d0d4a1d6a182c531092e33d2057c40b092e02bc182415b8822056a132c40f0e09026e02f82650836093c04d434386a201da115c2c304550cae11081c480df106c0e2806f193905e643881788637089c07642f9844e0d720f5c1eb00550b7602f805b204d0b4e29880f084a7094c31042bd85ba0fb2150c2a10016003475442a19d5e0024786429b9e82002476b4295859e098e426885d17e108fe0de8d27037d08ae075820b837a2b340df41e985762d1a0bbc29902ee0a6a0f3c24f0b3506de24b8104812306dc17c402386e60ff43f380910045000e351800308f505660ac824f094e201c2c040dd891a098a06cc5b701b9029e0d080d8811f123404740038d42029a000c0010005050e2b38142809301245584175881205d20c9c4fb15790436213810c8177068405d4139832604e20e5c05706f9071602b83cc82b32ca40ac41718d5605c20acc32b111e2bca06ec159073d030633880c10cd902f635480dc817702ec1da80bc81930af451b40bb845602ea05ec0bd00960324150836a8193082c05dc0bb052a02f40259091047e017c1b8909681770a5406481e9009602f405d800b06520d8c16980e30476016c0088eef0396003c77881e71de9032614a80c9017a07140f442958176425405d80bd0d52004414a8eec85a7002c18d41a78a12045e6138921224d0326064822b022e002c06480bb017a005c00881a71d8908ae0f28366822f0a8408b84b9000707940014117817602f4025834305a5032605e822b0192002c11f40c98456045c1da81e50d52002c05d80bd002203240b482c705ba2c0c26c8ef4876b02ec05e800b096d0b4e0088ef8853f14243e841e991da0a7c7984117822e002c1694117822e07a2169c0bd002e0044761423f80223b820f4c04b1fd6005c05e40df81be3fda0d3c2d3034d071e4218001035d02ee05e804b0176005c00885dd047e017c1da81e300160b3c4268c0919320ee416981c7042607a21dccff7086a3fca1dac28b0052219a11fc01700223ba411f8fea87672b7404e8400817702f4008822b00163b842ee80bb00220326005800101923bc2115c2a1009602f4008822b06863b8a115c2a10456))))) (q (q (q (ReplayFast.packedGroup 6 0x4de3558fb3042a002c22a40af80aa036c19e828f015e15e408fc325228a028478583391e35028600682210141046e12c821080ab036c19e801b00aa015c3558ff1002a113c7614095801a0f1a02ac33d01b6349406d833d00aa015c04a800b1985025608f90dc811b16c42684055812a0f6c06d833d026e0154371801b0d56046c0b18483011a00340d5408d811a02520d5cf57034700540b8c155036d058e1ed86ab08ce04b40d1818e8237036c19e8137012a0f6c02a86e300361aac0d5848302e200340058cbd02360d940b1411b88ce0c9446185a9053a005408d822483ab0b9417081d5089600ea0b1c1631ea906ae1ed812d02771aac09d4163892e052c3e0413b86ca063a04ac0db067a04dc355809506ee015c85d83e5023f1aac10a409581b60cf409b8055012a120c059c3392185025600d86ab0c5a02540598057042a40b2059c01b0c5a11bc04ac0150776116202ac0e3072a120c02a8163012a1b8c00a800b023d025602a86ab042a11fc19b8f571652086c02a8327095e0da445381650762129c109881d012a1404059813b07c205243444163872a1aac0c090bb21720dc466b413782c6036c09b81ab03de0b4c1d18ff300da438a169d0eb00da3fe20f7c1ab03de06ac09b816301b60cf400d81591ff106ae06d81ab05a632b487142d382c60f6c19e813705b2120c16983a302c50b6623b81650a9e002c65e850d03cd06ae09b8163067a036c0d582d905d2002c00a8ef085d303bc35584970f820f1c0a58f5885b30564169c2d3197906ae19e813701b61b8c0b183db0d56119c24181ab05fa063a0d5c1651766079a09bc33d02c6036c1858137086e01b467080151fe60a74761824f1fe2002c0d5413781b60cf40b1830b03de036c19e8163061604dc00582d90c2d04de0b1833d07b6036c07186e31e76220c09b848285b30ba457341378836016409b82d886170f6c07184831e7605941858d2521c6220c16c430b87b6038c24181651e761b8c441843105b3079c2808cf50b521d6436a82d882c7036c19e816306160c241f2c00b19ad0c2e2bc830b001a002c1f28339015e3d7a185c46f205e02bc127830b1e5111be02b86ab042a11ba23bc33921c911be19c90de82c70a3c85e81630389115600a8eb4853f12c414f443780363fda213c3391ef910767d98eb514ce3ec219ec33d01b632b40058bbb0016107421380151dea3ba477b82ff22ca006c2238ec2884f005408fcef5023e3ba220ec41d0c5a005400584591dea102c00d83f31d861404245441d802a002c2488eb2867b0c2419e8361995a036a19ecfa31f5a0d8419e8faf084e10747d04427802a3acc2138fa50bba2dbc13a848100a245bc788442783da12147d343619f5a0d8406d810d08a23dea1facfc91f8a0dc475f43ef8b1206321f6cc1b1fe10f265e482c70e6a0abc58143bb881619d41d28032875f10ac57c43ad8f3611ba0ebc10b092e075c07d89150a460eea1afc62f0afa0fcc1fa842b06bd0e7e3178aee871308841c4439d8af2121a1c2c3f70ec60d6a1bbc7df06d717bc49240fd8ba60f2206dc0fd01b60d9e82f816b866a411a07ec0fd02d60d9c00a829086cf036c030416b82d60db47a4432b9516337447140fd81b605ac8498f91213e03f484881af0a0e015c005872906a6210446088a7151a0f8424083f7068e4254533909681fb05ac00a8ee11f22015c154885d10820d9c7a4832b0442426456d82b90c5a42541fb80fc86cf3e4484b822314ce106484a9099069718b40b6433d80363dc20b5c0db02d60bee19a8fae8193129410688e301922a2a169c00b06cd09a624b91a90ba20f0a0e5c69d093204120b5c015066a036c0b5806308ee3bda0b5c1cb05a605aa128c5311035072e06d8335039506161198a83030908ee1d084de839743a402b82a3002a437c77b822300160dea0b5c335002a036c7af81cb1dee088415c83f706ee0a8c0b590e88397036c00a81cb066a435a0e5c33508b2015c7af81cb1ded089677588f91de5087e27d83d88397088425b40f980be31ba06dc0db0396411a04dc1fd05fe03e4895809a8397036c7c882ff002a3b8402b82a8835f00547704121873e414206dc0db035e414c09090510d4e0dac8d441af81b604842339051077206bc3cd862b0d4217c40c0801b046217641c2846f154e09a440f41af81b63e0c0909051073e41620b7c01b1fad03d60fe884314ce232a06dc12101b63e8402f82750016232a06dc0db039603d400a88f900ae3bac86382a90446217433f8419219103d600a81af0242036c0e5816f066608ec11280f50bba087a112c00b075d05be00a816e8397005412880db0242072c0e1830900163bbc778816b044608920e5cee90016070c85e81cb2175094600a80db035e0484128816f0bba006c17d8643086a10dc19e839d00163bbc007834a873b0a8c02b872910de1e44281837a867b436c00790e685f703d40058ef11dde093c20d82231072144207ac057064e12bc450809b21c2436415180f484a3048406d816f047617741ce416f80ae42fc77482a3001605ba06dc1af02420cf417d81c301b5047e0078eee81b7005406d8057023e0944862411f84a23bac08f83ee85f70eb419e8121002a0bea1d7c2511dd50bee17d8333075e08ec00581111dd50bee47c82fa875f015c199823b0e52) (ReplayFast.packedGroup 6 0x1f12083c0e50382024401e813b1f5e048419a81071f2e3ac42748f9a81cb0704048803d01ca031c00b8011023e0704048814302ce0cd484d416783fa217c06380170022047c19a816321320ce4124901b0fce019c7a441638d2a2bb40b18f48828717940638173023f179415a91730416102c0cf85d7053103960e0809101ca3ebc08f8121866a3e7208fc1c1012200f40728faf0646445419a81071f36092419c87e71ef2019c7874107942a18b4787822706ba0fdc0cf40e580fa031c0e08091007a179415a8a1b037e077c10d8faf023e041c7e68a1501ca068a083c3e906723c640338f7e81cb179415a8a1504160394083829281230124090814280db3edc1f18f80807b05ac0b68167007a06dc036816702da00f419188c902d606dc2f281c301ee42bc8508763035a24a415d8f4d0f8a0c8466c403d8bca070415682b502761f140488011007a109c7e0416d82d605bc0b6817682df059c2f281c1027600440b78fae807b00f466c416782d605c40d581b7039e01b60b3806c839f05ac0b881ab036e031c0e181cf07ce42820e7c335035b3e5485780110ec6034c19288dd233e24a47a6815522e60a7432381ad0d7d070e19a8fe4836f42cc1f390008357031c2f282b519ce45cc1058155012d05c60b58171035605b60b681b3a1220f9c7f541ab82d605c40bb41a3841645ca0bbc5e502e73fe407b909e82e30ad450d81df050e05a20b5c16b002e3e8a0b7c3d31f4105ae0b580171f4205b62f283d282d7005c7d741678bca0ccc07b8fd2817b3e7c1f38f7480db0ce480e402780da0f6c0e09053004e02f4087416387ee0be2013c06d000a005c82f85dd1fae0bfc17691652206058c013816a82c7001482e83df076e11c432a9058804f009c82c8879195501b60b1905f02ce0ca40368335209501b60e0806d066a043a0b3d05f070e414c8288aa507ee141c002905d2262228c8af844702cb005c7eb416382ca417c82990510a0e058c2e785cd000a00442838323128a2284176910320aa416c7698c6b0ec607ac360841519de08f4587905882cb417c82890530bba0f4a0b1c05f022d056e048804119d102460ff82b5037e082c11b80e505260e3c0918090829743dc87990a902e63bea0a1c897156203bc13f81668277179415a87c5047e0c541494137826e16ec1e184a3015904de2048405015a0f7208fc5e5056a286c0df81df043605a41ae82c707ee0a5c2dd85d71431022e045811f0009049e0de81bb053a086c10e407d90460c0c03e8204824312941068ab1154a0b0c30e814304dd047e2f2811b848e0a245a9802a822717940df87c5043616f206bc0d700e103fe2dc815a81f31a541a540f580ae03e2077c2c30365031e10181e880ab068402a409b8032013a002c0051f0501b62f083d2800b01b48298005009e410a047c62b018e0ee202cc0570846044a002c08f009641440779047000a4164199809b20090016077808f208e0ccc8028059000a417202cc62b0096414402c86a118a210d482b84f301b620e479940f19e62073c40d40ef89de023a06dc713224e309c20a83f709021112047c08f20be415c2838059224e28a414483f706723ccc10d894f2009023e82880bd009e417c08780db02da175c04740dd944a035206dca25051102f619a905e815f1014204802f8e0a00bc03c406d817a01b48238111075501b60279043017a036c82e824700da0984057406d817a038c802804f2086036c82e806d1fae012c21a8231094e097445e40db80960ed482840bda0be05ac02790430d56023a057d059009e410c02590510836099c03682e701c63f5c8ec88012009023e19a84eb208d013e057808f06c2013a047c05501b61aac0479059092e46a41b288f90036415482d90570cf63f5c28080bd200a059419c81e720be14bc82840bda0ae1aac23d80e30296417c51282bc811f036c05e8d2500aa415c80280dd011e03ba06ed05d20a2003c07840bd81b60154355837720a2415c02b801b092e46a423d8501029628a4799404f809e02be02a8f82809f013c02a9052809f015482e80af00aa036c02780bd02de0f7c82f8ca120a1013e027801501b902f64918f310c56070c58880bc809f02bc2f780db009e17745fb805501e1013e027805502dd013e00a804e81e34014077c33920bd013e07880ef099e01541ef80af0bde036c02783cd0a1614fc0b28bc723b20e441c982e50235013e07880af00aa18b4027840b0cea33dc1d783f2809f013c13a829b0672110476340f181de133c05785ef01b62fdc0e180db00aa03bc49d83df200a415482d816501fe1c741e440bd858e110c05e40af80aa3e0c00a80af00aa416409080dd80aa3b4c1038f3300120c22057c05501b6414c802905d20b2049c82d833920be02bc828841b075212b2057c6a9015e18bc69c9054815f417419288c30672417c354862f02ed015606d833d1a4a036c19e80af0d5603741bb805501b60cf43558325228a03c402f801506ca1072078c0db067a0c948a280a10036015435580f1042a00540b882a081e3068c78b40dd81ea036c19e813b01b60cf405780550c5a047c40c8675081603c406e80fa81eb036c19e80af0d56015407183950302005416e813707ea003c17f82a91d7502be05780db067a1aac0b186311a7201547d380f51f49058e02a80af09b9)) (q (ReplayFast.packedGroup 6 0xc74075402d800a00040768091005a01142dc85b102420a44207853d04d101160168091000203b400284970382035407381210522057c00e81430ba211ec8d484c30a7900b6048800111f203b40028497005a0f441e083bd0dce17441fb91a900261404013c0d3227a336c013816705e2029a016c00101da024402d802d008a0204033826900261222033c001012200b404083f70026019a040c8f9092e2a2c19588e302aa00dc1cd8a830101019e048800101da0014241800111f204c42cf8066808b23e424b86a3097a13048d484a900f20ef42af849301ce04bc54180450111016e002813300e202e400983d507ee066c28085270906016c8938130805b125c05b80c50276053c13483bd0a3600b20a7c809082616dc2b4918682770314009848904d220246818412818b01c463a80b8816f125c351847b235212f42608c7500f20ef42af80c481230004076800509ce05d405b813b080a00cc33a8090827715e40ba88f9092e03540a780e902160e84541840b1809035624b821f02660f041de85d102d502de00080ed000a024424b813b09ce102c33a80b704d1024604880d482d71b848d44169892e04ec09980b907aa184209dc3d1080a0ef2076c0050002125c2ee876511d204ec076415b892e23a400e415191f2125c0a789152391050e24b83c30782116c1ec85b70b5e315c09284ed08262a2c153413191f2027a07cc3810621027e04f90b881eb125c1a383f7109e0f3c18080b9005e14042938363224d03b684b80051dde09dc86e40b78b0a2bf438280b7077a031601f80e6817b3f8c7718495214d029e0ec8f4a813f42fc8488b271fd5019e84f90d721d22c9c7fc403d921e0d72013d0f52152027c7fe40018002068401380bc8003031401e800100ce029a062c03d00020314033c03d00ce03b2048c1fd108611a4111814305e209f41a6828d1e1d019e000803d00ce029c04840cba1a2100c7d34091807a000406280678122019a036c0cb03ca3e92033c22303fa210c54f80cb03ca3bb2000c06d000223d4033801102b501b6033800100da00f2033c067007a03b62348131002203d2033c001007a019c076801111ea056a076c06700db0c948a28eef02c603e41fc90d880cf0ca42ee806707ae208c47483f7093a088c192919f0c7e032c33c81df06de188c31385d5063d019e1118325228a2a7c77b83391d96019c1b68eaa800300f4036800101da05440b4840302d60cd484b416b80223f2a0b4d0fd066a42d20a8c15104460c94234914502d209f41a6828d00223e520b4d0f9066a42aa0a8c223064a07f40698469228a45ec8af815122a20d34178829d051a00447878f9f034a0ce47bc4167866a428a0a8c4690022050e7e383351f2d03b601e806d00020244053d0d1080600447d3409188d2032c0f280111f490006048806d007a0bfc0988000812301b401e8091218e029c065c32502d2451416381c9035102461948091018b0bfc000d0d11dde0004154409184460c940fe914522f62a7c06280911df103161118325228a2a7c069894703fa217c8bd805f0afe457411e80911e0e3c2478282bd0ec61e3433c849b19dd02468a882ab069901b604890c701da004404880ed07ae083441183f7007a01b40654091807a024407685f510460fdc2348223064a467c31f82ff225607f442f814300be04642bf80c52261050e031909081eb0bec7c840ed807a02440768387026203d487d90ad04ee3bfa07ac03d012203d40988325228a050c0b14131864a45141118a9f1dc2047e19a8ef681eb03541929145044611a454f8eb1066a3b0206ad097014b0cd486f4091865203b400880ed104623a42518091101200bc22f843d0a6e0f5c2ee815107ee0a2c01e80a5069e0c94144919f02623eea052c0f510460fdc11a80a5019707f408f885f1f660e245ce40a590460fdc00f85f5044611a40fe835b064a035442f8345233e086431f82450a9202944898a43148e468c8dc85710e861084065833a81db024401e80ed064a45140b1ca25153e3bba076c22303fa210c54f8ee904463aac77980ed1ded056e51282891f4d024601e8091002201b641183f7064a467c03690c7026311a4098842c80db208c1fb85dd00da42ec08fc2ff2256022c86f406d864a467c234842d00da3ed43b18fb680db0bfc895805f0116449c41c806c812302440ad8325228a047c111827b1dfd047e2ee8a9f1e06047c19c82c882b704ec86340918122050e0ad81432175056e192914504462a7c77481438bba047c1f182c8823f206c56e88630795024609d8091023e3e9a09dc325228a088c2348a9f1d650486090813b1526101c78b413b8512100c20b4121864a45141118469153e062a08fc31704e9044e7a48ee12132002414a40e582363e4a063c11b1f41030e08d8f90817b030c05e85e51fe203dc84b40c3802e179408d8fa6815f02bc2dd8943079e1c1205ec2b50382030c09d80110179030e67380c7056a179407291730416055406190de820f175c2ea825b0f4e19ba072c017056a02f60898fa68123017c02b8fb28117141c898403da0ae009e0e0808b004e024401e80e5017a00440e080910276005c0bb833505da440c08390951dc21b0484c410782c6426a05ec1c1012200f4083811f017a0cd40e0811f1f2102f600980bc823f179415682b502b6) (q (ReplayFast.packedGroup 6 0x1e84013404b8076011e0be8adc80730bcc0dd402783c21d7a003c4bd033a10a43c580d08003000405d8007061a179435391a90a4a14041ca811102a6173424b836500d6139c0e08027021e01740fe82ed0e26449c8bd88c5082a0fdc1de83c5015a4154769804701524162013c001000e0e5418685e502220ccc0a94007804e000405d800720a6000405d90550072411c0fe917b017600147988011058e23c476940398002012c05d905100be415401c81fd20ae45ec007905d008e416406d85011015011e00286c119a500e6000804b0176414482a80050072416421a808f20ba416c2d081648073000405d905509fa0012013c0010176001c8298001009602ec82885dd004e416421a83b8804f1774000804b0176414402f800501ba019c0d38152800f000449c803900b6009c7a4862f00a2011c0cf840903fa01b4003802900123b82023c0011272179406140398072009c00089390bca0044849909100de425c1f180532036011c7a4406f800224e402f85e52132098c5cb901b008e044a01cc027000224e42f2909105b63e42015c75108d9009e01c80010bca01bc01c80110072009c00085e5005618bc00b819f0812101403680790e0a21d427d80e9053a03dc06f406f802e011c07b83331fa100ae01385e503fa00ac02f8179000e3bd40048f5c8073009c2f281fd023605e47d6402b82f24302013c00100de1794614862f197210d4013802b002e067c27183f70e0a21d41e282ed064603dc46288c91fde3fcc4a48ff0805701bc00080270052179421a802b00721ab403d406f8002179421a806f0002179403880f70112005c02380811fd902260fe885f05da440c02f82db17e23ea2040c5e501ee0f8c7e8406f80e200042f28435010200042f2843500be03dc16d8f111f523dc40098263059e00240378eb28103017c00885e500f70bb40fe910310be09d45f88f5900123bc2038c071000224e400b81b280e31794063405383fa217c3f3823d0c560c8c464822707fa014c64e89290c7e140420a87610cf2024c3ae406d8b5e02fa033c01102aa0c64022870516262a2c1e0802f043d016e3178956808f005c0aa8319008a0044382803e808b103c08e4039970210140138439167100ae07e8c288053179409b40278d4214a43ce8c628003000424b8027005200e400b8011005600fe545864711c500ae01480010072004424b8027162e31c4205887508b600fc56f84ed005500fe01385e5000231c424b80290072004400b80330c8e039c21d81bb03be0afc15d86db0eca070417b889b10ea116c25c82010c36060c083825f06ae0dfa01cc001004e31c401485e5092e21d422d86db007200fc061833302363dea01fc497151600fc06a40398002009c24b88e910ea31c422d8029097207040ad84c30172149c280840b0bca0fdc36d8cdb204e0ccc072403398e217940df843b228500a600080270bca125c43a8c7108b60fdc36d8765005200cc01c83d909da02e428080448073000401386db007200a4030849710ea31c422d801701b200bc0bf8527028d00e601385e50002125c43a802918e2116c01c83d90db61d9427680b9006614041fb804599b60bb48819091066a052a01cc0270002125c638887508b600a401981c1082615a4053815b0212039a019c49702ea15e4085804501aa040c8e540298002009c2f2849710ea31c422d87650052125c0a780a680530004013849710ea0f54638845b09ce05d430885b502d1009e0008497004e33d435587c10b0600a401c8033002e00441d28a7d020900ce01c8001004e0c3c01485dd0b9a125c3e086ab19ea139c02d80330dde005c0828c970c2e0a641638659053a33d428d87c10b06140414581c100ce043c02f806d078a011c0c883d90a2602c4230823d0cda416476990551676415a033c60d00ce017c03681910a2602c411e8a25059901b61de87e507ee117c22983e1179a02c2033c39d06ea3be202dc011007300140008027061e177435584eb00da032a014c001092e009c3e08cf50b061aac27381750af200b408580291a4603e4308402d82ea139c02d4029800215e40ba849709ce075a013c00111f2125c01680670102009c00b8151074a0e641958135005200ac244847d04d2174420783c109da0f62015c497026601c4255840f182500a600088f9010200b40338497004e005c0a88399065604d424183a50e4a0d1c1cb83f700f600a416e80888053213c1e7872500f200e40c8858f016208f4176802b2206078c01481cc8073019c05c80d70b1202c411e82ed01ea440c01c80bc804f009c1b34033814e125c09a80330286130c25f85d12352181c29e8d2b077900ce0538497091211f413485d110122a5a013c081012200040168067092e029c030801701b2009c01984ed011a0f62019c3bd0fca202449f4027800200b40308081002e05441cc86a32352125c0828c9701b2019c05384bd098201e401383bd08c600cc058823d012223e404f8323064a44548a2857f02c5009e000802d002e1a8c8d4850100ce02441fb800111f2009a053c13300e2116c0624091800217743b2884f079e125c1a38725005a019c4048af101890226044905f0a1a4142044d1270666412201cc03903990206008802c80cf139c24b8175002e15e40088151008a016e20580330ce901161cc810b02c2) (ReplayFast.packedGroup 6 0x39201fc1f50bd600fa03fc07f1db9009e1c78026810f0ca41424083a2de102c43b80b680f30e841cc823714f5016602f824f08360e3402c86510131019e0088ed900cb002c00e84512029017600e90148097026c821402b85ae12c48af802a808f13947a8400788e6001a01fcac70c4100de0009072803b007401f8047129e206c2ad812100f1007601b803f129e007440d840b06a900de01b803f076500de01f8047129e206c2ad852d00f200dc03387051516043409280c8807f00dc8f38155007e03b401f801315ba012c206805c809700dc02580370026019456e817b007e019c0aa82c5007634c408d80ff0151019656e805d82023362025c3a1046500fe00b8011007d01060208670807f00dc03381550192021a01bc81b024202340088155006e16dc2ac8017072d00de01f894f011a027403c84c7057600da01fc08d007e033400885e500ca017453d804a807f023400881550106156c01f409d811a0554022408d811a027407f82d5007f0554051870500f22a2c092803e8147103c04184630b7502762f2881b0a4214b405683c104ca0efa046c81b011a081c2958028811b044c00ec2510039021e11d8184803b125c00e40478802117c4a7401d91c62a2c18e801d010e2b7200ec8e315160c74033801d014e00de02382f2803b00dc4718a8b063a055400e804f003606c4179810504e609c42ea81dc803b00dc545801d02022b7201bcc1900ce206c28d852704362a2c0aa80150022004c01b8129010601e4430845d01da09c4000907b15ba020c1fb8f8d146a19cc0f880a320ed019e0888067071e0e64159815702ba0404046408782020554200810f013a09348e4839316b9019e05f811100ce0554000907b0816021a05fc0bf11c6125c1ed80bf11da044a05fc3db02aa0abc159810901c2341c01d80bf023503863548112817f0e4c1fb80f102aa03842d78125027e0634183800100ce044410d829d208602fc28081fd038e449a05fc067017d03860888001055e03c4070811d02aa05041fb83db0822103c0c9807907822e142c9859502fe2c347c6805701d6046208ec11d0243162456e411d8ab602a2084c0f101c205543558d230f8233d468381090a4e047456e40f181e2125c54540f195160f6c09181210022004c078811282470acc03385610256253a090ca8b07b604840aa849d008a01e418c811282430acc03381550242048c0938087810e04ae08d8232824f103c03c817b15b9048e088801c82431274545411d831a00441cb411b82aa020c140894e8227055440d8add0b1214dc2db85590ab62a2c0418101006e0e5a088c0670135029e4718a8b063a029c8c783b2821f00dc200410d865605544718a8b071e103409180ec816b0bb455582ff22ca1bc421f86b50e8a11aa039c00900a202d4120824b027201ca083c5e5056a082c54740c381864722081c01101e503f629980da809b093c02640f998363e3207bc6ab06f903d6151842e81e70c247c6406782aa0ad403381bd19b206fc19082f304e60a4a076c14507de04fa075d07b0836420a073c5bf0e6e1c0a01ec03d1f5e24e4027403d809e0adc7d585e51f4e034c46e80e703be07e47d282b5243206fc7d6821b007a0662073c5e5024d037e2248c1681b331c424b80d9067d035e06f8d2501ad037e06b80df0d56013c13580eb0bd607e410785df04a6039c381846119f6171461082b103aa2faa073caaf0e5e1cda06fc0011f1a03ac7d580df1f5e3e9407682eb1f5a0c9446180e681db340402740eb81ae0adc02740e78b52185c14e82c717ea1d041fd40e582920e2a06fc0d701bb1dac02740db8c560eb45d740d780023e3206ac1f30375032e0208bf681870c7419081bc806b120c0208034811307dc8c540418002032c2f79081008203f47a28229001a030c2f3907f05fe07f44218adb1db2022459a90148113173404440d1801a1452044c4e3018e1c1404440418bde179c2f680c30082032c83f908120f603447ee8ce31086299c47740d1a10e0bfc8b28447001e4222065c0410bde410a063c42b0a56314a062ca6117a624da020c5ef018e41ec50a80411e8a01442728ed8808317bc2ea80c50bde19ac06185ef0bda031c83d85e720fe17542e985cd0026067c1fb90810082308410d80d121120434065907281a30d740659085056e41ca020c5ef0186004c2f684db0b9a065c24080410781032e17f9165210e3f7426d82d705961684236814d0e36246484240c78bde030c06385cd0c86017c19984b52102045c0c385012112014c49640c78bde1754062d1d520e5030e2f7800120f902fe40d8234817b02fc05e908321023b64111800b071a17fa05fc0bd21023b64111800b06664054064908505460cd41bd908900be197483d40bd80223e3405d8223210102ee0fe885f0173106484140b793220fca054c40f00f1029e0aa8011002e072a04fc40b01e50246541829880d7017c035407b80f6426a047c5e5011d009e3548026811f24dc3e2823f0732300a013c62b004d01f6008807c811b4874149406980d222ea044c3c307820f541c04081a06610d4817407ba12e3d2418d909e80e3178c038849905862ac434e849f025603a2038c499058620dc19740698b5e160c034406f80a23c42036c50102920512035c0511ea1019e15a86fa80bb0afc11781be804f)))) (q (q (ReplayFast.packedGroup 6 0xd7c05c4027802242047c6801d1e8a089c06890430052031c05d40138ff20d0a007c0450002013c7c68ed920e6003c19182ff22ca015c15b90811816420c009802717c9003e17f916500ae003c8404057a112111c46f404f8002004400c8ed8808b00048434025951a253401240418192026a01fc09b03f2006c0ed82e305de33ec16082090e1100ce17280328077015c0374033813634d412c803a805f1794252822a805b1e9c3ea85850eb100860fc85ad0bca0bbc3d28d3504b20de4053826700421a843ac82390e31008600186310a7e083c37b859680170dcc017870516250016001809b0bca0054135801b23aa0ad42eb8cfb0f8a06fc8b9835908761d244a185bb04b212745f18a1d0081000e000802d007e000c2ee8aff21120cd4187803680070014001800b001a0684016803f21023d1476c801d013e405483d8333006e0084843800f031d0086016801d202a115c02c4003805a000c0794005805a000c00280010ed6422436d8007866a41ca001c001008a00b40108007007e00cc027805d21121a9c00781810006411202ec02d1e5e23e418d9084809f001c010802d00663cbc11388f9210a00fc83d80d706a22bb2019c02d11f2421401f803320f6035c1c28aec806700b4010846707b600cc232804f00b30ce4844404f809e1aac01f8181005a008400780070006014c7a3404f805a119c01083db00661194199803f06724224353800f0302000c83c4033800e00cc01688f9210a038c84487631e8a24a44838843014100860738020808b00b484040218bca0c3401688f9210a17940039089092e00844a186ab07ee3d0c17c9074800f00cc3558767005a00048218045005a000483d801100be01fc000802d008a41ec00880070d56017c10a802d20f6002c00e80f7001e3b7a022c695007d00ce00b8032800f1a8c3b3803f0bda1a8c47c80170066001c1b28068800f0114008800704f1011625e848d0f81001e351803f0852033c022840f010a024412b828301620624339813d05bd000e47c803f01b6001c001403380b200b600c804f096600cc01f805d013600b42ef8aff003a0182019c02d00ba026c01f801b006500b604d803f0bde00b42f28872805b005400d805d013601c40168075213e427484d9097212a1c743b1832511861aec35c829d090211f423c80e90ba213c4061407580ba026c0388075003600b4075807b213e0ce4033407580ea026c23982d080eb024c2e8847b0a2e148c01f85ef0132123c03a4099807e18b41f8874f08ba0302049c523007e18b400c809b06d611d404c91c301460e4c07d809317e60fc2051c03f0c5a006c02e85ef0f560bd433b866f03ba1094583409983a200fc12a8259013606ec497826d1601017636d809a8077006402785ef0e92289c01d403f807e185c02e80a501361c2400c801b043600b484c81c50151019e00e901a807f029420f805d014a026c0fc8ab1013607e42ef85eb007e03540dc831304a6019c04c869280cf094c051862480bb03e4000805d210241ec0338037005a306c2ff4067816e421c02e907b01ba019c84490810db6003a033d08702b23e3403386db2085017606e83950002422419c805c81bb03741ed800101ae0cd419c8037060a405206ec00100d6420483d8f45044e0ff417f8325064644ac8cf9115101a086205bc6a306ca029605286ab23aa000405b809b20fd02de00080df01c2037405280010516026c05b822303da3b640e280110151038600080e081bb000406e80e18136420206ec0a50002037406fc09b2105037600088f901ba026c84240dd8cf60c9445f8601233e451406f80dd016e32b482e40dd844606a4359863c814b03840528001210102960709097066640b42bc801921763e9c06e80a481c3038484c80f9038203c207cc001210503860708037005a000419990150af2005c07c907a81c303f4070909481fb038433d88f92136026c3b5909f064a1d8c15e88bf169a0faa078c02d0036420a02ac0551f1903ae016909080b3016401b40e7802e00b2070c01b005902fe3a48038808701e461087c5125e010c5808393048500ce0fc84b30e121f140fd8042805b016400a80330af200cc01680be819b0cd47af4033817e03340708335066600cc81a40a5814a0cd460d90e481c31dac05f40d9803a409a066c01500b1032601f8708817f026c02cc00100b20cd4066405980020164064904280b3000402c800d1e8a02f600e866a80b3000483d805f00b23d1411080bd21060e347c680111db20aa406c8841190502f600080591e8a02fc47c9085036a0ccc19a82d7202a422407e908680b3000483d805f017e02f476c80111f1a0b3c43783352112016484188f9210a1e4419980e1210d016602f833122f2016205ec00120f602fc06c82d7210e02f4072c335211102f600080bd0666038607e901481b3017c154886f069223e48424033803a0362016c175092e00cc0168647021502fe05f8feb072a0cd47fc40d7a0f603361ca90888193179419a830d211102fe05f809b0bca00047ee83351ff212ec00c8ff307da3dc205fc0011fb902de0009042815b00747a440a981ae3e42053c70319921882051c4610d2502763848d3505de00fe01f85df03f217ac1298cc901ce2faa04cc5bf0e6d00fe2ef803f158e33243814035842e00d480c408d8436) (q (ReplayFast.packedGroup 5 0x3e942f581f900361c2449780431602023401f809d01d900ae00185e5000a00047a98f4500323c4460d8f59086a3d74069801b00563c7a010c00b000a0334005802900c6002c01680190042005408f402d80020392010c3fd044e0cd415c8fae8017000c00280290002424c84890731e920ff4005909f011622743f880191f220e0c0d7400b805242440028f4907fa000483985e50016425403e85eb03f2006c77080430032002421a8ad10b31002e0028f490052424422680532131001600180050042000c002800b003a40a2005c003005a00142f2800b015500160148005003a409c1999091127202ca002c005006200740179096806300b4656801b000a007481690dd053e3fc2017c3332059002e1358f3b17da02fa002c02d0bca002c0178019007a00740028c1b07c640ba017c3e300cd002e01680190bca002c0178335066600748188f7b206a40ac60d8081003616847e8402f801603bc552820d009213ec20783d8804b229c012402d8006000483e802920f60074341400b80060004005907d005e000c010d093003a0452005c0290002002c83d802f21220ccc06c400b8bbe00040058021006e0f4c02b4021800202f4005c709045a177c0fc80190bd6017c1b9802915620074005826d0b5a03140108041005a151c08b402f8bbe07e449782b704d632b40648033007100a6014803107b6009c000802f202a3b2c44b81fd0032086c42f8f7b08320d048178a151e5100be00e802f0053000c1ed802700523bac0189029003a0d047a940298052006c02c80310076406c02e80ac8077034c2f2802907b6009c01d8ec300563bd42f8833518523bda01dc059006200ec1a08f2900b6018201dc02900321794069801d007609d40048f1f066a00ac7af839f1eb900a601883db004e000476c9015003a00a202cc05907b6009c034806f056a0074047406f84d601641ed80270bca006c15a9173003a082a034c0590bbe0ad400e80af041614ac0a24059800600c40009015195a40cc135903107b6009c15a8087003645cc67d8fd1099e348481584b10e3a065c0e98cd4806300c4001812d0666424c49c809680630f6c01380d322be00c402c806906660172034c5e500f2000449c82b5020e068c240801b160a422202ec3db004e0d04770405980620ccc7a4893906723d7a018c00301a6457c2f2812d00b645bc04184810bae2c148ea8333213d00a61a08f44804f000401880150052410c0139015066600dc0088f8d03fa217c84080590006179402d80cb1e8a089c05c405792724222027c33320e500a6013901500223e34081800d1e8a102c8408afd03fa088c19c885f2112) (ReplayFast.packedGroup 4 0x12c04d800b00120884028800d0d5e2a94194908107ee41cc0fe833300260d6a005c001000a002c0258433000a026c005908100960f6c76c801100aa007401a804f0006001404d907d0a12017c14581170672306c38987d12112420c20a84a70da6003a005c001000a026c0138ed900ca012a004c0011e89001600580030012001449c8f5f0bca3d4c0148f5100d6061a004c003004200a4002806b0002005483d907d006e006476c8009003e011449c90890a0e0e9c7ee80170006000400a80191db200242f28021006e41f4014907b000a01ac7c6804d0036420c0659088803f005401082ad006d006600a8021006e007c1568003000241f4014800f20f500560058019127200142f28089004a00a400a40258012000c2f28029000a01ac77b81871dd50066014802700323ba2010c28b0015006e1a988c1004900660048029000a005603582748017002c0028f5700024204014806b002a1394777400b80520014035800b004e011c774400b8016008401580010666006480a801b1f1a306c029908280370ff41138029000a01ac00080111db2002419387f5114201dc03683e080330064010800b0056005419983fd044e00b415c801b1ef500b67598c1b00a63bc200dc00b004200ac1fe82270bca00a4002806b00120ae40298fa9089a))) (q (ReplayFast.packedGroup 2 0x460018001000a012c04d800b001241f4007908900a2088419c8335006e02543528325228a10bc022829d05260b1c05a84db002e015415281fd10be065419687f11c46009c76c80730eda0ffc840400f800a000404d800f210a0014000804b0136002c0048325228a03d421784a1006d003e39e80050002) (q (ReplayFast.packedGroup 1 0x483e804b001e42240058009001a421419a8037064a0bfc0fe80950fe24514895885f0d4a10bc022829d05260b1c05a84db002e015400880232101) (ReplayFast.packedGroup 0 0xc00080050136003c8448329000d000e00180050136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37639 : (runProg 6 (evenMask 217) (s37639,get4 s37639 0) p37639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h35 h50 h51 h53 h57 h67 h74 h85 h98 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u93 := (R u29 Z1466 29)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s37639 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,Z7382,(R u1 Z4 1)⟩,⟨Z1028,Z4687,Z1028,Z1028⟩,⟨(R Z1946 u34 34),Z5362,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6366 u35 35) u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3613,(R (R (R Z7600 u35 35) u99 99) u118 118),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1241 96),Z4922,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,Z5504,Z2136,Z2136⟩,⟨Z2852,(R Z6656 u118 118),Z2852,Z2852⟩⟩,⟨⟨(R u67 Z543 67),Z3813,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1418 32),Z5019,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2295,Z5764,Z2295,Z2295⟩,⟨Z3035,Z6865,Z3035,Z3035⟩⟩,⟨⟨Z766,Z4091,Z766,Z766⟩,⟨(R u32 Z1628 32),Z5203,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),Z6044,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3207,Z7081,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z152,Z3451,(R Z7439 u118 118),Z152⟩,⟨(R u21 Z1101 21),Z4756,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2001,Z5405,Z2001,Z2001⟩,⟨Z2676,(R (R Z6414 u35 35) u99 99),Z2676,Z2676⟩⟩,⟨⟨(R u67 Z333 67),Z3665,Z7705,(R u67 Z333 67)⟩,⟨Z1311,Z4939,Z1311,Z1311⟩,⟨(R u98 Z2179 98),Z5548,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u113 Z2930 113),Z6706,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z591 u10 10),Z3842,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1456 96),Z5053,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2331,Z5814,Z2331,Z2331⟩,⟨Z3061,Z6924,Z3061,Z3061⟩⟩,⟨⟨Z883,Z4215,Z883,Z883⟩,⟨(R u96 Z1652 96),Z5234,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z6118,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3252,(R (R Z7137 u35 35) u99 99),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3495,Z7487,(R u67 Z177 67)⟩,⟨(R u21 Z1151 21),Z4803,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2035 48),Z5435,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6508,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z366,Z3706,(R (R Z7774 u35 35) u99 99),Z366⟩,⟨Z1351,Z4960,Z1351,Z1351⟩,⟨Z2227,Z5583,Z2227,Z2227⟩,⟨Z2973,Z6747,Z2973,Z2973⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3866,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 (R u29 Z1521 29) 32),Z5071,(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,⟨Z2347,Z5860,Z2347,Z2347⟩,⟨(R u29 Z3109 29),Z6958,(R u29 Z3109 29),(R u29 Z3109 29)⟩⟩,⟨⟨Z936,Z4307,Z936,Z936⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5284,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u112 Z2482 112),Z6244,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7157,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3530,Z7539,Z247⟩,⟨(R Z1197 u85 85),Z4865,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2073 112),Z5473,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2827,(R (R Z6586 u35 35) u99 99),Z2827,Z2827⟩⟩,⟨⟨(R u74 Z501 74),Z3760,(R (R Z7791 u35 35) u99 99),(R u74 Z501 74)⟩,⟨Z1388,Z4992,Z1388,Z1388⟩,⟨(R u48 Z2254 48),Z5668,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z2998,(R (R Z6830 u35 35) u99 99),Z2998,Z2998⟩⟩,⟨⟨Z721,Z3885,Z721,Z721⟩,⟨(R u32 (R u29 Z1573 29) 32),Z5133,(R u32 (R u29 Z1573 29) 32),(R u32 (R u29 Z1573 29) 32)⟩,⟨(R u112 Z2385 112),Z5960,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3158,(R Z7011 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z991,Z4463,Z991,Z991⟩,⟨(R Z1896 u53 53),Z5332,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6296,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3335,(R (R Z7344 u35 35) u99 99),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3395,Z7404,(R u1 Z36 1)⟩,⟨Z1037,Z4711,Z1037,Z1037⟩,⟨(R u98 Z1955 98),Z5376,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2660,Z6376,Z2660,Z2660⟩⟩,⟨⟨(R Z299 u66 66),Z3617,(R (R Z7604 u35 35) u99 99),(R Z299 u66 66)⟩,⟨(R u96 Z1247 96),Z4927,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2161 u10 10) u34 34),Z5522,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z2866,Z6670,Z2866,Z2866⟩⟩,⟨⟨(R u67 Z547 67),Z3820,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1425 32),Z5029,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2313,Z5775,Z2313,Z2313⟩,⟨Z3043,Z6873,Z3043,Z3043⟩⟩,⟨⟨Z773,Z4135,Z773,Z773⟩,⟨(R u32 Z1638 32),Z5209,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2431 112),Z6058,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3222,Z7091,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z158,Z3456,(R (R Z7454 u35 35) u99 99),Z158⟩,⟨Z1114,Z4769,Z1114,Z1114⟩,⟨Z2013,Z5417,Z2013,Z2013⟩,⟨Z2680,Z6428,Z2680,Z2680⟩⟩,⟨⟨(R u67 Z343 67),Z3671,Z7711,(R u67 Z343 67)⟩,⟨(R Z1330 u10 10),Z4944,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2192,Z5558,Z2192,Z2192⟩,⟨(R u113 Z2937 113),Z6713,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z606 74),Z3852,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u29 Z1472 29),Z5058,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2335,Z5827,Z2335,Z2335⟩,⟨Z3078,(R (R Z6937 u35 35) u99 99),Z3078,Z3078⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4235,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5253,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),(R (R Z6136 u35 35) u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3258,(R (R Z7141 u35 35) u99 99),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z187,Z3501,Z7514,Z187⟩,⟨(R u21 Z1161 21),Z4809,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2044 48),Z5439,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2797,Z6520,Z2797,Z2797⟩⟩,⟨⟨Z379,Z3713,(R (R Z7778 u35 35) u99 99),Z379⟩,⟨Z1363,Z4970,Z1363,Z1363⟩,⟨(R Z2236 u99 99),Z5597,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2984,Z6782,Z2984,Z2984⟩⟩,⟨⟨Z671,Z3873,Z671,Z671⟩,⟨(R u32 Z1531 32),Z5083,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),Z5865,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3132,(R (R Z6983 u35 35) u99 99),Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4339,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1840 u34 34) u35 35),Z5300,(R (R Z1840 u34 34) u35 35),(R (R Z1840 u34 34) u35 35)⟩,⟨(R u112 Z2487 112),(R (R Z6260 u35 35) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3320,(R Z7165 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z262,Z3553,Z7551,Z262⟩,⟨(R u32 Z1209 32),Z4877,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,Z5483,Z2084,Z2084⟩,⟨Z2831,(R (R Z6596 u35 35) u99 99),Z2831,Z2831⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3764,(R (R Z7795 u35 35) u99 99),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1400,Z4996,Z1400,Z1400⟩,⟨(R u48 Z2261 48),Z5681,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3009,(R (R Z6848 u35 35) u99 99),Z3009,Z3009⟩⟩,⟨⟨Z738,Z3983,Z738,Z738⟩,⟨(R u32 Z1577 32),Z5164,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2389 112),(R (R Z5994 u35 35) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3175,Z7020,Z3175,Z3175⟩⟩,⟨⟨Z997,Z4579,Z997,Z997⟩,⟨Z1905,Z5342,Z1905,Z1905⟩,⟨(R u113 Z2603 113),(R (R Z6316 u35 35) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3351,(R Z7348 u118 118),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3430,Z7409,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1041,Z4727,Z1041,Z1041⟩,⟨(R u98 Z1968 98),Z5381,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2667,(R Z6384 u118 118),Z2667,Z2667⟩⟩,⟨⟨Z310,Z3652,(R (R Z7697 u35 35) u99 99),Z310⟩,⟨Z1284,Z4931,Z1284,Z1284⟩,⟨(R u98 Z2167 98),Z5529,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z2888 u118 118),(R Z6684 u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z557,Z3825,Z557,Z557⟩,⟨(R u32 Z1432 32),Z5033,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2317,Z5787,Z2317,Z2317⟩,⟨Z3047,(R (R Z6892 u35 35) u99 99),Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4171,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5216,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z6076,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3229,(R (R Z7119 u35 35) u99 99),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3463,(R (R Z7458 u35 35) u99 99),(R Z162 u3 3)⟩,⟨(R Z1142 u85 85),Z4778,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2024 u99 99),Z5423,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z2731 u85 85) u118 118),Z6435,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨(R Z350 u69 69),Z3680,Z7716,(R Z350 u69 69)⟩,⟨Z1338,Z4948,Z1338,Z1338⟩,⟨Z2205,Z5565,Z2205,Z2205⟩,⟨Z2958,Z6737,Z2958,Z2958⟩⟩,⟨⟨Z622,Z3857,Z622,Z622⟩,⟨(R u29 (R u21 Z1480 21) 29),Z5063,(R u29 (R u21 Z1480 21) 29),(R u29 (R u21 Z1480 21) 29)⟩,⟨Z2339,Z5834,Z2339,Z2339⟩,⟨Z3092,Z6948,Z3092,Z3092⟩⟩,⟨⟨Z920,Z4251,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5269,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2474 112),Z6148,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3264,Z7146,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3510,(R (R Z7531 u35 35) u99 99),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1167,Z4817,Z1167,Z1167⟩,⟨(R u48 Z2050 48),Z5448,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6570 u35 35) u99 99),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z392,Z3724,(R (R (R Z7782 u35 35) u99 99) u118 118),Z392⟩,⟨Z1372,Z4974,Z1372,Z1372⟩,⟨(R Z2240 u99 99),Z5623,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2989,Z6790,Z2989,Z2989⟩⟩,⟨⟨Z695,Z3877,Z695,Z695⟩,⟨(R u32 Z1535 32),Z5103,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),Z5870,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3139,(R (R Z7001 u35 35) u99 99),Z3139,Z3139⟩⟩,⟨⟨(R u67 Z968 67),Z4359,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u98 Z1857 98),Z5306,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2508 113),(R Z6274 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3324,(R (R Z7298 u35 35) u99 99),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z267,Z3561,Z7566,Z267⟩,⟨(R u32 Z1218 32),Z4905,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5495,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2836,Z6608,Z2836,Z2836⟩⟩,⟨⟨Z518,Z3771,(R Z7803 u118 118),Z518⟩,⟨Z1407,Z5001,Z1407,Z1407⟩,⟨(R u112 Z2275 112),Z5694,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6852 u35 35) u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z743,Z4015,Z743,Z743⟩,⟨(R u32 Z1582 32),Z5184,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),Z6008,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3182,(R (R Z7059 u35 35) u99 99),Z3182,Z3182⟩⟩,⟨⟨Z1015,Z4615,Z1015,Z1015⟩,⟨(R (R Z1920 u69 69) u97 97),Z5347,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2616 113),Z6336,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3372,(R (R (R Z7365 u35 35) u99 99) u118 118),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3437,Z7419,(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4739,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1991,Z5394,Z1991,Z1991⟩,⟨Z2672,Z6398,Z2672,Z2672⟩⟩,⟨⟨(R Z323 u3 3),Z3658,(R (R Z7701 u35 35) u99 99),(R Z323 u3 3)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u93 93),Z4935,(R (R (R Z1305 u73 73) u81 81) u93 93),(R (R (R Z1305 u73 73) u81 81) u93 93)⟩,⟨(R u74 Z2172 74),Z5544,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2921 113),Z6696,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z574,Z3829,Z574,Z574⟩,⟨(R u96 Z1446 96),Z5042,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2327,Z5801,Z2327,Z2327⟩,⟨Z3051,Z6898,Z3051,Z3051⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4191,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5227,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z6092,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3236,(R Z7123 u118 118),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3488,(R Z7474 u118 118),(R u67 Z173 67)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4796,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z2028 u99 99),Z5430,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2754,Z6444,Z2754,Z2754⟩⟩,⟨⟨Z357,Z3699,(R (R Z7770 u35 35) u99 99),Z357⟩,⟨(R u74 Z1343 74),Z4952,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2214 u35 35),Z5579,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6742,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u29 Z638 29),Z3861,(R u29 Z638 29),(R u29 Z638 29)⟩,⟨(R u29 (R u21 Z1486 21) 29),Z5067,(R u29 (R u21 Z1486 21) 29),(R u29 (R u21 Z1486 21) 29)⟩,⟨Z2343,Z5852,Z2343,Z2343⟩,⟨Z3103,Z6953,Z3103,Z3103⟩⟩,⟨⟨(R Z931 u81 81),Z4279,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 Z1755 98),Z5274,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u112 Z2478 112),Z6164,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7152,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3519,(R (R Z7535 u35 35) u99 99),(R u1 Z207 1)⟩,⟨Z1192,Z4840,Z1192,Z1192⟩,⟨(R u112 Z2065 112),Z5467,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2817,(R (R Z6575 u35 35) u99 99),Z2817,Z2817⟩⟩,⟨⟨Z404,Z3739,(R (R (R Z7787 u35 35) u99 99) u118 118),Z404⟩,⟨Z1378,Z4979,Z1378,Z1378⟩,⟨(R u48 Z2247 48),Z5649,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2994,(R (R Z6809 u35 35) u99 99),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z704 74),Z3881,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1559 96),Z5109,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z5930,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3154 u93 93),(R (R Z7005 u35 35) u99 99),(R Z3154 u93 93),(R Z3154 u93 93)⟩⟩,⟨⟨(R u67 Z972 67),Z4403,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R Z1869 u99 99),Z5324,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6288,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3328,(R Z7315 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z287,Z3572,Z7586,Z287⟩,⟨(R u96 Z1232 96),Z4913,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5499,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2840,(R Z6636 u118 118),Z2840,Z2840⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3794,Z7822,(R (R Z533 u3 3) u9 9)⟩,⟨Z1411,Z5015,Z1411,Z1411⟩,⟨(R u112 Z2285 112),Z5704,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3030,Z6857,Z3030,Z3030⟩⟩,⟨⟨Z761,Z4043,Z761,Z761⟩,⟨(R u96 Z1606 96),Z5195,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),Z6026,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3194,Z7071,Z3194,Z3194⟩⟩,⟨⟨Z1019,Z4667,Z1019,Z1019⟩,⟨Z1927,Z5357,Z1927,Z1927⟩,⟨Z2646,Z6352,Z2646,Z2646⟩,⟨Z3380,(R (R Z7369 u35 35) u99 99),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,Z7400,(R u1 Z7 1)⟩,⟨Z1030,Z4695,Z1030,Z1030⟩,⟨(R Z1950 u34 34),Z5373,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6367 u35 35) u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3614,(R (R Z7601 u35 35) u99 99),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),Z4923,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2142,Z5505,Z2142,Z2142⟩,⟨Z2853,Z6660,Z2853,Z2853⟩⟩,⟨⟨Z544,Z3814,Z544,Z544⟩,⟨(R u32 Z1419 32),Z5020,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2300,Z5765,Z2300,Z2300⟩,⟨Z3037,Z6868,Z3037,Z3037⟩⟩,⟨⟨Z770,Z4115,Z770,Z770⟩,⟨(R u32 Z1629 32),Z5205,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),Z6046,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3208 u118 118),(R (R Z7086 u35 35) u99 99),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z153,Z3452,Z7441,Z153⟩,⟨(R u21 Z1102 21),Z4760,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2002 u35 35),Z5413,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2677,(R (R Z6415 u35 35) u99 99),Z2677,Z2677⟩⟩,⟨⟨Z334,Z3666,Z7706,Z334⟩,⟨Z1316,Z4940,Z1316,Z1316⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5549,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨(R u113 Z2933 113),Z6708,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z593 74),Z3847,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1457 96),Z5055,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2332,Z5815,Z2332,Z2332⟩,⟨Z3073,Z6932,Z3073,Z3073⟩⟩,⟨⟨Z894,Z4223,Z894,Z894⟩,⟨(R u96 Z1653 96),Z5237,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z6120,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3255,(R (R Z7138 u35 35) u99 99),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z184,Z3496,(R (R Z7492 u35 35) u99 99),Z184⟩,⟨(R u21 Z1152 21),Z4805,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2038 48),Z5436,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2787,Z6510,Z2787,Z2787⟩⟩,⟨⟨Z372,Z3707,(R (R Z7775 u35 35) u99 99),Z372⟩,⟨(R u74 Z1353 74),Z4966,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2228,Z5585,Z2228,Z2228⟩,⟨Z2976,(R (R Z6770 u35 35) u99 99),Z2976,Z2976⟩⟩,⟨⟨(R (R Z668 u69 69) u93 93),Z3868,(R (R Z668 u69 69) u93 93),(R (R Z668 u69 69) u93 93)⟩,⟨(R u32 (R u29 Z1522 29) 32),Z5072,(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,⟨Z2348,Z5862,Z2348,Z2348⟩,⟨(R u29 Z3115 29),Z6960,(R u29 Z3115 29),(R u29 Z3115 29)⟩⟩,⟨⟨Z941,Z4315,Z941,Z941⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5287,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u112 Z2483 112),Z6252,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z258,Z3531,Z7545,Z258⟩,⟨(R Z1198 u85 85),Z4868,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2074 112),Z5476,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2828,(R (R Z6588 u35 35) u99 99),Z2828,Z2828⟩⟩,⟨⟨(R u74 Z504 74),Z3761,(R (R Z7792 u35 35) u99 99),(R u74 Z504 74)⟩,⟨Z1395,Z4993,Z1395,Z1395⟩,⟨(R u48 Z2255 48),Z5669,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z2999,Z6831,Z2999,Z2999⟩⟩,⟨⟨Z724,Z3886,Z724,Z724⟩,⟨(R u32 (R u29 Z1574 29) 32),Z5137,(R u32 (R u29 Z1574 29) 32),(R u32 (R u29 Z1574 29) 32)⟩,⟨(R u112 Z2386 112),Z5978,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3163,Z7013,Z3163,Z3163⟩⟩,⟨⟨Z992,Z4503,Z992,Z992⟩,⟨(R Z1897 u53 53),Z5336,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u113 Z2557 113),Z6308,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,Z7345,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3397,Z7405,(R u1 Z38 1)⟩,⟨Z1038,Z4715,Z1038,Z1038⟩,⟨(R u98 Z1957 98),Z5377,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2662,Z6377,Z2662,Z2662⟩⟩,⟨⟨Z300,Z3618,Z7614,Z300⟩,⟨Z1254,Z4928,Z1254,Z1254⟩,⟨(R (R Z2162 u10 10) u34 34),Z5523,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2873,Z6672,Z2873,Z2873⟩⟩,⟨⟨Z548,Z3821,Z548,Z548⟩,⟨(R u32 Z1426 32),Z5030,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2314,Z5776,Z2314,Z2314⟩,⟨Z3044,Z6886,Z3044,Z3044⟩⟩,⟨⟨Z774,Z4143,Z774,Z774⟩,⟨(R u32 Z1640 32),Z5210,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2432 112),Z6060,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3225,Z7094,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z159,Z3458,(R (R Z7455 u35 35) u99 99),Z159⟩,⟨Z1121,Z4770,Z1121,Z1121⟩,⟨Z2017,Z5418,Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R Z6432 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u67 Z344 67),Z3672,Z7712,(R u67 Z344 67)⟩,⟨(R Z1333 u10 10),Z4945,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2193,Z5562,Z2193,Z2193⟩,⟨(R u113 Z2939 113),(R (R Z6722 u35 35) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z616,Z3853,Z616,Z616⟩,⟨(R u29 (R u21 Z1474 21) 29),Z5059,(R u29 (R u21 Z1474 21) 29),(R u29 (R u21 Z1474 21) 29)⟩,⟨Z2336,Z5831,Z2336,Z2336⟩,⟨Z3080,Z6939,Z3080,Z3080⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4239,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5255,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),Z6141,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3260,(R (R Z7142 u35 35) u99 99),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3503,Z7515,(R Z193 u66 66)⟩,⟨(R u21 Z1162 21),Z4810,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2045 48),Z5440,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2807,Z6524,Z2807,Z2807⟩⟩,⟨⟨Z380,Z3715,(R (R Z7779 u35 35) u99 99),Z380⟩,⟨Z1364,Z4971,Z1364,Z1364⟩,⟨(R Z2237 u99 99),Z5610,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2985,(R (R Z6784 u35 35) u99 99),Z2985,Z2985⟩⟩,⟨⟨(R Z692 u10 10),Z3874,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1532 32),Z5089,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2352 48),Z5866,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3133,Z6984,Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4347,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u35 35),Z5303,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6264,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3321,(R Z7166 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z263,Z3555,(R Z7552 u118 118),Z263⟩,⟨(R u32 Z1210 32),Z4900,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2105 u9 9),Z5484,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2833,(R (R Z6598 u35 35) u99 99),Z2833,Z2833⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3765,(R (R Z7796 u35 35) u99 99),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1401,Z4997,Z1401,Z1401⟩,⟨(R u112 Z2269 112),Z5684,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3018,(R (R Z6849 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z739,Z3987,Z739,Z739⟩,⟨(R u32 Z1578 32),Z5167,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),(R (R Z5996 u35 35) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3176,(R Z7022 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z999,Z4583,Z999,Z999⟩,⟨Z1911,Z5344,Z1911,Z1911⟩,⟨(R u113 Z2605 113),Z6322,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3352,(R (R Z7362 u35 35) u99 99),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3433,Z7410,(R u67 (R u65 Z116 65) 67)⟩,⟨(R u29 (R u21 Z1044 21) 29),Z4731,(R u29 (R u21 Z1044 21) 29),(R u29 (R u21 Z1044 21) 29)⟩,⟨(R Z1974 u118 118),Z5389,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2669,Z6389,Z2669,Z2669⟩⟩,⟨⟨Z320,Z3653,(R (R Z7698 u35 35) u99 99),Z320⟩,⟨(R (R (R Z1301 u73 73) u81 81) u93 93),Z4932,(R (R (R Z1301 u73 73) u81 81) u93 93),(R (R (R Z1301 u73 73) u81 81) u93 93)⟩,⟨(R u74 Z2169 74),Z5531,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z2890 u118 118),(R Z6686 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u67 Z558 67),Z3826,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1440 96),Z5034,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2318,Z5788,Z2318,Z2318⟩,⟨Z3048,Z6893,Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4175,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5217,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R Z6084 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3233,Z7120,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3464,(R (R Z7459 u35 35) u99 99),(R Z164 u3 3)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4779,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z2025 u99 99),Z5425,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2748,Z6436,Z2748,Z2748⟩⟩,⟨⟨Z353,Z3683,Z7717,Z353⟩,⟨(R u74 Z1339 74),Z4949,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2208,Z5571,Z2208,Z2208⟩,⟨Z2959,(R (R Z6739 u35 35) u99 99),Z2959,Z2959⟩⟩,⟨⟨(R u29 Z628 29),Z3858,(R u29 Z628 29),(R u29 Z628 29)⟩,⟨(R u29 (R u21 Z1483 21) 29),Z5064,(R u29 (R u21 Z1483 21) 29),(R u29 (R u21 Z1483 21) 29)⟩,⟨Z2340,Z5836,Z2340,Z2340⟩,⟨Z3099,(R (R Z6950 u35 35) u99 99),Z3099,Z3099⟩⟩,⟨⟨Z924,Z4255,Z924,Z924⟩,⟨(R u98 Z1749 98),Z5270,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2475 112),(R Z6152 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7147 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3512,(R (R Z7532 u35 35) u99 99),(R u1 Z201 1)⟩,⟨Z1173,Z4820,Z1173,Z1173⟩,⟨(R u112 Z2058 112),Z5452,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6572 u35 35) u99 99),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z400,Z3733,(R (R Z7783 u35 35) u99 99),Z400⟩,⟨Z1374,Z4976,Z1374,Z1374⟩,⟨(R Z2241 u99 99),Z5624,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2990,(R (R Z6797 u35 35) u99 99),Z2990,Z2990⟩⟩,⟨⟨(R Z697 u10 10),Z3878,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1556 96),Z5105,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),Z5871,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3145,(R (R Z7002 u35 35) u99 99),Z3145,Z3145⟩⟩,⟨⟨Z969,Z4363,Z969,Z969⟩,⟨(R u98 Z1858 98),Z5309,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2511 113),Z6278,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,Z7300,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z268,Z3563,(R (R Z7579 u35 35) u99 99),Z268⟩,⟨(R u32 Z1219 32),Z4907,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2110,Z5496,Z2110,Z2110⟩,⟨Z2837,(R Z6610 u118 118),Z2837,Z2837⟩⟩,⟨⟨Z519,Z3773,Z7807,Z519⟩,⟨Z1408,Z5012,Z1408,Z1408⟩,⟨(R u112 Z2279 112),Z5695,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6853 u35 35) u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z747,Z4027,Z747,Z747⟩,⟨(R u96 Z1603 96),Z5185,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R Z6012 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3184,Z7061,Z3184,Z3184⟩⟩,⟨⟨Z1016,Z4631,Z1016,Z1016⟩,⟨(R (R Z1922 u69 69) u97 97),Z5353,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2626 u99 99),Z6340,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3373,(R (R Z7366 u35 35) u99 99),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3439,(R (R Z7435 u35 35) u99 99),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1095,Z4745,Z1095,Z1095⟩,⟨Z1993,Z5397,Z1993,Z1993⟩,⟨Z2673,Z6400,Z2673,Z2673⟩⟩,⟨⟨(R Z326 u3 3),Z3660,(R (R Z7702 u35 35) u99 99),(R Z326 u3 3)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u93 93),Z4936,(R (R (R Z1306 u73 73) u81 81) u93 93),(R (R (R Z1306 u73 73) u81 81) u93 93)⟩,⟨(R u98 Z2176 98),Z5545,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u113 Z2924 113),Z6698,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z587 u10 10),Z3830,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1450 96),Z5044,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2328,Z5807,Z2328,Z2328⟩,⟨Z3052,Z6900,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4195,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5230,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z6096,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3248,Z7124,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3489,Z7475,(R u67 Z174 67)⟩,⟨(R Z1147 u118 118),Z4799,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2029 u99 99),Z5431,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6448,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z359,Z3701,(R (R (R Z7771 u35 35) u99 99) u118 118),Z359⟩,⟨(R u74 Z1347 74),Z4953,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2215 u35 35),Z5580,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6743 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z3862,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u29 Z1489 29),Z5068,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨Z2344,Z5853,Z2344,Z2344⟩,⟨Z3104,(R Z6954 u118 118),Z3104,Z3104⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4291,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5275,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u112 Z2479 112),Z6166,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7153 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3521,(R (R Z7536 u35 35) u99 99),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1194,Z4843,Z1194,Z1194⟩,⟨(R u112 Z2067 112),Z5468,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2821,(R (R Z6576 u35 35) u99 99),Z2821,Z2821⟩⟩,⟨⟨Z405,Z3756,(R (R (R Z7788 u35 35) u99 99) u118 118),Z405⟩,⟨Z1379,Z4981,Z1379,Z1379⟩,⟨(R u48 Z2248 48),Z5665,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2995,Z6811,Z2995,Z2995⟩⟩,⟨⟨Z706,Z3882,Z706,Z706⟩,⟨(R u96 Z1560 96),Z5110,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z5946,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3155 u93 93),(R (R Z7006 u35 35) u99 99),(R Z3155 u93 93),(R Z3155 u93 93)⟩⟩,⟨⟨(R u67 Z979 67),Z4407,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1871,Z5325,Z1871,Z1871⟩,⟨(R u113 Z2550 113),Z6290,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3329,Z7316,Z3329,Z3329⟩⟩⟩,⟨⟨⟨Z288,Z3589,(R (R Z7597 u35 35) u99 99),Z288⟩,⟨(R u96 Z1235 96),Z4915,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5501,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2841,Z6644,Z2841,Z2841⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3797,(R Z7825 u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨Z1412,Z5016,Z1412,Z1412⟩,⟨(R u112 Z2286 112),Z5706,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3031,Z6862,Z3031,Z3031⟩⟩,⟨⟨Z763,Z4047,Z763,Z763⟩,⟨(R u96 Z1607 96),Z5196,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),Z6040,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3203,(R (R Z7073 u35 35) u99 99),Z3203,Z3203⟩⟩,⟨⟨Z1022,Z4675,Z1022,Z1022⟩,⟨Z1932,Z5358,Z1932,Z1932⟩,⟨Z2647,Z6357,Z2647,Z2647⟩,⟨Z3382,Z7375,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3393,(R (R Z7402 u35 35) u99 99),(R u1 Z14 1)⟩,⟨Z1031,Z4703,Z1031,Z1031⟩,⟨(R u98 Z1951 98),Z5374,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6368 u35 35) u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3615,(R (R Z7602 u35 35) u99 99),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),Z4924,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5508,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z2864,Z6664,Z2864,Z2864⟩⟩,⟨⟨Z545,Z3816,Z545,Z545⟩,⟨(R u32 Z1420 32),Z5021,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2306,Z5767,Z2306,Z2306⟩,⟨Z3041,Z6870,Z3041,Z3041⟩⟩,⟨⟨Z771,Z4123,Z771,Z771⟩,⟨(R u32 Z1633 32),Z5206,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),Z6048,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3210 u118 118),Z7088,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z154,Z3454,Z7443,Z154⟩,⟨(R u21 Z1104 21),Z4762,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2006,Z5414,Z2006,Z2006⟩,⟨Z2678,(R (R Z6416 u35 35) u99 99),Z2678,Z2678⟩⟩,⟨⟨Z335,Z3668,(R Z7707 u118 118),Z335⟩,⟨Z1322,Z4942,Z1322,Z1322⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5550,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨(R u113 Z2934 113),Z6710,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z595 74),Z3848,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1458 96),Z5056,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2333,Z5816,Z2333,Z2333⟩,⟨Z3075,Z6933,Z3075,Z3075⟩⟩,⟨⟨Z895,Z4227,Z895,Z895⟩,⟨(R u96 Z1654 96),Z5242,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2463 48),Z6128,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3256,(R (R Z7139 u35 35) u99 99),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z185,Z3498,Z7499,Z185⟩,⟨(R u21 Z1159 21),Z4807,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2039 48),Z5437,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2795,Z6512,Z2795,Z2795⟩⟩,⟨⟨Z377,Z3708,(R (R Z7776 u35 35) u99 99),Z377⟩,⟨Z1355,Z4967,Z1355,Z1355⟩,⟨Z2231,Z5586,Z2231,Z2231⟩,⟨Z2978,Z6773,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u93 93),Z3869,(R (R (R Z669 u69 69) u73 73) u93 93),(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨(R u32 (R u29 Z1523 29) 32),Z5078,(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,⟨(R u48 Z2349 48),Z5863,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u29 Z3121 29),(R (R Z6962 u35 35) u99 99),(R u29 Z3121 29),(R u29 Z3121 29)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4331,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1818,Z5293,Z1818,Z1818⟩,⟨(R u112 Z2484 112),(R (R Z6257 u35 35) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3318,Z7161,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z260,Z3533,Z7546,Z260⟩,⟨Z1199,Z4870,Z1199,Z1199⟩,⟨(R u112 Z2076 112),Z5478,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2829,(R (R Z6592 u35 35) u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3762,(R (R Z7793 u35 35) u99 99),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1397,Z4994,Z1397,Z1397⟩,⟨(R u48 Z2259 48),Z5671,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3005,Z6832,Z3005,Z3005⟩⟩,⟨⟨Z735,Z3975,Z735,Z735⟩,⟨(R u32 (R u29 Z1575 29) 32),Z5152,(R u32 (R u29 Z1575 29) 32),(R u32 (R u29 Z1575 29) 32)⟩,⟨(R u112 Z2387 112),Z5980,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3167,Z7016,Z3167,Z3167⟩⟩,⟨⟨Z993,Z4507,Z993,Z993⟩,⟨Z1899,Z5337,Z1899,Z1899⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z6314 u35 35) u99 99),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3339,Z7346,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3424,(R Z7406 u118 118),(R u1 Z41 1)⟩,⟨Z1039,Z4719,Z1039,Z1039⟩,⟨Z1959,Z5379,Z1959,Z1959⟩,⟨Z2664,Z6379,Z2664,Z2664⟩⟩,⟨⟨Z308,Z3619,Z7627,Z308⟩,⟨(R u29 Z1255 29),Z4929,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u98 Z2164 98),Z5524,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2876,(R Z6676 u118 118),Z2876,Z2876⟩⟩,⟨⟨(R u67 Z555 67),Z3822,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1430 32),Z5031,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2315,Z5784,Z2315,Z2315⟩,⟨Z3045,Z6887,Z3045,Z3045⟩⟩,⟨⟨Z775,Z4155,Z775,Z775⟩,⟨(R u32 Z1642 32),Z5212,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R (R Z6066 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3226,(R (R Z7098 u35 35) u99 99),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z160,Z3460,(R (R (R Z7456 u35 35) u99 99) u118 118),Z160⟩,⟨Z1133,Z4774,Z1133,Z1133⟩,⟨Z2018,Z5419,Z2018,Z2018⟩,⟨(R u113 Z2719 113),Z6433,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u67 Z345 67),Z3675,(R Z7713 u118 118),(R u67 Z345 67)⟩,⟨Z1335,Z4946,Z1335,Z1335⟩,⟨Z2201,Z5563,Z2201,Z2201⟩,⟨Z2942,Z6723,Z2942,Z2942⟩⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,⟨(R u29 (R u21 Z1475 21) 29),Z5060,(R u29 (R u21 Z1475 21) 29),(R u29 (R u21 Z1475 21) 29)⟩,⟨Z2337,Z5832,Z2337,Z2337⟩,⟨Z3081,Z6944,Z3081,Z3081⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4243,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5257,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),Z6142,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3261,(R (R Z7143 u35 35) u99 99),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3505,(R Z7517 u118 118),(R u1 Z195 1)⟩,⟨(R u21 Z1163 21),Z4814,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2047 48),Z5441,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6528,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z382,Z3719,(R (R Z7780 u35 35) u99 99),Z382⟩,⟨Z1369,Z4972,Z1369,Z1369⟩,⟨Z2238,Z5611,Z2238,Z2238⟩,⟨Z2987,Z6786,Z2987,Z2987⟩⟩,⟨⟨(R Z693 u10 10),Z3875,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1533 32),Z5092,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2359 48),Z5867,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3134,Z6985,Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4351,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u34 34),Z5304,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2506 113),Z6270,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3322,Z7167,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z265,Z3559,(R Z7557 u118 118),Z265⟩,⟨(R u32 Z1215 32),Z4903,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5486,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2834,(R (R Z6600 u35 35) u99 99),Z2834,Z2834⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3767,Z7797,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1402,Z4999,Z1402,Z1402⟩,⟨(R u112 Z2273 112),Z5686,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6850 u35 35) u99 99),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z741,Z3991,Z741,Z741⟩,⟨(R u32 Z1580 32),Z5173,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3180,Z7024,Z3180,Z3180⟩⟩,⟨⟨Z1005,Z4607,Z1005,Z1005⟩,⟨(R Z1918 u97 97),Z5345,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2612 113),Z6324,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3355,(R (R Z7363 u35 35) u99 99),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3434,(R (R Z7414 u35 35) u99 99),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u21 Z1045 21),Z4734,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1977,Z5391,Z1977,Z1977⟩,⟨Z2670,Z6392,Z2670,Z2670⟩⟩,⟨⟨(R Z321 u3 3),Z3654,(R (R Z7699 u35 35) u99 99),(R Z321 u3 3)⟩,⟨(R (R Z1302 u81 81) u93 93),Z4933,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u98 Z2170 98),Z5542,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2891,(R Z6688 u118 118),Z2891,Z2891⟩⟩,⟨⟨(R Z561 u73 73),Z3827,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1444 96),Z5035,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2319,Z5792,Z2319,Z2319⟩,⟨Z3049,Z6894,Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4179,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5223,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),Z6086,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3234,Z7121,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3465,(R (R Z7460 u35 35) u99 99),(R Z165 u3 3)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4785,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z2026 u99 99),Z5427,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2749,Z6437,Z2749,Z2749⟩⟩,⟨⟨Z354,Z3684,(R Z7718 u118 118),Z354⟩,⟨(R u74 Z1341 74),Z4950,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2210 u35 35),Z5574,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2962,Z6740,Z2962,Z2962⟩⟩,⟨⟨(R u29 Z632 29),Z3859,(R u29 Z632 29),(R u29 Z632 29)⟩,⟨(R u29 (R u21 Z1484 21) 29),Z5065,(R u29 (R u21 Z1484 21) 29),(R u29 (R u21 Z1484 21) 29)⟩,⟨Z2341,Z5837,Z2341,Z2341⟩,⟨Z3100,Z6951,Z3100,Z3100⟩⟩,⟨⟨Z927,Z4259,Z927,Z927⟩,⟨(R u98 Z1750 98),Z5271,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u112 Z2476 112),Z6156,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7149,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3515,(R (R Z7533 u35 35) u99 99),(R u1 Z205 1)⟩,⟨Z1181,Z4822,Z1181,Z1181⟩,⟨(R u112 Z2061 112),Z5453,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2815,(R (R Z6573 u35 35) u99 99),Z2815,Z2815⟩⟩,⟨⟨Z401,Z3735,(R (R Z7784 u35 35) u99 99),Z401⟩,⟨Z1375,Z4977,Z1375,Z1375⟩,⟨Z2242,Z5640,Z2242,Z2242⟩,⟨Z2991,Z6799,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z702 74),Z3879,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1557 96),Z5106,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),Z5872,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3152,(R (R Z7003 u35 35) u99 99),Z3152,Z3152⟩⟩,⟨⟨(R u67 Z970 67),Z4367,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u98 Z1859 98),Z5312,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2512 113),Z6280,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3326,Z7301,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z270,Z3564,(R Z7583 u118 118),Z270⟩,⟨(R u32 Z1221 32),Z4909,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2115,Z5497,Z2115,Z2115⟩,⟨Z2838,Z6620,Z2838,Z2838⟩⟩,⟨⟨Z522,Z3774,Z7816,Z522⟩,⟨Z1409,Z5013,Z1409,Z1409⟩,⟨(R u112 Z2280 112),Z5696,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3026,(R (R Z6854 u35 35) u99 99),Z3026,Z3026⟩⟩,⟨⟨Z748,Z4031,Z748,Z748⟩,⟨(R u96 Z1604 96),Z5186,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),Z6020,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3190,Z7067,Z3190,Z3190⟩⟩,⟨⟨Z1017,Z4643,Z1017,Z1017⟩,⟨(R (R Z1923 u69 69) u97 97),Z5355,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2628,Z6344,Z2628,Z2628⟩,⟨Z3375,(R (R Z7367 u35 35) u99 99),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3443,Z7437,(R (R u67 Z139 67) u99 99)⟩,⟨(R u21 Z1099 21),Z4751,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1998 u35 35),Z5403,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2674,Z6408,Z2674,Z2674⟩⟩,⟨⟨(R u67 Z331 67),Z3661,(R (R Z7703 u35 35) u99 99),(R u67 Z331 67)⟩,⟨Z1307,Z4937,Z1307,Z1307⟩,⟨(R u98 (R u74 Z2177 74) 98),Z5546,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨(R u113 Z2927 113),Z6700,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z588 u10 10),Z3831,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1451 96),Z5046,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2329,Z5809,Z2329,Z2329⟩,⟨Z3054,Z6918,Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4199,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5231,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z6100,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3249,Z7125,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3491,Z7476,(R u67 Z175 67)⟩,⟨Z1148,Z4800,Z1148,Z1148⟩,⟨Z2030,Z5433,Z2030,Z2030⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6498 u35 35) u99 99),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z360,Z3703,(R (R Z7772 u35 35) u99 99),Z360⟩,⟨(R u74 Z1349 74),Z4956,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2218,Z5581,Z2218,Z2218⟩,⟨(R (R Z2970 u50 50) u57 57),Z6744,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z648,Z3863,Z648,Z648⟩,⟨Z1519,Z5069,Z1519,Z1519⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨Z3105,Z6956,Z3105,Z3105⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4299,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5277,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2480 112),Z6168,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7154,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3524,(R (R Z7537 u35 35) u99 99),(R u1 Z212 1)⟩,⟨(R Z1195 u85 85),Z4846,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),Z5469,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2822,(R (R Z6580 u35 35) u99 99),Z2822,Z2822⟩⟩,⟨⟨(R u74 Z497 74),Z3758,(R (R (R Z7789 u35 35) u99 99) u118 118),(R u74 Z497 74)⟩,⟨Z1380,Z4983,Z1380,Z1380⟩,⟨(R u48 Z2249 48),Z5666,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z2996,(R Z6813 u118 118),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z714 74),Z3883,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1561 96),Z5122,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),Z5954,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3156 u93 93),(R (R Z7007 u35 35) u99 99),(R Z3156 u93 93),(R Z3156 u93 93)⟩⟩,⟨⟨(R Z984 u81 81),Z4411,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1873,Z5328,Z1873,Z1873⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6292,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3331,(R (R Z7323 u35 35) u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z289,Z3591,(R (R Z7598 u35 35) u99 99),Z289⟩,⟨(R u96 Z1236 96),Z4916,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5502,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2843,Z6648,Z2843,Z2843⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3800,(R Z7836 u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨Z1413,Z5017,Z1413,Z1413⟩,⟨(R u112 Z2287 112),Z5707,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3032,Z6863,Z3032,Z3032⟩⟩,⟨⟨Z764,Z4055,Z764,Z764⟩,⟨(R u96 Z1608 96),Z5198,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),Z6042,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3205 u118 118),Z7075,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1025,Z4679,Z1025,Z1025⟩,⟨Z1934,Z5359,Z1934,Z1934⟩,⟨Z2648,Z6359,Z2648,Z2648⟩,⟨Z3384,Z7376,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3394,Z7403,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1036,Z4707,Z1036,Z1036⟩,⟨Z1954,Z5375,Z1954,Z1954⟩,⟨Z2659,Z6372,Z2659,Z2659⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3616,(R (R Z7603 u35 35) u99 99),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1245 96),Z4925,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2159 u10 10),Z5511,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2865,Z6668,Z2865,Z2865⟩⟩,⟨⟨(R u67 Z546 67),Z3817,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1424 32),Z5028,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2312,Z5771,Z2312,Z2312⟩,⟨Z3042,Z6871,Z3042,Z3042⟩⟩,⟨⟨Z772,Z4131,Z772,Z772⟩,⟨(R u32 Z1636 32),Z5208,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2430 112),Z6050,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3211,(R Z7090 u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z156,Z3455,(R (R Z7453 u35 35) u99 99),Z156⟩,⟨(R u21 Z1105 21),Z4763,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2007,Z5416,Z2007,Z2007⟩,⟨Z2679,Z6420,Z2679,Z2679⟩⟩,⟨⟨Z336,Z3670,Z7710,Z336⟩,⟨(R Z1328 u10 10),Z4943,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2189,Z5557,Z2189,Z2189⟩,⟨(R u113 Z2936 113),Z6712,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z605 74),Z3850,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u29 (R u21 Z1471 21) 29),Z5057,(R u29 (R u21 Z1471 21) 29),(R u29 (R u21 Z1471 21) 29)⟩,⟨Z2334,Z5825,Z2334,Z2334⟩,⟨Z3077,Z6935,Z3077,Z3077⟩⟩,⟨⟨Z897,Z4231,Z897,Z897⟩,⟨(R u96 Z1655 96),Z5248,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),(R (R Z6134 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3257,(R (R (R Z7140 u35 35) u99 99) u118 118),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z186,Z3500,(R (R Z7513 u35 35) u99 99),Z186⟩,⟨(R u21 Z1160 21),Z4808,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2041 48),Z5438,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2796,(R Z6516 u118 118),Z2796,Z2796⟩⟩,⟨⟨Z378,Z3710,(R (R (R Z7777 u35 35) u99 99) u118 118),Z378⟩,⟨Z1360,Z4969,Z1360,Z1360⟩,⟨Z2234,Z5588,Z2234,Z2234⟩,⟨Z2979,Z6779,Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u93 93),Z3870,(R (R (R Z670 u69 69) u73 73) u93 93),(R (R (R Z670 u69 69) u73 73) u93 93)⟩,⟨(R u32 Z1530 32),Z5080,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2350 48),Z5864,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6969,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4335,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1839 u34 34) u35 35),Z5298,(R (R Z1839 u34 34) u35 35),(R (R Z1839 u34 34) u35 35)⟩,⟨(R u112 Z2485 112),(R (R Z6258 u35 35) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3319,Z7162,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z261,Z3536,(R Z7547 u118 118),Z261⟩,⟨(R Z1200 u85 85),Z4875,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2083,Z5480,Z2083,Z2083⟩,⟨Z2830,(R (R Z6594 u35 35) u99 99),Z2830,Z2830⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3763,(R (R Z7794 u35 35) u99 99),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1399,Z4995,Z1399,Z1399⟩,⟨(R u48 Z2260 48),Z5679,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3006,Z6833,Z3006,Z3006⟩⟩,⟨⟨Z737,Z3979,Z737,Z737⟩,⟨(R u32 (R u29 Z1576 29) 32),Z5160,(R u32 (R u29 Z1576 29) 32),(R u32 (R u29 Z1576 29) 32)⟩,⟨(R u112 Z2388 112),(R (R Z5993 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3168,(R Z7017 u118 118),Z3168,Z3168⟩⟩,⟨⟨Z995,Z4575,Z995,Z995⟩,⟨Z1900,Z5340,Z1900,Z1900⟩,⟨(R u113 Z2602 113),(R (R Z6315 u35 35) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3341,Z7347,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z3427,Z7407,(R (R Z61 u10 10) u34 34)⟩,⟨Z1040,Z4723,Z1040,Z1040⟩,⟨(R u98 Z1963 98),Z5380,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2665,Z6380,Z2665,Z2665⟩⟩,⟨⟨Z309,Z3620,Z7629,Z309⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4930,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2166 74),Z5526,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2887 u118 118),(R Z6680 u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u67 Z556 67),Z3823,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1431 32),Z5032,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2316,Z5785,Z2316,Z2316⟩,⟨Z3046,Z6890,Z3046,Z3046⟩⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5214,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z6074,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3228,Z7103,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z161,Z3462,(R (R Z7457 u35 35) u99 99),Z161⟩,⟨Z1138,Z4775,Z1138,Z1138⟩,⟨Z2019,Z5422,Z2019,Z2019⟩,⟨(R u113 Z2724 113),Z6434,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z346,Z3677,Z7715,Z346⟩,⟨(R u74 Z1336 74),Z4947,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2202,Z5564,Z2202,Z2202⟩,⟨Z2946,Z6734,Z2946,Z2946⟩⟩,⟨⟨(R u29 Z621 29),Z3855,(R u29 Z621 29),(R u29 Z621 29)⟩,⟨(R u29 (R u21 Z1477 21) 29),Z5061,(R u29 (R u21 Z1477 21) 29),(R u29 (R u21 Z1477 21) 29)⟩,⟨Z2338,Z5833,Z2338,Z2338⟩,⟨Z3086,Z6946,Z3086,Z3086⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4247,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5268,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2473 112),Z6143,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3262,(R (R Z7144 u35 35) u99 99),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3506,Z7520,(R u1 Z199 1)⟩,⟨(R u21 Z1164 21),Z4816,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2048 48),Z5442,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6532,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z383,Z3722,(R (R Z7781 u35 35) u99 99),Z383⟩,⟨Z1370,Z4973,Z1370,Z1370⟩,⟨(R Z2239 u99 99),Z5612,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2988,Z6787,Z2988,Z2988⟩⟩,⟨⟨(R Z694 u10 10),Z3876,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1534 32),Z5097,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),Z5869,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3137,Z6990,Z3137,Z3137⟩⟩,⟨⟨Z967,Z4355,Z967,Z967⟩,⟨(R u98 Z1856 98),Z5305,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2507 113),Z6272,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3323,Z7296,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z266,Z3560,(R Z7558 u118 118),Z266⟩,⟨(R u32 Z1216 32),Z4904,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5487,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2835,Z6604,Z2835,Z2835⟩⟩,⟨⟨Z512,Z3769,(R Z7798 u118 118),Z512⟩,⟨Z1404,Z5000,Z1404,Z1404⟩,⟨(R u112 Z2274 112),Z5692,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z6851 u35 35) u99 99) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z742,Z3995,Z742,Z742⟩,⟨(R u32 Z1581 32),Z5183,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),Z6002,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3181,Z7057,Z3181,Z3181⟩⟩,⟨⟨Z1009,Z4611,Z1009,Z1009⟩,⟨(R (R Z1919 u69 69) u97 97),Z5346,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2614 113),Z6328,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3359,(R (R Z7364 u35 35) u99 99),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3436,Z7417,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u29 (R u21 Z1056 21) 29),Z4737,(R u29 (R u21 Z1056 21) 29),(R u29 (R u21 Z1056 21) 29)⟩,⟨Z1981,Z5393,Z1981,Z1981⟩,⟨Z2671,Z6396,Z2671,Z2671⟩⟩,⟨⟨(R Z322 u3 3),Z3656,(R (R (R Z7700 u35 35) u99 99) u118 118),(R Z322 u3 3)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4934,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z5543,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨(R Z2892 u118 118),Z6692,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z565,Z3828,Z565,Z565⟩,⟨(R u96 Z1445 96),Z5036,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2326,Z5794,Z2326,Z2326⟩,⟨Z3050,(R Z6896 u118 118),Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4187,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5225,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2453,Z6088,Z2453,Z2453⟩,⟨Z3235,Z7122,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3467,Z7471,(R u67 Z172 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4787,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2027,Z5429,Z2027,Z2027⟩,⟨Z2750,Z6440,Z2750,Z2750⟩⟩,⟨⟨Z356,Z3688,(R (R Z7769 u35 35) u99 99),Z356⟩,⟨Z1342,Z4951,Z1342,Z1342⟩,⟨Z2212,Z5576,Z2212,Z2212⟩,⟨Z2965,Z6741,Z2965,Z2965⟩⟩,⟨⟨(R u29 Z634 29),Z3860,(R u29 Z634 29),(R u29 Z634 29)⟩,⟨(R u29 Z1485 29),Z5066,(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨Z2342,Z5849,Z2342,Z2342⟩,⟨Z3101,Z6952,Z3101,Z3101⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4275,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u98 Z1752 98),Z5272,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2477 112),Z6160,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7151,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3517,(R (R (R Z7534 u35 35) u99 99) u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1184,Z4839,Z1184,Z1184⟩,⟨(R u112 Z2064 112),Z5466,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2816,(R (R Z6574 u35 35) u99 99),Z2816,Z2816⟩⟩,⟨⟨Z403,Z3737,(R (R Z7786 u35 35) u99 99),Z403⟩,⟨Z1376,Z4978,Z1376,Z1376⟩,⟨(R u48 Z2243 48),Z5648,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2993,Z6805,Z2993,Z2993⟩⟩,⟨⟨(R u74 Z703 74),Z3880,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1558 96),Z5107,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z5883,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3153 u93 93),(R (R (R Z7004 u35 35) u99 99) u118 118),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z971,Z4387,Z971,Z971⟩,⟨(R u98 Z1860 98),Z5314,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2515 113),Z6284,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,(R (R Z7311 u35 35) u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z272,Z3566,Z7584,Z272⟩,⟨(R u96 Z1229 96),Z4911,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2130 u97 97),Z5498,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2839,Z6632,Z2839,Z2839⟩⟩,⟨⟨Z531,Z3793,Z7817,Z531⟩,⟨Z1410,Z5014,Z1410,Z1410⟩,⟨(R u112 Z2281 112),Z5702,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3028,(R (R Z6855 u35 35) u99 99),Z3028,Z3028⟩⟩,⟨⟨Z749,Z4039,Z749,Z749⟩,⟨(R u96 Z1605 96),Z5189,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),Z6024,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3191,Z7068,Z3191,Z3191⟩⟩,⟨⟨Z1018,Z4663,Z1018,Z1018⟩,⟨Z1924,Z5356,Z1924,Z1924⟩,⟨Z2645,Z6348,Z2645,Z2645⟩,⟨Z3378,(R (R Z7368 u35 35) u99 99),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3445,Z7438,Z141⟩,⟨(R u21 Z1100 21),Z4754,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1999 u35 35),Z5404,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2675,(R (R Z6413 u35 35) u99 99),Z2675,Z2675⟩⟩,⟨⟨(R u67 Z332 67),Z3663,(R (R Z7704 u35 35) u99 99),(R u67 Z332 67)⟩,⟨Z1309,Z4938,Z1309,Z1309⟩,⟨(R u74 Z2178 74),Z5547,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u113 Z2928 113),Z6704,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z590,Z3832,Z590,Z590⟩,⟨(R u96 Z1452 96),Z5049,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2330,Z5813,Z2330,Z2330⟩,⟨Z3060,(R (R Z6923 u35 35) u99 99),Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4207,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5233,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2459 48),Z6112,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3251,Z7127,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3493,(R Z7482 u118 118),(R u67 Z176 67)⟩,⟨(R u21 Z1149 21),Z4801,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2032 48),Z5434,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6500 u35 35) u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z365,Z3704,(R (R Z7773 u35 35) u99 99),Z365⟩,⟨(R u74 Z1350 74),Z4958,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2219,Z5582,Z2219,Z2219⟩,⟨(R (R Z2971 u50 50) u57 57),Z6746,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z3864,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R u32 (R u29 Z1520 29) 32),Z5070,(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,⟨Z2346,Z5859,Z2346,Z2346⟩,⟨Z3108,Z6957,Z3108,Z3108⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4303,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5280,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u112 Z2481 112),Z6236,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7155,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3525,(R (R Z7538 u35 35) u99 99),(R u21 (R u1 Z213 1) 21)⟩,⟨(R Z1196 u85 85),Z4848,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2071 112),Z5470,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2823,(R (R (R Z6584 u35 35) u99 99) u118 118),Z2823,Z2823⟩⟩,⟨⟨(R u74 Z498 74),Z3759,(R (R (R Z7790 u35 35) u99 99) u118 118),(R u74 Z498 74)⟩,⟨Z1383,Z4985,Z1383,Z1383⟩,⟨(R u48 Z2253 48),Z5667,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z2997,Z6816,Z2997,Z2997⟩⟩,⟨⟨(R u74 Z715 74),Z3884,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1572,Z5132,Z1572,Z1572⟩,⟨(R u112 Z2378 112),Z5956,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3157 u93 93),(R (R Z7008 u35 35) u99 99),(R Z3157 u93 93),(R Z3157 u93 93)⟩⟩,⟨⟨Z989,Z4415,Z989,Z989⟩,⟨(R Z1894 u53 53),Z5330,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u113 Z2552 113),Z6294,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3333,Z7328,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z293,Z3596,(R (R Z7599 u35 35) u99 99),Z293⟩,⟨(R u96 Z1238 96),Z4921,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5503,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2844,Z6652,Z2844,Z2844⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3810,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5018,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2292,Z5760,Z2292,Z2292⟩,⟨Z3033,(R Z6864 u118 118),Z3033,Z3033⟩⟩,⟨⟨Z765,Z4067,Z765,Z765⟩,⟨(R Z1624 u93 93),Z5201,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u48 Z2410 48),Z6043,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R Z3206 u118 118),Z7079,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1027,Z4683,Z1027,Z1027⟩,⟨Z1944,Z5360,Z1944,Z1944⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6365 u35 35) u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3385,Z7381,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37639 ok37639)
