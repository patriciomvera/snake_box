import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40918 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3326211) (lf 1126015363751493652) (lf 141841429446666)) (node (lf 30239724216359) (lf 8043483056850111528976) (lf 1062958370958917682) (lf 30239724216359)) (node (lf 48933166948361) (lf 9150666024534118629430) (lf 48933166948361) (lf 48933166948361)) (node (lf 6376087639) (lf 1062960573539254346) (lf 6376087639) (lf 6376087639))) (node (node (lf 112710479126669) (lf 3309863) (lf 9076843001849941131286) (lf 112710479126669)) (node (lf 7583703087) (lf 9371657643955939688476) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556239) (lf 9372081016405773746266) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117024664621220008) (lf 9076842994153359736840) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1243039678521868309) (lf 3391829) (lf 15838576676) (lf 1243039678521868309)) (node (lf 3825639449) (lf 6863008537417445982238) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158341) (lf 88521021014036) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 82472901722126) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102814874558603) (lf 3391869) (lf 557106) (lf 102814874558603)) (node (lf 12819325111) (lf 9150395803058917769260) (lf 12819325111) (lf 12819325111)) (node (lf 14564384969) (lf 17248337958) (lf 14564384969) (lf 14564384969)) (node (lf 17114816699) (lf 945838390622994452) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 84122371432581) (lf 3293453) (lf 82466727821334) (lf 84122371432581)) (node (lf 89464347826477860678582280) (lf 9371729694952907980816) (lf 1107994367903711300) (lf 89464347826477860678582280)) (node (lf 1044953874296258696) (lf 8855401027962940342330) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 14967038111) (lf 1157560360539963508) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863553039) (lf 3326259) (lf 111061009776666) (lf 43433863553039)) (node (lf 32439284441139) (lf 6862999529118679597084) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 725162012505718792) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639378441399271468) (lf 82472767504396) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 118208171548823) (lf 3490145) (lf 130849266237476) (lf 118208171548823)) (node (lf 33539064487963) (lf 9298077834343338311710) (lf 33539064487963) (lf 33539064487963)) (node (lf 134155184283858) (lf 141302814277652) (lf 134155184283858) (lf 134155184283858)) (node (lf 69827109511223) (lf 1107963581577854990) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 51129237069837) (lf 837755297094647836) (lf 16375513156) (lf 51129237069837)) (node (lf 1056817) (lf 8043699245025388494892) (lf 1056817) (lf 1056817)) (node (lf 67626341195851) (lf 17248600134) (lf 67626341195851) (lf 67626341195851)) (node (lf 139105067245757) (lf 91262015537172) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1006739467) (lf 3293463) (lf 108861718052886) (lf 1006739467)) (node (lf 59926403915789) (lf 6862900447727854010392) (lf 9002920943954426413126) (lf 59926403915789)) (node (lf 13758980235) (lf 9371873840927309676616) (lf 13758980235) (lf 13758980235)) (node (lf 1827033) (lf 675614714251886600) (lf 1827033) (lf 1827033))) (node (node (lf 927837191354318991) (lf 3195205) (lf 945840589646626842) (lf 927837191354318991)) (node (lf 134153036562613) (lf 9371783744745506291740) (lf 134153036562613) (lf 134153036562613)) (node (lf 5436448785) (lf 9396297740) (lf 5436448785) (lf 5436448785)) (node (lf 69826438094895) (lf 108861046964236) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 48932092846101) (lf 3244399) (lf 1071984262045827108) (lf 48932092846101)) (node (lf 1548349) (lf 8855256902879259574312) (lf 1548349) (lf 1548349)) (node (lf 135804250415315) (lf 1071945232067444758) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 129751902421006) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431771) (lf 918829986596020270) (lf 135253487173706) (lf 52231030431771)) (node (lf 2105505) (lf 8043618181331607306286) (lf 2105505) (lf 2105505)) (node (lf 122610245001371) (lf 17248977012) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243663455) (lf 14093533204) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 24740152582155) (lf 3359007) (lf 909809593067536406) (lf 24740152582155)) (node (lf 61027123585039) (lf 9372080980121890029592) (lf 9003083094431732973676) (lf 61027123585039)) (node (lf 114912724082829) (lf 9298276018015710412876) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 130851011411976) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059469) (lf 3195211) (lf 9224434971037418749978) (lf 114908697059469)) (node (lf 101717107859607) (lf 9372080982320913285148) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033618231379) (lf 1157509776159227918) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 1044912086343778316) (lf 1974385) (lf 1974385))) (node (node (lf 50029859676187) (lf 3277175) (lf 91264028917798) (lf 50029859676187)) (node (lf 12685058205) (lf 9372062974519473537064) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571222) (lf 1157552657918656538) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 9002902898769591320590) (lf 2056315) (lf 2056315))) (node (node (lf 270367) (lf 1135019264605519939) (lf 137454792163436) (lf 270367)) (node (lf 1468216364308684866) (lf 8043618184630142189620) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8389369941) (lf 141303082745924) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 108856349327380) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 9799024772) (lf 3514795) (lf 1099008059235991572) (lf 9799024772)) (node (lf 1324087980348203042) (lf 7526983229984559317008) (lf 1098989367538040882) (lf 1324087980348203042)) (node (lf 99135754527527676485877768) (lf 8855337977568157040698) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6376054863) (lf 1157559258209747018) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552966797) (lf 3522857) (lf 909811792090529818) (lf 112711552966797)) (node (lf 3288670225) (lf 6641602571436743295004) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465414) (lf 9372081032898448162936) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056431) (lf 639588117464072204) (lf 2056431) (lf 2056431))) (node (node (lf 30238650343447) (lf 3424599) (lf 16778215460) (lf 30238650343447)) (node (lf 8120639513) (lf 7600896314765679738910) (lf 8120639513) (lf 8120639513)) (node (lf 51132995510293) (lf 17247272980) (lf 51132995510293) (lf 51132995510293)) (node (lf 1675407238955171892) (lf 8559964868217642598414) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120407194820755) (lf 3506557) (lf 15570108466) (lf 120407194820755)) (node (lf 12819292335) (lf 8855256905078282829868) (lf 12819292335) (lf 12819292335)) (node (lf 16711885013) (lf 1157560355305472038) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084845) (lf 1107967979624251412) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 110511187370117) (lf 3440913) (lf 1062931982679572502) (lf 110511187370117)) (node (lf 101716168335497) (lf 9298239956233342550032) (lf 1126010965704917060) (lf 101716168335497)) (node (lf 50033081294923) (lf 9150566947541339553850) (lf 50033081294923) (lf 50033081294923)) (node (lf 778333) (lf 639585915219591176) (lf 778333) (lf 778333))) (node (node (lf 9961593105864873598986) (lf 3359035) (lf 130852219371546) (lf 9961593105864873598986)) (node (lf 1378133375436873762) (lf 6863008536317934354460) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 131406606491791) (lf 1157533965012746248) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484301) (lf 9002686724887965515788) (lf 16980484301) (lf 16980484301))) (node (node (lf 118209782145171) (lf 3195235) (lf 909835981346619428) (lf 118209782145171)) (node (lf 67624193450011) (lf 8043735266125826129950) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426915254355) (lf 141304022384660) (lf 65426915254355) (lf 65426915254355)) (node (lf 1684415537923153974) (lf 747675608032788494) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 85837127663781805736230924) (lf 837756396606275614) (lf 115462009143366) (lf 85837127663781805736230924)) (node (lf 1564849) (lf 8043708252224643252268) (lf 1564849) (lf 1564849)) (node (lf 50033349713947) (lf 17248632906) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664527037) (lf 137447141048340) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 5033287691) (lf 3473689) (lf 129752439291926) (lf 5033287691)) (node (lf 130304007577741) (lf 7822194189957278826520) (lf 9076843028238220197958) (lf 130304007577741)) (node (lf 1679437) (lf 9372062992111659581512) (lf 1679437) (lf 1679437)) (node (lf 1810649) (lf 9127100424) (lf 1810649) (lf 1810649))) (node (node (lf 26939175854093) (lf 3342661) (lf 1125984577425801242) (lf 26939175854093)) (node (lf 1499191) (lf 9298077833243826683932) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 76974471544844) (lf 14027448525) (lf 14027448525)) (node (lf 1648386740299874350) (lf 129751768203276) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 84628054252200188107210760) (lf 3375473) (lf 1126035154961088548) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 8043618178033072422952) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415255) (lf 1125988427595989014) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445145505848) (lf 137448483930126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550765582) (lf 1144009971319988270) (lf 130855977467986) (lf 86441664369572614550765582)) (node (lf 614467) (lf 8855337970971087274030) (lf 614467) (lf 614467)) (node (lf 9224371956933029675210) (lf 16778272890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186097745982) (lf 16375513108) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42334217674763) (lf 3490079) (lf 1098960780235669526) (lf 42334217674763)) (node (lf 105015105872015) (lf 6641539521041959993372) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 9371927887421373104206) (lf 130306960629901) (lf 130306960629901)) (node (lf 1621361844068098120) (lf 891787497708077064) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7674638256168252850316) (lf 3342667) (lf 11140382756) (lf 7674638256168252850316)) (node (lf 135802505322647) (lf 6641602572536254922782) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410953392339) (lf 9530515470) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 9076842996352382992396) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437673615371) (lf 3424633) (lf 945847186716393510) (lf 32437673615371)) (node (lf 16980091037) (lf 7600842279266732589100) (lf 16980091037) (lf 16980091037)) (node (lf 1777753) (lf 294945) (lf 1777753) (lf 1777753)) (node (lf 69827243499579) (lf 8781695092272004923406) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 1135026961187029059) (lf 135256305746036) (lf 1319071)) (node (lf 117661570236615) (lf 9371864822732938641460) (lf 117661570236615) (lf 117661570236615)) (node (lf 8389369885) (lf 141304022384708) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 130849266237460) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 22541666230281) (lf 3211529) (lf 84672461881366) (lf 22541666230281)) (node (lf 12215238823) (lf 6862963493724590800912) (lf 1108000964973576242) (lf 12215238823)) (node (lf 128107668906183) (lf 9298077849736501100602) (lf 128107668906183) (lf 128107668906183)) (node (lf 6375989279) (lf 1157560358258262098) (lf 6375989279) (lf 6375989279))) (node (node (lf 7527046286980976582794) (lf 3506477) (lf 91269800181786) (lf 7527046286980976582794)) (node (lf 11879702697) (lf 8043555121041219354652) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 10805583892) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 9395404812) (lf 1941613) (lf 1941613))) (node (node (lf 1252030385236410391) (lf 3391835) (lf 130849266090020) (lf 1252030385236410391)) (node (lf 16711622839) (lf 8855274911780210950174) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400632852) (lf 1318932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 84671925010446) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8043618172539944263826) (lf 3408255) (lf 16509747250) (lf 8043618172539944263826)) (node (lf 17114325167) (lf 8855274919476792344620) (lf 17114325167) (lf 17114325167)) (node (lf 16711884953) (lf 2105394) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366109) (lf 84666958954516) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 110512261177481) (lf 3178773) (lf 1125982378402283542) (lf 110512261177481)) (node (lf 1044936280432255142) (lf 6346382606463792283672) (lf 1071984262045827140) (lf 1044936280432255142)) (node (lf 12175256455500821782594) (lf 9298239979323086733370) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 761945) (lf 675614712372822024) (lf 761945) (lf 761945))) (node (node (lf 113810124972175) (lf 3375425) (lf 84666959151130) (lf 113810124972175)) (node (lf 29140480991253) (lf 7527109337371195686940) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125265038) (lf 1098966828892192776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091565) (lf 7748326142271943819276) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386017198226) (lf 3342691) (lf 1098987168514752548) (lf 963870386017198226)) (node (lf 138001394393243) (lf 9298140884738121613342) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426781003799) (lf 10066599958) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672183) (lf 9002758783581515202574) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8117414157133615939724) (lf 1144006672784883747) (lf 134153707094086) (lf 8117414157133615939724)) (node (lf 1548465) (lf 9298140892434703007788) (lf 1548465) (lf 1548465)) (node (lf 104576584825608357357895706) (lf 17248698450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131196) (lf 909818389160312852) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10403029131) (lf 3277083) (lf 137449020801046) (lf 10403029131)) (node (lf 129754184654988) (lf 6862999526919656341528) (lf 9224434997425697816650) (lf 129754184654988)) (node (lf 59928820162629) (lf 7896161338824648720460) (lf 59928820162629) (lf 59928820162629)) (node (lf 1777873) (lf 747672308289945608) (lf 1777873) (lf 1777873))) (node (node (lf 44533509398537) (lf 3260743) (lf 8707773014585280905242) (lf 44533509398537)) (node (lf 34638307680295) (lf 9371900838335818137628) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027432137) (lf 909815644810723340) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735759) (lf 137448349712396) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 119309428007049) (lf 3506545) (lf 111061815083046) (lf 119309428007049)) (node (lf 4094009373) (lf 9371783751342576058408) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164807) (lf 17248239642) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 1044913185855258638) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 122606218076303) (lf 954865381221621818) (lf 129757942218856) (lf 122606218076303)) (node (lf 11953868503918762827842) (lf 9150539919346505515054) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 9224362949183415074970) (lf 141303619682354) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106334) (lf 108856349179924) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 42334217805837) (lf 3227941) (lf 8560181045397803286550) (lf 42334217805837)) (node (lf 1071961176731410598) (lf 7526983236581629083676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8707854109071898132620) (lf 9372081013107238862932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 1107960283043086344) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161207443) (lf 3359055) (lf 1098969576328445988) (lf 14161207443)) (node (lf 1107989974287310998) (lf 8043555122140730982430) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119861130461395) (lf 891801246435426318) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818464107210014928) (lf 9529622542) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10404369013426501156891) (lf 3539321) (lf 9002920926362240368678) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 6862999537914772619308) (lf 4228341791) (lf 4228341791)) (node (lf 5973401625) (lf 4563697697) (lf 5973401625) (lf 5973401625)) (node (lf 1702428837122097210) (lf 9224434964440348983310) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 303139) (lf 1135039055815114819) (lf 111055641018418) (lf 303139)) (node (lf 1646665) (lf 9372026952319524274228) (lf 1646665) (lf 1646665)) (node (lf 14832853149) (lf 1157552660871446598) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 1098987168514752532) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1188972293469110281) (lf 3457291) (lf 8707556839604143472662) (lf 1188972293469110281)) (node (lf 22542605918217) (lf 8043555114444149587984) (lf 1099008059235991602) (lf 22542605918217)) (node (lf 128107668906121) (lf 9371873833230728282170) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114587355) (lf 1157559260491448428) (lf 17114587355) (lf 17114587355))) (node (node (lf 25839664226315) (lf 3162419) (lf 8781397861293667696666) (lf 25839664226315)) (node (lf 16174686381) (lf 6715398554930970476572) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 134151224172660) (lf 122609439695047) (lf 122609439695047)) (node (lf 68726792233005) (lf 945832893064839180) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87421443301523) (lf 3375457) (lf 111055641018404) (lf 87421443301523)) (node (lf 12416524441) (lf 8043681222930297585694) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 17247535124) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138554908508340) (lf 78069889269774) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1286173) (lf 3539327) (lf 14093533252) (lf 1286173)) (node (lf 1056831) (lf 8855337969871575646252) (lf 1056831) (lf 1056831)) (node (lf 67626206978075) (lf 2105412) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672658288700) (lf 1044919782924828692) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 900812294115631236) (lf 3326229) (lf 7748380190965030502422) (lf 900812294115631236)) (node (lf 1044936280432255112) (lf 7895909108658213191704) (lf 1108016358136594500) (lf 1044936280432255112)) (node (lf 12175256455500754599946) (lf 8855355999663247949896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1056857) (lf 909801896485748744) (lf 1056857) (lf 1056857))) (node (node (lf 113811198828687) (lf 3506497) (lf 1062934181702942746) (lf 113811198828687)) (node (lf 64324987297813) (lf 8043618171436002656284) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965263) (lf 76974471151628) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 1098955282677268492) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 3178861) (lf 1071967769371164708) (lf 13745439023113)) (node (lf 1126004373065261210) (lf 6641602578033813061672) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 103366625961301253300994070) (lf 141297310908438) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139654621749430) (lf 108861181181966) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 34636696870935) (lf 1080958476085649452) (lf 127556905664586) (lf 34636696870935)) (node (lf 1515681) (lf 9298276000423524368428) (lf 1515681) (lf 1515681)) (node (lf 121510733373595) (lf 17248911468) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 409620) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13624369291) (lf 3440925) (lf 1044917583901769750) (lf 13624369291)) (node (lf 1433647) (lf 8043618169236979400728) (lf 9076861049233799479378) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 8855419052257054507084) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1712289) (lf 111059801817096) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849072136) (lf 3457353) (lf 9002956948562189631514) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 9150566931048665137180) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027399313) (lf 1157560353560641548) (lf 14027399313) (lf 14027399313)) (node (lf 17114718383) (lf 1125976880844259340) (lf 17114718383) (lf 17114718383))) (node (node (lf 7969822190145161576584) (lf 3309941) (lf 130853024677926) (lf 7969822190145161576584)) (node (lf 12685107373) (lf 9298140890235679752232) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068439) (lf 891797397272313882) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812360920) (lf 945833992576860174) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191210140627843104918) (lf 1144016568389754938) (lf 137454523727976) (lf 8191210140627843104918)) (node (lf 1630279) (lf 9372080992216517935150) (lf 1630279) (lf 1630279)) (node (lf 6241869901) (lf 111061479538756) (lf 6241869901) (lf 6241869901)) (node (lf 9445881518900173848766) (lf 129749620244500) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 86321394720901) (lf 3162407) (lf 8781596017478249103382) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 8043492070646436053020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806791) (lf 9372081014206750490710) (lf 61028331806791) (lf 61028331806791)) (node (lf 136355549880520) (lf 9002902895471056437256) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 46731190542357) (lf 3227987) (lf 13288128548) (lf 46731190542357)) (node (lf 3825655849) (lf 6715425577628246376478) (lf 3825655849) (lf 3825655849)) (node (lf 119861130453138) (lf 1157555955648282638) (lf 119861130453138) (lf 119861130453138)) (node (lf 9445818463007429755056) (lf 1098956382188765198) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 102815008792731) (lf 3277179) (lf 9003083055948826001446) (lf 102815008792731)) (node (lf 8523341879) (lf 7822230229749414133804) (lf 8523341879) (lf 8523341879)) (node (lf 8120901705) (lf 141304022384676) (lf 8120901705) (lf 8120901705)) (node (lf 16980599003) (lf 82466727706644) (lf 16980599003) (lf 16980599003))) (node (node (lf 1315075283132653602) (lf 1144052852273938499) (lf 135247849619506) (lf 1315075283132653602)) (node (lf 40136939708425) (lf 8855337975369133785142) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980353229) (lf 945866983227408458) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 1126010965704917012) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 1138821) (lf 3350935) (lf 1099005860212703252) (lf 1138821)) (node (lf 10846928735012546469922) (lf 9371648630159615164432) (lf 1098987168514752562) (lf 10846928735012546469922)) (node (lf 57729259970569) (lf 9372062982216054931510) (lf 57729259970569) (lf 57729259970569)) (node (lf 6376087631) (lf 1157554860163170378) (lf 6376087631) (lf 6376087631))) (node (node (lf 112711552868493) (lf 3326247) (lf 10335059994) (lf 112711552868493)) (node (lf 3288703017) (lf 6862945485923151052828) (lf 3288703017) (lf 3288703017)) (node (lf 61029271330887) (lf 9298276037806919712880) (lf 61029271330887) (lf 61029271330887)) (node (lf 1958125) (lf 9076897037348888281096) (lf 1958125) (lf 1958125))) (node (node (lf 1243039680132481045) (lf 3424597) (lf 15972810788) (lf 1243039680132481045)) (node (lf 8120639541) (lf 8043600158137004769310) (lf 8120639541) (lf 8120639541)) (node (lf 46734814781461) (lf 84671052595220) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 675618013994729486) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407060603019) (lf 3416479) (lf 13288128562) (lf 120407060603019)) (node (lf 12819325103) (lf 9297969755648862617644) (lf 12819325103) (lf 12819325103)) (node (lf 16711885015) (lf 141298384650278) (lf 16711885015) (lf 16711885015)) (node (lf 16846119099) (lf 1062931982679457812) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 92918464454789) (lf 3244303) (lf 82467935780886) (lf 92918464454789)) (node (lf 89464347826477860678565896) (lf 8043618164838932889616) (lf 1126008766681628740) (lf 89464347826477860678565896)) (node (lf 8560262142083443769480) (lf 9298122885732774887482) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114587343) (lf 1157562559563251828) (lf 17114587343) (lf 17114587343))) (node (node (lf 25840603750411) (lf 3424565) (lf 115459056353306) (lf 25840603750411)) (node (lf 11289668611578937106466) (lf 7527082315773431414812) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 131406606491847) (lf 9127862280) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980517101) (lf 675616913275142156) (lf 16980517101) (lf 16980517101))) (node (node (lf 118209782161559) (lf 3514795) (lf 134148203773988) (lf 118209782161559)) (node (lf 67624059232307) (lf 8043708244528061857822) (lf 67624059232307) (lf 67624059232307)) (node (lf 134155184308437) (lf 141303082745876) (lf 134155184308437) (lf 134155184308437)) (node (lf 66528440148023) (lf 1125977980355772430) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85835946946058649289785356) (lf 981870486714081308) (lf 16509747268) (lf 85835946946058649289785356)) (node (lf 96718788214909369626001440) (lf 8855355984270085161004) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 52232909840411) (lf 13556596769) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067180221) (lf 294932) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1812045835) (lf 3326231) (lf 111060741341206) (lf 1812045835)) (node (lf 59927477723149) (lf 8043492068447412797464) (lf 9076707920249398837318) (lf 59927477723149)) (node (lf 14698537163) (lf 9150539933640156676168) (lf 14698537163) (lf 14698537163)) (node (lf 1827025) (lf 9076473698983914684424) (lf 1827025) (lf 1827025))) (node (node (lf 927837191354310794) (lf 3227973) (lf 1044919782925172762) (lf 927837191354310794)) (node (lf 16376070325) (lf 8043681221830785957916) (lf 16376070325) (lf 16376070325)) (node (lf 7583965257) (lf 17248124940) (lf 7583965257) (lf 7583965257)) (node (lf 1648386740367253582) (lf 111060070252556) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 84626873552489231146975240) (lf 3285391) (lf 1108013059601661988) (lf 84626873552489231146975240)) (node (lf 4094124085) (lf 9150404808059149271080) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748119) (lf 1098966829831716886) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393833) (lf 130851414065166) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882882575) (lf 927837185984978990) (lf 137452510462026) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 9297996778346138517550) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 120410684874907) (lf 17248993398) (lf 120410684874907) (lf 120410684874907)) (node (lf 69826975227999) (lf 15570108436) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 42332338626571) (lf 3408159) (lf 945838390623371286) (lf 42332338626571)) (node (lf 11142328850567662002190) (lf 6198817663272125448220) (lf 9076870070726705397868) (lf 11142328850567662002190)) (node (lf 121509793849485) (lf 9372062994310682837068) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642281) (lf 134149546344456) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 97316511015049) (lf 3244363) (lf 9076870025646728658970) (lf 97316511015049)) (node (lf 135802102669479) (lf 6862945487022662680606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1522263958689046594) (lf 88520215789582) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 62129856946281) (lf 1107962482066489356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 32437539397643) (lf 3309943) (lf 1062940778772709414) (lf 32437539397643)) (node (lf 16980091061) (lf 9372080988917983051816) (lf 16980091061) (lf 16980091061)) (node (lf 9076770979996205891734) (lf 1157559254988521498) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827377979483) (lf 7748542316153569624078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270365) (lf 1080977167783411779) (lf 134156391448686) (lf 270365)) (node (lf 1468220762355195970) (lf 7822338320538517733428) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 6241820701) (lf 141303619682372) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 111055641018388) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 9463472261) (lf 3547567) (lf 1108016358136594452) (lf 9463472261)) (node (lf 100617059377319) (lf 8043492064049366286352) (lf 1044950569250865202) (lf 100617059377319)) (node (lf 99135754527527676485861384) (lf 8043699252721969889338) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523604055) (lf 1157560357721391178) (lf 8523604055) (lf 8523604055))) (node (node (lf 6346382602072256233604) (lf 3391789) (lf 945840589646364698) (lf 6346382602072256233604)) (node (lf 7583703081) (lf 6862963500321660567580) (lf 7583703081) (lf 7583703081)) (node (lf 100948774286038799349235726) (lf 88519813898248) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958091) (lf 7453124193896525578252) (lf 1958091) (lf 1958091))) (node (node (lf 47830836387863) (lf 3490135) (lf 108856349179940) (lf 47830836387863)) (node (lf 12416639157) (lf 7822257243650597011486) (lf 12416639157) (lf 12416639157)) (node (lf 64327672045589) (lf 91270269943828) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028053) (lf 8781325797102559870990) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073901723) (lf 3539325) (lf 15838576690) (lf 120409073901723)) (node (lf 12819292319) (lf 7379535393577343860780) (lf 12819292319) (lf 12819292319)) (node (lf 14564368537) (lf 1125991177113255974) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084797) (lf 84664811470868) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 110512261111941) (lf 3457297) (lf 1071939182068531222) (lf 110512261111941)) (node (lf 128105521160359) (lf 9372062961325334003728) (lf 1044950569250865220) (lf 128105521160359)) (node (lf 43435877294091) (lf 9298140900131284402234) (lf 43435877294091) (lf 43435877294091)) (node (lf 778329) (lf 5534662808028219293704) (lf 778329) (lf 778329))) (node (node (lf 96216999387275) (lf 3506491) (lf 134150754304026) (lf 96216999387275)) (node (lf 1482805) (lf 7896026204447548293148) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 909801900177178632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484269) (lf 9076473701182937939980) (lf 16980484269) (lf 16980484269))) (node (node (lf 118209782210711) (lf 3228003) (lf 945864778902454308) (lf 118209782210711)) (node (lf 67623924949019) (lf 8043744273325080887326) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426915254295) (lf 1157509776696098838) (lf 65426915254295) (lf 65426915254295)) (node (lf 1684412239320891446) (lf 7453232281387094294542) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 103914386186381) (lf 927828389891956766) (lf 127556637229126) (lf 103914386186381)) (node (lf 1564833) (lf 8855392013067104190508) (lf 1564833) (lf 1564833)) (node (lf 67626072694811) (lf 14093533217) (lf 67626072694811) (lf 67626072694811)) (node (lf 139104664395965) (lf 11140382740) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 5033385995) (lf 3490073) (lf 130851950936086) (lf 5033385995)) (node (lf 130304812884109) (lf 8855211858086892765208) (lf 9076897071433748742214) (lf 130304812884109)) (node (lf 59928551710789) (lf 9372081006510169096264) (lf 59928551710789) (lf 59928551710789)) (node (lf 1810641) (lf 74770146426888) (lf 1810641) (lf 1810641))) (node (node (lf 44531361898509) (lf 3162439) (lf 8560181047596826542106) (lf 44531361898509)) (node (lf 31339772796967) (lf 8043708243428550230044) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448521) (lf 141296639967244) (lf 14027448521) (lf 14027448521)) (node (lf 17114734831) (lf 130851279847436) (lf 17114734831) (lf 17114734831))) (node (node (lf 84628054252200188107194376) (lf 3408241) (lf 11140481062) (lf 84628054252200188107194376)) (node (lf 4094074925) (lf 8855274917277769089064) (lf 4094074925) (lf 4094074925)) (node (lf 122609976631495) (lf 141297579229210) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 78069889384462) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87421577519247) (lf 837769590745808950) (lf 134154512400466) (lf 87421577519247)) (node (lf 680003) (lf 9371846805035894243374) (lf 680003) (lf 680003)) (node (lf 8191345281055680184474) (lf 17249026170) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711701987074490430) (lf 16509747220) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 24740957921293) (lf 3522847) (lf 1107967979624628246) (lf 24740957921293)) (node (lf 131404458746023) (lf 6715326497336932417564) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472298815690) (lf 9298239990318203011150) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1621361844068098088) (lf 909801896485994504) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7674638256168252850312) (lf 3391821) (lf 91262820859940) (lf 7674638256168252850312)) (node (lf 135801968320663) (lf 6862963501421172195358) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211795902611) (lf 17248141326) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279994892218925104) (lf 675618010907705358) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029859659787) (lf 3449251) (lf 1098969576328691750) (lf 50029859659787)) (node (lf 9298010295745849426076) (lf 8855220876281263800364) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973401685) (lf 1318948) (lf 5973401685) (lf 5973401685)) (node (lf 1702429936701104218) (lf 9076842997451894620174) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1319069) (lf 1144034160575987779) (lf 137455329034356) (lf 1319069)) (node (lf 13826064583) (lf 7822347327737772490804) (lf 13826064583) (lf 13826064583)) (node (lf 14832853205) (lf 909835987185123398) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 135247849619476) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 40133852274697) (lf 3293449) (lf 693636809342795798) (lf 40133852274697)) (node (lf 1384489) (lf 7379472327789397770256) (lf 1126015363751493682) (lf 1384489)) (node (lf 119310502125705) (lf 8043708259921224646714) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523603999) (lf 1157562557281550418) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046286980775231620) (lf 3359023) (lf 747682203894595610) (lf 7527046286980775231620)) (node (lf 11879702673) (lf 8855211860285916020764) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967751) (lf 1319041) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930637) (lf 76969169551372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252047977422454807) (lf 3490139) (lf 135247849472036) (lf 1252047977422454807)) (node (lf 12416622761) (lf 9150422816960100646942) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 1056788) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138555110105300) (lf 747675606019506190) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 8043618172539944263818) (lf 3441023) (lf 16778215474) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 7527172396562072010796) (lf 17114325151) (lf 17114325151)) (node (lf 9150562459341049888920) (lf 557089) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727329366077) (lf 891797393312530452) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 110512261243017) (lf 3195157) (lf 91269531746326) (lf 110512261243017)) (node (lf 1044931881915957384) (lf 6715317487938654404632) (lf 1108013059601662020) (lf 1044931881915957384)) (node (lf 99739700883462732043010058) (lf 9298276008120105762874) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 761937) (lf 74769206771720) (lf 761937) (lf 761937))) (node (node (lf 113811198713999) (lf 3408193) (lf 891797393312727066) (lf 113811198713999)) (node (lf 64324987412517) (lf 7600896313666168111132) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 1157559253780561928) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 9395535884) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386419859607) (lf 3178857) (lf 1126008766681628708) (lf 963870386419859607)) (node (lf 138001528610971) (lf 9371927861033094037534) (lf 138001528610971) (lf 138001528610971)) (node (lf 65427317907527) (lf 10805755926) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775308983) (lf 9076545759876487626766) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 990895282853224588) (lf 783720897659125804) (lf 135253218738246) (lf 990895282853224588)) (node (lf 1548449) (lf 9150666019036560490540) (lf 1548449) (lf 1548449)) (node (lf 121510733439179) (lf 15570575464) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 945847186716147732) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13624254603) (lf 3293467) (lf 82467935895574) (lf 13624254603)) (node (lf 1062952877965025420) (lf 7822230218754297856024) (lf 9224471026222716846154) (lf 1062952877965025420)) (node (lf 59929625468997) (lf 9150539935839179931724) (lf 59929625468997) (lf 59929625468997)) (node (lf 2105561) (lf 9127215112) (lf 2105561) (lf 2105561))) (node (node (lf 82208726765350394861289480) (lf 3293511) (lf 8560235090792355086362) (lf 82208726765350394861289480)) (node (lf 34638307680279) (lf 8043744272225569259548) (lf 34638307680279) (lf 34638307680279)) (node (lf 16174948557) (lf 1157540562351046668) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 76970377756684) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 828750302635278472) (lf 3539313) (lf 115459861659686) (lf 828750302635278472)) (node (lf 8389107757) (lf 9371846801737359360040) (lf 8389107757) (lf 8389107757)) (node (lf 118211661586583) (lf 141297579343898) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 1062927584633176078) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 122606218043535) (lf 981886979388497978) (lf 130857453863016) (lf 122606218043535)) (node (lf 1459208065542299714) (lf 9298140893534214635566) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 9224371956382669815962) (lf 141303753916466) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106302) (lf 111055640870932) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9887797112474236461066) (lf 3260709) (lf 7748542320551616135190) (lf 9887797112474236461066)) (node (lf 1071953480082833550) (lf 7600770212876601507868) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1062970472097464460) (lf 8855419057754612645974) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905372803241) (lf 891787497708224520) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161240211) (lf 3457359) (lf 1107976775717404708) (lf 14161240211)) (node (lf 1107986675685179542) (lf 6862972508620426952734) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 981902380739747986) (lf 1157533965415399438) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9445818464107210014896) (lf 78069889138702) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10404369013426366930954) (lf 3187075) (lf 9076707902657212792870) (lf 10404369013426366930954)) (node (lf 8523341883) (lf 7379508371979579588652) (lf 8523341883) (lf 8523341883)) (node (lf 5973385289) (lf 141302814277668) (lf 5973385289) (lf 5973385289)) (node (lf 1702429936633724986) (lf 693636807732150292) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 319523) (lf 1144046255204073539) (lf 115454224400434) (lf 319523)) (node (lf 44535120453701) (lf 9372080995515052818484) (lf 44535120453701) (lf 44535120453701)) (node (lf 14832804045) (lf 1062958374515998790) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 945866977925742612) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1188989885655154697) (lf 3522827) (lf 8781343815899115896854) (lf 1188989885655154697)) (node (lf 57727112241189) (lf 8855211853688846254096) (lf 1108019656671526962) (lf 57727112241189)) (node (lf 1044953874766045382) (lf 8043735281518988918842) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 14967070879) (lf 1126029660020228204) (lf 14967070879) (lf 14967070879))) (node (node (lf 43431850270731) (lf 3195187) (lf 10335174682) (lf 43431850270731)) (node (lf 11879653521) (lf 6862972507520915324956) (lf 11879653521) (lf 11879653521)) (node (lf 131405532717255) (lf 137449759055994) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639378441600868428) (lf 1044912086343385100) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 100615582834835) (lf 3408225) (lf 115454224400420) (lf 100615582834835)) (node (lf 16711622825) (lf 7822338308443889827870) (lf 16711622825) (lf 16711622825)) (node (lf 120960776315090) (lf 111061479538708) (lf 120960776315090) (lf 120960776315090)) (node (lf 1135043461982617780) (lf 909805195020763150) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 15944730714125) (lf 711647910458277904) (lf 15570108484) (lf 15944730714125)) (node (lf 499761) (lf 9150485875051465343020) (lf 499761) (lf 499761)) (node (lf 52232909905995) (lf 13288128545) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672121417788) (lf 1062934181702746132) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 900812294652502148) (lf 3162391) (lf 9224119716864478986262) (lf 900812294652502148)) (node (lf 1417261) (lf 8043483061248158040088) (lf 1126035154961088580) (lf 1417261)) (node (lf 120410416455883) (lf 9298077857433082495048) (lf 120410416455883) (lf 120410416455883)) (node (lf 729121) (lf 1098953083653881864) (lf 729121) (lf 729121))) (node (node (lf 783713206245908618) (lf 3522881) (lf 1107970178647736346) (lf 783713206245908618)) (node (lf 93091568025198314593337364) (lf 8855274910680699322396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465169) (lf 1157509776025010188) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 91268860657676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 31337759301653) (lf 3244397) (lf 1126010965704917028) (lf 31337759301653)) (node (lf 1126004373065261210) (lf 8855211866882985787432) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 103367511432038939215151126) (lf 1044923634303172630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136356019486902) (lf 111060204470286) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 52228882915351) (lf 1135001672419401772) (lf 129755928952906) (lf 52228882915351)) (node (lf 2105529) (lf 9372080991117006307372) (lf 2105529) (lf 2105529)) (node (lf 122610245066955) (lf 15973228654) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243729007) (lf 557076) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 909811796654784651) (lf 3473693) (lf 1062931982679687190) (lf 909811796654784651)) (node (lf 61026184060967) (lf 9371783742546483036184) (lf 9076897078030818508882) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 9298140910026889052236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9445732885817342951584) (lf 115457848393736) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82209907429036952849055752) (lf 3490121) (lf 8707908122574102265882) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 9298140883638609985564) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948497) (lf 1125988426924900364) (lf 16174948497) (lf 16174948497)) (node (lf 16040714415) (lf 891789696731480076) (lf 16040714415) (lf 16040714415))) (node (node (lf 972878685320454280) (lf 3342709) (lf 134151559610406) (lf 972878685320454280)) (node (lf 12685107357) (lf 9371927866530652176424) (lf 12685107357) (lf 12685107357)) (node (lf 135804116066455) (lf 909811795781828634) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 1071934784022282254) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627843104910) (lf 1080976068271767587) (lf 130857722298476) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 7896026217641687826484) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369947) (lf 141300800766020) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 134148203626516) (lf 2105473) (lf 2105473)))) (node (node (node (lf 95117487743109) (lf 3211559) (lf 9002956946363166375958) (lf 95117487743109)) (node (lf 3288719405) (lf 8855148809891132719132) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556295) (lf 9298239996915272777818) (lf 61028197556295) (lf 61028197556295)) (node (lf 136355549880488) (lf 9002920909869565952008) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 46732801155093) (lf 3277139) (lf 13556596772) (lf 46732801155093)) (node (lf 3825655833) (lf 6862999530218191224862) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 1157559254183215118) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1107963581577723918) (lf 2007157) (lf 2007157))) (node (node (lf 120407194837147) (lf 3309947) (lf 9076870032243798425638) (lf 120407194837147)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 5973286937) (lf 11140382753) (lf 5973286937) (lf 5973286937)) (node (lf 16980598971) (lf 82467935666196) (lf 16980598971) (lf 16980598971))) (node (node (lf 1315079681179164706) (lf 7526956208386795044880) (lf 137447141310514) (lf 1315079681179164706)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 14832738461) (lf 1157540566511796298) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 1062964968028782612) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1108013059601661972) (lf 1204357)) (node (lf 1324083581899038754) (lf 6346391609265000529936) (lf 1126008766681628722) (lf 1324083581899038754)) (node (lf 99135754527527676485877828) (lf 9372080996614564446262) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523604059) (lf 1071967772794011722) (lf 8523604059) (lf 8523604059))) (node (node (lf 95118293049477) (lf 3424553) (lf 84666959036442) (lf 95118293049477)) (node (lf 3288702993) (lf 8043537106642709839900) (lf 3288702993) (lf 3288702993)) (node (lf 61028197523471) (lf 9372063014101892137072) (lf 61028197523471) (lf 61028197523471)) (node (lf 2056429) (lf 639588114242846732) (lf 2056429) (lf 2056429))) (node (node (lf 1243039680132513813) (lf 3539285) (lf 16375513124) (lf 1243039680132513813)) (node (lf 3825541145) (lf 7379535385880762466334) (lf 3825541145) (lf 3825541145)) (node (lf 64327135158293) (lf 141297579147284) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407239156768820) (lf 7453160223793056235534) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 120409073885339) (lf 3441021) (lf 13556596786) (lf 120409073885339)) (node (lf 12819325087) (lf 9371756731943835041836) (lf 12819325087) (lf 12819325087)) (node (lf 14564384921) (lf 1157552658723962918) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 1071939182068416532) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 110510650499205) (lf 3375377) (lf 909809593067274262) (lf 110510650499205)) (node (lf 97318121824393) (lf 9371783738148436525072) (lf 945866977925742660) (lf 97318121824393)) (node (lf 1044953874766045320) (lf 9371909862027747311674) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 14966972575) (lf 1126035157578367094) (lf 14966972575) (lf 14966972575))) (node (node (lf 43432789794827) (lf 3359031) (lf 127553684439066) (lf 43432789794827)) (node (lf 1378131176279400482) (lf 8043591149838238384156) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 122609439662223) (lf 17248092168) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177933) (lf 675616914483101708) (lf 16175177933) (lf 16175177933))) (node (node (lf 100615985488019) (lf 3539297) (lf 135247849619492) (lf 100615985488019)) (node (lf 67624059232283) (lf 8855364983772758523934) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761367) (lf 141303619682324) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 91268994875406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736280084) (lf 1144000075715338268) (lf 16778215492) (lf 85837127663781805736280084)) (node (lf 1564861) (lf 9150503889449974857772) (lf 1564861) (lf 1564861)) (node (lf 67626341195803) (lf 13557309514) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067049149) (lf 4563697684) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 5033271307) (lf 3408153) (lf 115458787917846) (lf 5033271307)) (node (lf 11068532865974057410572) (lf 6641602569237720039448) (lf 9002956972751445442630) (lf 11068532865974057410572)) (node (lf 120410416439435) (lf 9298239987019668127816) (lf 120410416439435) (lf 120410416439435)) (node (lf 2105567) (lf 84671522357256) (lf 2105567) (lf 2105567))) (node (node (lf 1187857) (lf 3260741) (lf 1071941381092048922) (lf 1187857)) (node (lf 16376103093) (lf 8043699236229295472668) (lf 16376103093) (lf 16376103093)) (node (lf 5436416017) (lf 141296639819788) (lf 5436416017) (lf 5436416017)) (node (lf 1648386740367253550) (lf 115458116829196) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84628054144109948558278664) (lf 3309935) (lf 1126027458379579428) (lf 84628054144109948558278664)) (node (lf 4094124077) (lf 7379535391378320605224) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415303) (lf 1157559254720086038) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943320) (lf 134149948997646) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86441664369572614550798358) (lf 1080959575597277230) (lf 127557442535506) (lf 86441664369572614550798358)) (node (lf 565315) (lf 9371783754641110941742) (lf 565315) (lf 565315)) (node (lf 138003407855771) (lf 16778215457) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634747966) (lf 15838576660) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 24740957888523) (lf 3440927) (lf 1044917583901917206) (lf 24740957888523)) (node (lf 91277957943850287122137102) (lf 6346391615862070296604) (lf 9224480053213180903534) (lf 91277957943850287122137102)) (node (lf 130305886871693) (lf 9372081008709192351820) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129453998121) (lf 135249057988616) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114908697059465) (lf 3260747) (lf 9224443978236673507354) (lf 114908697059465)) (node (lf 105015642742935) (lf 8043537107742221467678) (lf 105015642742935) (lf 105015642742935)) (node (lf 1522266157712302146) (lf 141296773922830) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 111225898279995991999184976) (lf 1125976880844406796) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 50029725442059) (lf 3375481) (lf 1098969576328544294) (lf 50029725442059)) (node (lf 12684992669) (lf 6641611587432091074604) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061472918) (lf 1157560354500165658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979451) (lf 9002920913168100835342) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270361) (lf 1144027563506122819) (lf 135255903092846) (lf 270361)) (node (lf 1468220762757849154) (lf 8855355988668131672116) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 8389369933) (lf 141303753916484) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 115454224400404) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 9396355205) (lf 3383707) (lf 1126034055449444372) (lf 9396355205)) (node (lf 11678318759) (lf 9371702673355143708688) (lf 1062964968028782642) (lf 11678318759)) (node (lf 128107132035271) (lf 8855355991966666555450) (lf 128107132035271) (lf 128107132035271)) (node (lf 6376054815) (lf 1157562556744679498) (lf 6376054815) (lf 6376054815))) (node (node (lf 7526974222789667537028) (lf 3440941) (lf 1098962979258662938) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 7527046286976412385308) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929432590) (lf 88520082333708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056395) (lf 675616911396077580) (lf 2056395) (lf 2056395))) (node (node (lf 47832447000599) (lf 3539287) (lf 111055640870948) (lf 47832447000599)) (node (lf 12416639145) (lf 7896044219945569435678) (lf 12416639145) (lf 12416639145)) (node (lf 64327135043605) (lf 141298384551956) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 9076473702282449567758) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6862900449933387776138) (lf 3359103) (lf 15972810802) (lf 6862900449933387776138)) (node (lf 17114325175) (lf 7527109346167288709164) (lf 17114325175) (lf 17114325175)) (node (lf 16711885001) (lf 409633) (lf 16711885001) (lf 16711885001)) (node (lf 68727732019293) (lf 10334978068) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 92919001391241) (lf 3490065) (lf 1098960780235407382) (lf 92919001391241)) (node (lf 128104447402121) (lf 9372080975723843518480) (lf 1098993765584617540) (lf 128104447402121)) (node (lf 50032947060747) (lf 9371927876426256826426) (lf 50032947060747) (lf 50032947060747)) (node (lf 778321) (lf 78074452492296) (lf 778321) (lf 778321))) (node (node (lf 113809185431691) (lf 3522875) (lf 135250265948186) (lf 113809185431691)) (node (lf 31339638579237) (lf 8043600157037493141532) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 1157552656710696968) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906480301) (lf 9224047653772882788364) (lf 15906480301) (lf 15906480301))) (node (node (lf 819742003801809042) (lf 3260771) (lf 1062958370958917668) (lf 819742003801809042)) (node (lf 94905178124558541550665754) (lf 8855419026968287068190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65426781003847) (lf 141297310793750) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684415537855774774) (lf 7748380186566983991310) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 121506572230797) (lf 981871586225709086) (lf 129755660517446) (lf 121506572230797)) (node (lf 2105535) (lf 9371900847131911159852) (lf 2105535) (lf 2105535)) (node (lf 67626072629275) (lf 14094180434) (lf 67626072629275) (lf 67626072629275)) (node (lf 139104127525053) (lf 91262820859924) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9814001127880497659915) (lf 3522841) (lf 134150485868566) (lf 9814001127880497659915)) (node (lf 103365905588364) (lf 9297933715856727310360) (lf 9224471024023693590598) (lf 103365905588364)) (node (lf 42336231399437) (lf 8855365009061525962828) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105565) (lf 1098953083654012936) (lf 2105565) (lf 2105565))) (node (node (lf 26939175837705) (lf 3211591) (lf 8707755000186771390490) (lf 26939175837705)) (node (lf 31339772796951) (lf 9371873816738053865500) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948559) (lf 891789700690919436) (lf 16174948559) (lf 16174948559)) (node (lf 16175194319) (lf 134149814779916) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094462601) (lf 3457393) (lf 11140628518) (lf 101715094462601)) (node (lf 4094074909) (lf 9150422822457658785832) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068499) (lf 10805788698) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554793) (lf 909805195020877838) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 122606218076311) (lf 900822184887869498) (lf 135254024044626) (lf 122606218076311)) (node (lf 46734412161093) (lf 9298077843139431333934) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675162) (lf 17247535154) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578889967) (lf 16778215444) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 42333143965709) (lf 3178789) (lf 1125982378402545686) (lf 42333143965709)) (node (lf 131403384938639) (lf 6862900449926877265948) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280989769868) (lf 9372081009808703979598) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1621357445551554600) (lf 945830694041829384) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7674638256168252833928) (lf 3457357) (lf 945847186716147748) (lf 7674638256168252833928)) (node (lf 855785096552431766) (lf 7527046288075924013086) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 120410819158163) (lf 88520216051726) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 693632409685622798) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 50031738740763) (lf 3473785) (lf 1125991174495567910) (lf 50031738740763)) (node (lf 4228341815) (lf 9297942734051098345516) (lf 4228341815) (lf 4228341815)) (node (lf 5973401673) (lf 2105380) (lf 5973401673) (lf 5973401673)) (node (lf 1702429936701104186) (lf 9224416950041839468558) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1319065) (lf 1117024657037197347) (lf 137455463252086) (lf 1319065)) (node (lf 14362935495) (lf 8855392017465150701620) (lf 14362935495) (lf 14362935495)) (node (lf 14832853197) (lf 1157536168196784198) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 137447141310484) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 40134926016521) (lf 3326217) (lf 693636810550755350) (lf 40134926016521)) (node (lf 26940786663461) (lf 7527046280379342618640) (lf 1099005860212703282) (lf 26940786663461)) (node (lf 128106595147913) (lf 9150512904345811009594) (lf 128106595147913) (lf 128106595147913)) (node (lf 14967070935) (lf 1157559260223012968) (lf 14967070935) (lf 14967070935))) (node (node (lf 7527046286980976582788) (lf 3457327) (lf 747682205102555162) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 9297933718055750565916) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 17247535137) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930605) (lf 76970377510924) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1252047979033067543) (lf 3539291) (lf 137447141163044) (lf 1252047979033067543)) (node (lf 12416622745) (lf 9297996769550045495326) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771155) (lf 2105364) (lf 134704738771155) (lf 134704738771155)) (node (lf 138555110105268) (lf 9529753614) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 8043618171440365453450) (lf 3473791) (lf 13288128580) (lf 8043618171440365453450)) (node (lf 516153) (lf 7896107278036934131756) (lf 516153) (lf 516153)) (node (lf 1794139) (lf 1318980) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 909811792090447892) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 756688309946753156) (lf 3277077) (lf 747680004871340054) (lf 756688309946753156)) (node (lf 1044936279962468488) (lf 6862891440528599253016) (lf 1126027458379579460) (lf 1044936279962468488)) (node (lf 12175202411205714526218) (lf 9372062984415078187066) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1056861) (lf 9126969352) (lf 1056861) (lf 1056861))) (node (node (lf 113810124955787) (lf 3440961) (lf 945840589646479386) (lf 113810124955787)) (node (lf 64324987412501) (lf 7822257242551085383708) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465229) (lf 1107974028146950152) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 76969169682444) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386419851410) (lf 3211625) (lf 945866977925742628) (lf 963870386419851410)) (node (lf 104466222637210) (lf 9298239963929923944478) (lf 104466222637210) (lf 104466222637210)) (node (lf 65426780905495) (lf 10067386390) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 9529868302) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 810742495423397932) (lf 137452242026566) (lf 1302559)) (node (lf 2105533) (lf 9298239971626505338924) (lf 2105533) (lf 2105533)) (node (lf 138003542139091) (lf 17248878696) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513899808129212) (lf 1071947978161569812) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10403045515) (lf 3375389) (lf 891795194289471510) (lf 10403045515)) (node (lf 129754989961356) (lf 7896017195049270280216) (lf 9224480033421971603530) (lf 129754989961356)) (node (lf 59928551661581) (lf 9298113888429124780108) (lf 59928551661581) (lf 59928551661581)) (node (lf 1777825) (lf 9127362568) (lf 1777825) (lf 1777825))) (node (node (lf 82209907356971112272592904) (lf 3342663) (lf 8707809043382299934746) (lf 82209907356971112272592904)) (node (lf 30239992635415) (lf 8855401011470265925660) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432081) (lf 1157552656979132428) (lf 14027432081) (lf 14027432081)) (node (lf 132507191861423) (lf 945832893065084940) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 972865490711134344) (lf 3178869) (lf 127554489745446) (lf 972865490711134344)) (node (lf 8389107741) (lf 8855355982071061905448) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164759) (lf 84671052939290) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 1098956382189010958) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7010483411371519295630) (lf 1080966172667043898) (lf 134155988795496) (lf 7010483411371519295630)) (node (lf 1459212463588810818) (lf 9371927869829187059758) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1810525) (lf 141304022384690) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 115454224252948) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9887797121271134789642) (lf 3309861) (lf 9076707893861119770646) (lf 9887797121271134789642)) (node (lf 1071961176731410574) (lf 7822131141761518780444) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1062970472298815628) (lf 9298140915524447191126) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132506789159081) (lf 909801896486141960) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 115459056910483) (lf 3162451) (lf 409636) (lf 115459056910483)) (node (lf 1107989974220062870) (lf 7600842271570151194654) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 117661972979858) (lf 1157552657113350158) (lf 117661972979858) (lf 117661972979858)) (node (lf 9445818464107209818288) (lf 909805195020632078) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10404369013426501148682) (lf 3219847) (lf 9002956955159259398182) (lf 10404369013426501148682)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 8120901717) (lf 129753177489444) (lf 8120901717) (lf 8120901717)) (node (lf 17114833147) (lf 82465788182548) (lf 17114833147) (lf 17114833147))) (node (node (lf 417827) (lf 1135043453861691427) (lf 130849266237490) (lf 417827)) (node (lf 48933166964805) (lf 8043618185729653817398) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980353237) (lf 1071965573770756166) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 1098989367538040852) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1188989886728896521) (lf 3178765) (lf 747680004066017302) (lf 1188989886728896521)) (node (lf 57727112241161) (lf 9150359758868735950864) (lf 945864778902454340) (lf 57727112241161)) (node (lf 972891882211819656) (lf 8855392020763685584954) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 14967038159) (lf 1157562559026380908) (lf 14967038159) (lf 14967038159))) (node (node (lf 25840603766799) (lf 3277107) (lf 10335322138) (lf 25840603766799)) (node (lf 16174686377) (lf 8043564128240474112028) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 74775447896072) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441600868396) (lf 1098955282677137420) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 118207768879251) (lf 3440993) (lf 127550328700964) (lf 118207768879251)) (node (lf 16711622809) (lf 8043699237328807100446) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269854716114) (lf 115457378631700) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023543) (lf 1044913185855143950) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069845) (lf 783705504496336912) (lf 15838576708) (lf 51129237069845)) (node (lf 466993) (lf 7600977387255553949740) (lf 466993) (lf 466993)) (node (lf 67626341195859) (lf 13288874054) (lf 67626341195859) (lf 67626341195859)) (node (lf 114852675792886373586534460) (lf 1071941381091704852) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 900812294652559497) (lf 3211543) (lf 10066739222) (lf 900812294652559497)) (node (lf 59926672416805) (lf 9297861658262689251352) (lf 7748542346939895201862) (lf 59926672416805)) (node (lf 13893214411) (lf 8855365006862502707272) (lf 13893214411) (lf 13893214411)) (node (lf 106390194915959185433296928) (lf 1107960283042840584) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 927828394321764490) (lf 3547567) (lf 1125984577425653786) (lf 927828394321764490)) (node (lf 12617973941) (lf 9150422815860589019164) (lf 12617973941) (lf 12617973941)) (node (lf 5436448841) (lf 1157516373094875148) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 9395650572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48929945346069) (lf 3342701) (lf 1062964968028782628) (lf 48929945346069)) (node (lf 137451571470490) (lf 7379481348182792060968) (lf 137451571470490) (lf 137451571470490)) (node (lf 103367511432038939215052822) (lf 1157552657650221078) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050661371592886) (lf 115458251046926) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 34636696870927) (lf 1144008871808360492) (lf 130855440597066) (lf 34636696870927)) (node (lf 1450145) (lf 7822230230848925761582) (lf 1450145) (lf 1450145)) (node (lf 138003676356819) (lf 17248927854) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243728991) (lf 13288128532) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 1155085) (lf 3490077) (lf 1098960780235522070) (lf 1155085)) (node (lf 61027123585063) (lf 9298077831044803428376) (lf 9224471030620763357266) (lf 61027123585063)) (node (lf 100344827939109294114897932) (lf 9150666036628746534988) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 23757078562) (lf 127552476479496) (lf 23757078562) (lf 23757078562))) (node (node (lf 79724190736521) (lf 3539273) (lf 9003056027753991962650) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 9371927859933582409756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855378520966094717072) (lf 88520215658510) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203773255855) (lf 909804095509397516) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1269787) (lf 3211639) (lf 135251071254566) (lf 1269787)) (node (lf 16980091067) (lf 9298239969427482083368) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061571270) (lf 1157536165243994138) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302006923448) (lf 1107963581578117134) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140627843072142) (lf 1080976068271767619) (lf 134156257230956) (lf 8191210140627843072142)) (node (lf 12027664488512367419458) (lf 9371765743541136310324) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6241869853) (lf 141301337702468) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 135247849472020) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112709673787525) (lf 3227943) (lf 9076743922658138800150) (lf 112709673787525)) (node (lf 3288719401) (lf 9150296715071022415900) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 9298276025712291807322) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957033337000) (lf 9224281838754483224584) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 46732801187861) (lf 3293523) (lf 14093533220) (lf 46732801187861)) (node (lf 8120639543) (lf 7896017198347805163550) (lf 8120639543) (lf 8120639543)) (node (lf 48933972369477) (lf 1157560353694859278) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867093) (lf 5682272792713718054926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102814874558611) (lf 3342715) (lf 9224443984833743274022) (lf 102814874558611)) (node (lf 8523341871) (lf 8043591158634331406380) (lf 8523341871) (lf 8523341871)) (node (lf 8120901657) (lf 11141390374) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 891795194289242132) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1315079681447600162) (lf 5829873768000938803216) (lf 945864778902454322) (lf 1315079681447600162)) (node (lf 57729259986953) (lf 7822338321638029361206) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980353181) (lf 1044946175029739594) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 1071972167417741332) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 1204363) (lf 3482023) (lf 1126027458379579412) (lf 1204363)) (node (lf 1324087979945549858) (lf 6862900443329807499280) (lf 945866977925742642) (lf 1324087979945549858)) (node (lf 99135164195684672269221896) (lf 8043681238323460374586) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6376087583) (lf 1157555959674814538) (lf 6376087583) (lf 6376087583))) (node (node (lf 112710479093893) (lf 3506473) (lf 891797393312612378) (lf 112710479093893)) (node (lf 7583703085) (lf 9371702679952213475356) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330831) (lf 9372081028500401651824) (lf 61029271330831) (lf 61029271330831)) (node (lf 1941707) (lf 78074720927756) (lf 1941707) (lf 1941707))) (node (node (lf 1237015) (lf 3359063) (lf 16509747236) (lf 1237015)) (node (lf 8120639529) (lf 7527109338470707314718) (lf 8120639529) (lf 8120639529)) (node (lf 48933972254741) (lf 10804822036) (lf 48933972254741) (lf 48933972254741)) (node (lf 1675405039931916340) (lf 7748308128972945932302) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 102815008776339) (lf 3473789) (lf 14093533234) (lf 102815008776339)) (node (lf 17114325179) (lf 7527091331768779194412) (lf 17114325179) (lf 17114325179)) (node (lf 14564368585) (lf 1157559255793827878) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 1098960780235292692) (lf 2072701) (lf 2072701)))) (node (node (node (lf 92919001325701) (lf 3408145) (lf 1044917583901655062) (lf 92919001325701)) (node (lf 128104984289447) (lf 8043681215233716191248) (lf 1107996566926999620) (lf 128104984289447)) (node (lf 1663051) (lf 8855419042361449857082) (lf 1663051) (lf 1663051)) (node (lf 17114587295) (lf 76974940848136) (lf 17114587295) (lf 17114587295))) (node (node (lf 43433863536651) (lf 3522871) (lf 129752707727386) (lf 43433863536651)) (node (lf 1378133375302656034) (lf 8855247889082935050268) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 131405532684431) (lf 141296371531784) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177901) (lf 8707538819708075819020) (lf 16175177901) (lf 16175177901))) (node (node (lf 118208171532435) (lf 3162467) (lf 137447141310500) (lf 118208171532435)) (node (lf 67624193450035) (lf 9371873817837565493278) (lf 67624193450035) (lf 67624193450035)) (node (lf 48934106587207) (lf 137449758998548) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684415537923154006) (lf 747675606824828942) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 85837127663781805736280076) (lf 783713201077731358) (lf 111063962566726) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 9298077842039919706156) (lf 1564857) (lf 1564857)) (node (lf 67626072694859) (lf 13557047370) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664527069) (lf 108856349065236) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1812062219) (lf 3424537) (lf 127553416003606) (lf 1812062219)) (node (lf 90673421238059478307602444) (lf 7527046284777389129752) (lf 9003056051943247773766) (lf 90673421238059478307602444)) (node (lf 981897982156300426) (lf 9372026963314640552008) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1826977) (lf 693629112761401352) (lf 1826977) (lf 1826977))) (node (node (lf 9346855575561) (lf 3293509) (lf 1098962979258925082) (lf 9346855575561)) (node (lf 134153036562613) (lf 8855355975473992138780) (lf 134153036562613) (lf 134153036562613)) (node (lf 7583965201) (lf 88520081833996) (lf 7583965201) (lf 7583965201)) (node (lf 1648379043718479918) (lf 127552744914956) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 84628054252200188107210772) (lf 3342703) (lf 1108016358136594468) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 7600896320263237877800) (lf 4094124061) (lf 4094124061)) (node (lf 119311441649815) (lf 1157560354231730198) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 135249460641806) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550798350) (lf 1135002771931029550) (lf 129756465823826) (lf 86441664369572614550798350)) (node (lf 581699) (lf 7600959373956556062766) (lf 581699) (lf 581699)) (node (lf 138003407790235) (lf 16778535034) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 15972810772) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42333143932939) (lf 3473695) (lf 1071939182068793366) (lf 42333143932939)) (node (lf 97318524477583) (lf 6420178592157042720796) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 9298140911126400680014) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500509225) (lf 137448081276936) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114908697043081) (lf 3293515) (lf 9224470999834437779482) (lf 114908697043081)) (node (lf 135802505322663) (lf 6420241643651337650206) (lf 135802505322663) (lf 135802505322663)) (node (lf 1522266157846519874) (lf 10805690382) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 111225898279995991998988336) (lf 9076743917160580661260) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50031738724379) (lf 3408249) (lf 891803990382641190) (lf 50031738724379)) (node (lf 16980091053) (lf 7527055302971760164908) (lf 16980091053) (lf 16980091053)) (node (lf 9076798001593970114710) (lf 1157562553523453978) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727731871803) (lf 9076707889463073259534) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270353) (lf 1135026961187029027) (lf 137454926381166) (lf 270353)) (node (lf 118211393167559) (lf 9298077846437966217268) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241755165) (lf 137449758998596) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 127550328700948) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1122313) (lf 3178761) (lf 1126035154961088532) (lf 1122313)) (node (lf 12215189671) (lf 6641602564839673528336) (lf 1098993765584617522) (lf 12215189671)) (node (lf 114912455614601) (lf 9150503897146556252218) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523604047) (lf 1157554860700041298) (lf 8523604047) (lf 8523604047))) (node (node (lf 7527046280383705464964) (lf 3457325) (lf 1125984577425539098) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 7822194192156302082076) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 88520216551438) (lf 114912858300615) (lf 114912858300615)) (node (lf 137454927315146) (lf 76968230027276) (lf 137454927315146) (lf 137454927315146))) (node (node (lf 47832447049751) (lf 3359067) (lf 115454224252964) (lf 47832447049751)) (node (lf 12416639129) (lf 8043618172535514284062) (lf 12416639129) (lf 12416639129)) (node (lf 102762089264516544363790356) (lf 270356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641074869) (lf 9224047654872394416142) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8043492070650799079562) (lf 3383707) (lf 16375513138) (lf 8043492070650799079562)) (node (lf 12819226783) (lf 8043618180232095678508) (lf 12819226783) (lf 12819226783)) (node (lf 14564270233) (lf 1318962) (lf 14564270233) (lf 14564270233)) (node (lf 68727732019261) (lf 84665750994964) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 110511187435657) (lf 3522833) (lf 1107967979624366102) (lf 110511187435657)) (node (lf 828759099802173576) (lf 5829873772398985314328) (lf 1126015363751493700) (lf 828759099802173576)) (node (lf 50033081278475) (lf 9150666026733141884986) (lf 50033081278475) (lf 50033081278475)) (node (lf 1056863) (lf 7453124191697502322696) (lf 1056863) (lf 1056863))) (node (node (lf 96217938927759) (lf 3350935) (lf 137449289236506) (lf 96217938927759)) (node (lf 33538661834789) (lf 7379535384781250838556) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125297806) (lf 1071945231127920648) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091597) (lf 84671790792716) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963857191877664914) (lf 3309923) (lf 1071965570347876388) (lf 963857191877664914)) (node (lf 11585104751533025091610) (lf 9150566932148176764958) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 47834326425623) (lf 1157516373765963798) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672215) (lf 8707610878401625505806) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 990895282853224602) (lf 837761894164414504) (lf 130855172161606) (lf 990895282853224602)) (node (lf 1548473) (lf 8855419034664868462636) (lf 1548473) (lf 1548473)) (node (lf 104576584825608357357961242) (lf 14093918290) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131228) (lf 91264028819476) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9597722763) (lf 3244315) (lf 135249997512726) (lf 9597722763)) (node (lf 129754989985965) (lf 6715425574329711493144) (lf 9224416983027188301898) (lf 129754989985965)) (node (lf 59928551710733) (lf 9298086866831360507980) (lf 59928551710733) (lf 59928551710733)) (node (lf 1810593) (lf 91268592222216) (lf 1810593) (lf 1810593))) (node (node (lf 44531361882121) (lf 3227975) (lf 9002902905366661087258) (lf 44531361882121)) (node (lf 65424767508503) (lf 8043735265026314502172) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027448465) (lf 1157533965281181708) (lf 14027448465) (lf 14027448465)) (node (lf 16175194287) (lf 135249326424076) (lf 16175194287) (lf 16175194287))) (node (node (lf 119307280507017) (lf 3482023) (lf 108862791794726) (lf 119307280507017)) (node (lf 8389107765) (lf 9297996775047603634216) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631447) (lf 10335821850) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775554777) (lf 945833992576712718) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 105014032031887) (lf 918836583665786938) (lf 137453047332946) (lf 105014032031887)) (node (lf 11953868503918762827842) (lf 9298086850338686091310) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 9224371956933029609626) (lf 141302814277682) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889919) (lf 4563812372) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 42334217707533) (lf 3195173) (lf 7453376400973216923670) (lf 42334217707533)) (node (lf 855780697969049742) (lf 7379409283991684235292) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062963875027697804) (lf 9298239993616737894484) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1621361843598065704) (lf 1098953083654127624) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10403111059) (lf 3490125) (lf 1071947978161569828) (lf 10403111059)) (node (lf 1107989974287311014) (lf 7600833264370896437278) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410953375891) (lf 141296774184974) (lf 120410953375891) (lf 120410953375891)) (node (lf 132506789224625) (lf 747675606019375118) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738707979) (lf 3506553) (lf 9002902911963730853926) (lf 50031738707979)) (node (lf 4228341807) (lf 6715425585324827770924) (lf 4228341807) (lf 4228341807)) (node (lf 8120901719) (lf 17247387684) (lf 8120901719) (lf 8120901719)) (node (lf 13946306041455445753914) (lf 8781713106670514438158) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1319057) (lf 1135039055815114787) (lf 108856349327410) (lf 1319057)) (node (lf 14362984647) (lf 9298113875234985246772) (lf 14362984647) (lf 14362984647)) (node (lf 16980353243) (lf 945864784204152902) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 945864778902454292) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 40134926082057) (lf 3358987) (lf 7305604289999667413014) (lf 40134926082057)) (node (lf 31338833174565) (lf 7895981161854204739600) (lf 1108013059601662002) (lf 31338833174565)) (node (lf 128107132035209) (lf 9298086856935755857978) (lf 128107132035209) (lf 128107132035209)) (node (lf 14967070927) (lf 1126027460996972648) (lf 14967070927) (lf 14967070927))) (node (node (lf 1171471) (lf 3506479) (lf 7305658335394219212826) (lf 1171471)) (node (lf 11879686313) (lf 9371720694350722990108) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967695) (lf 141300800765985) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 909804095509004300) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1252047979033116695) (lf 3318163) (lf 108856349327396) (lf 1252047979033116695)) (node (lf 16711622837) (lf 9371783745845017919518) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206611) (lf 17247387668) (lf 134705007206611) (lf 134705007206611)) (node (lf 136355885252788) (lf 78068681310222) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 8043618172539877081226) (lf 3506559) (lf 13556596804) (lf 8043618172539877081226)) (node (lf 516145) (lf 8043681230626878980140) (lf 516145) (lf 516145)) (node (lf 67626206978131) (lf 1056836) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658419772) (lf 945840589646282772) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 900803498022609028) (lf 3293461) (lf 7453232285785140805654) (lf 900803498022609028)) (node (lf 8560118009301034123400) (lf 7526974227183351070744) (lf 1099009158747635780) (lf 8560118009301034123400)) (node (lf 12175256454401242972170) (lf 9372080998813587701818) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 729169) (lf 74770146295816) (lf 729169) (lf 729169))) (node (node (lf 113811198697611) (lf 3473729) (lf 1044919782925025306) (lf 113811198697611)) (node (lf 33538661720085) (lf 7896044218846057807900) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465225) (lf 1125988426656464904) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399170220) (lf 76970377641996) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1253401) (lf 3309929) (lf 1062960569982205988) (lf 1253401)) (node (lf 137451705696443) (lf 9372080983420424912926) (lf 137451705696443) (lf 137451705696443)) (node (lf 103367511432038939215151174) (lf 17248206870) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139654621749462) (lf 9530015758) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 17044242358287) (lf 918828887084392492) (lf 115462277578826) (lf 17044242358287)) (node (lf 1515697) (lf 9372026947921477763116) (lf 1515697) (lf 1515697)) (node (lf 121510733439131) (lf 15839010924) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872510601273245884) (lf 1098969576328445972) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13624270987) (lf 3391773) (lf 945838390623223830) (lf 13624270987)) (node (lf 1062952877965025420) (lf 7896026202248525037592) (lf 9076843034835289964626) (lf 1062952877965025420)) (node (lf 100344827939109294114947140) (lf 8855401037858544992332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2105553) (lf 108860778528776) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072140) (lf 3424585) (lf 8781596019677272358938) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 8855419025868775440412) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948553) (lf 1157554856002420748) (lf 16174948553) (lf 16174948553)) (node (lf 17114718415) (lf 1098955282677383180) (lf 17114718415) (lf 17114718415))) (node (node (lf 972878685320454294) (lf 3277173) (lf 129753513033766) (lf 972878685320454294)) (node (lf 12685107381) (lf 9298086847040151207976) (lf 12685107381) (lf 12685107381)) (node (lf 135804653068487) (lf 141297579491354) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238745) (lf 891790796243107854) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191075032088930599054) (lf 1135009369000796218) (lf 135255500439656) (lf 8191075032088930599054)) (node (lf 1459212463857246274) (lf 9298239972726016966702) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 6241869909) (lf 141300532297796) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099197104318) (lf 127550328553492) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 112709673787531) (lf 3326245) (lf 9224281846451064619030) (lf 112709673787531)) (node (lf 8781505959783715618958) (lf 7895918118056491204636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 9371927891819419615318) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 1107960283043233800) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 29139004497941) (lf 3195219) (lf 557092) (lf 29139004497941)) (node (lf 3825655861) (lf 8043564129339985739806) (lf 3825655861) (lf 3825655861)) (node (lf 119860996235410) (lf 1062927586042937358) (lf 119860996235410) (lf 119860996235410)) (node (lf 9445818464106941382832) (lf 945833992576466958) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 87421711769747) (lf 3244411) (lf 9076743931454231822374) (lf 87421711769747)) (node (lf 4228309023) (lf 7600869300864496861228) (lf 4228309023) (lf 4228309023)) (node (lf 5973385241) (lf 141303619682340) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140443) (lf 10066509844) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 29140078370853) (lf 1144050653250650147) (lf 134148203774002) (lf 29140078370853)) (node (lf 57729259987013) (lf 9371783759039157452854) (lf 57729259987013) (lf 57729259987013)) (node (lf 14832803997) (lf 1157555959406379078) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 1107996566926999572) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1188989886728962057) (lf 3244301) (lf 10066624534) (lf 1188989886728962057)) (node (lf 57727112224777) (lf 9371720687753653223440) (lf 1098987168514752580) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 8043744288718243676218) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17114587351) (lf 1126030759531855982) (lf 17114587351) (lf 17114587351))) (node (node (lf 43432789811215) (lf 3309875) (lf 108861986488346) (lf 43432789811215)) (node (lf 16174686353) (lf 9371729701549977747484) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 141296371138568) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639371844329504812) (lf 1125976880844013580) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 100615985504407) (lf 3473761) (lf 129749620391972) (lf 100615985504407)) (node (lf 1531963) (lf 8855355976573503766558) (lf 1531963) (lf 1531963)) (node (lf 134154915848402) (lf 141301337702420) (lf 134154915848402) (lf 134154915848402)) (node (lf 69827109511255) (lf 1062927584633061390) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 33537051025421) (lf 711654507528044572) (lf 15972810820) (lf 33537051025421)) (node (lf 1056825) (lf 7896125292435443646508) (lf 1056825) (lf 1056825)) (node (lf 52232909905947) (lf 13288611910) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245789) (lf 1125984577425457172) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1138699) (lf 3277079) (lf 10066886678) (lf 1138699)) (node (lf 59927477723173) (lf 6641539518842936737816) (lf 8707773038774536716358) (lf 59927477723173)) (node (lf 14698520779) (lf 9298086864632337252424) (lf 14698520779) (lf 14698520779)) (node (lf 1827037) (lf 82472499068936) (lf 1827037) (lf 1827037))) (node (node (lf 927837190414786698) (lf 3178821) (lf 909811792090791962) (lf 927837190414786698)) (node (lf 134153036562613) (lf 9297996768450533867548) (lf 134153036562613) (lf 134153036562613)) (node (lf 7583965261) (lf 10805673996) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 9395798028) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 48929945329673) (lf 3211631) (lf 1126015363751493668) (lf 48929945329673)) (node (lf 137451705688218) (lf 7379517376979811090472) (lf 137451705688218) (lf 137451705688218)) (node (lf 119311441748167) (lf 1062938032812687382) (lf 119311441748167) (lf 119311441748167)) (node (lf 139654554370230) (lf 127552879132686) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 52228882915343) (lf 837765192699297838) (lf 134153975529546) (lf 52228882915343)) (node (lf 2105521) (lf 9150395804158429397038) (lf 2105521) (lf 2105521)) (node (lf 122610245066907) (lf 16375881844) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243728959) (lf 13556596756) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 15944059559947) (lf 3522845) (lf 891795194289618966) (lf 15944059559947)) (node (lf 61026049777679) (lf 9298239960631389061144) (lf 8781713156148537688168) (lf 61026049777679)) (node (lf 130306155323595) (lf 9298239989218691383372) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 3162443) (lf 9076861018447473901594) (lf 97316511015053)) (node (lf 93696104730989123407757334) (lf 9372062967922403770396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 141296773791758) (lf 1728595) (lf 1728595)) (node (lf 1144046262788145326) (lf 945832893065232396) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 32437673631771) (lf 3252619) (lf 137450094542886) (lf 32437673631771)) (node (lf 12685058221) (lf 9372026945722454507560) (lf 12685058221) (lf 12685058221)) (node (lf 8191327264458147414166) (lf 1157540563290570778) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854496202495295672) (lf 1125977980356034574) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1318945) (lf 1135019264605519907) (lf 135255768875116) (lf 1318945)) (node (lf 12027664488512367419458) (lf 7896044232040197341236) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6241820749) (lf 141302814277700) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 137447141163028) (lf 1056893) (lf 1056893)))) (node (node (node (lf 95118293082253) (lf 3260711) (lf 8781695096670051434518) (lf 95118293082253)) (node (lf 3288719377) (lf 9297870667660967264284) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 9372063002007264231514) (lf 52232104534031) (lf 52232104534031)) (node (lf 136355079848104) (lf 9076743914961557405704) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1243022086335823893) (lf 3342675) (lf 15570108452) (lf 1243022086335823893)) (node (lf 3825639465) (lf 8043591150937750011934) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 141297310679060) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867061) (lf 6124994650483552600078) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407060603027) (lf 3375485) (lf 9076897053841562697766) (lf 120407060603027)) (node (lf 8523341855) (lf 8855247897879028072492) (lf 8523341855) (lf 8523341855)) (node (lf 14564384981) (lf 11141128230) (lf 14564384981) (lf 14564384981)) (node (lf 17114816731) (lf 909809593067159572) (lf 17114816731) (lf 17114816731))) (node (node (lf 1368103) (lf 6862891436130552741904) (lf 1044943972181000242) (lf 1368103)) (node (lf 44535120437257) (lf 7896125297933001785398) (lf 44535120437257) (lf 44535120437257)) (node (lf 1826911) (lf 1157552661139882058) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 1108000964973576212) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p40918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc39c87150a4a0b2415584e325a60a92705c7e90fca0eec1d682ed05de156c39b4dd39952100c6e94bb78fd61f9c3f28bb7274a321a5afc66716bd32b66f2844b1c152d4e3318b52802b005465653a58d2e2eea5dbc7eb0fca2eda6e9c3f91be1351e6e98d471b112ede3498699176d4e8e3f587e90cae194c20e8678a7430f5c9b881faa73f1fac3f4822d0cf54e76405882e87bb0f749cdd27f0cb94e664b6874aa72f0bbc16b8bdca72b249c32e52af8cba4abc21a53938fce1fac9c686b690af215c9c8cbe91b82318e3f487e70e292fa61dd83b50579215e3f487e518c61f9c63283bb076a1bec37f82c717d1211642b898310894e3e403894ca71b0efc1da824ca71700ac21253898016095a9c3c3bf076a093a9c2c7eb0fd219ec0198678a7071fa43f28738995332a465383f719594e06079800891b3253c46c4889901622229bfc7eb0fd219e29bec0ef00114dee02c8008a6f34a6c4654dfb8b5a37ea9bbc28d098e1baa9bac3550bd21d2c3ce937392ce26064c18980879f0f3c464887703f94dc643a88c7922e231a9b7c6b904e94db6405884c97bb1fa43f383bb076a4acc5ee4c0580560022601c1670ece359a5eec7e50fd2300c3f38c0507760ed41638bdd26d71bfc6e8cd771a4a0ac46e8536987a622fe32e88bf26cf25cc49353658c9a0f041da81b2a6c70ed41d6928f06714d861e4804908694d7e02a819691f7139c3fcc00111f6250c3fc535d8396063a9adc6570ca6002c21248cd90f2203e4b9880e841321ec1044883910623341f153598aa60fba9abc0f326ab01540045353857207f29a8c7e50c46196a9a7c6730ebd2a562ee8601268d0d4e1a98349068a2a521a9ca8b06a62afa9a6c3a30e924d2e40288b4a693134420e53479a1a06a29a2c3ad0c8a076a9a1c18102fa00229a0c1eb035d4cfe3ee85d70ed24ce631e93390f8d4cf635d933b8c7a4c0c99cc98d12314cde0f5817f035d4cd60f5835b07020f0a665c4f50b95064e14782528323064c00381908df31fac26b86f8998f331c66583c2a66717cc23653318fd61be2683cd091a0e0f0a459c8b307454cbe37186c6a65b10ec238532b842208ba991d32307454ca6028808aa64f15bc68652cf9016249241ed2cf1079201640289689a1b18f442b89831235068e68681a2924322cc445c983111524064c1890090132024490863c91df248c477532587464c0c991c8b1131b263c4c6532192ea20f289fd13f0b5244ea98fc175263b23e4427c95f109d4c6e26f80f4a63319dc3af5317852e0d7c12653158d1a11aa451c96b11454c4e1af82be82a707b40a941d583d20752988c58709a21092686c85d0746202445c4d0b9a1634341e1530f9b22363c1e14d7d9afa36041e152e7a5ce20f2986cd111a2a0f0a0acc1ed0b1e0562985c1ed02b14c2647188f892f7245c4bd530186aa4c02983c87d260b257c41148a9931e22a23e5c7dd0c1e1f2a981c7dd0f954c063ef85e9074606a445992ff9306215a97ec7e30dd24bee1d1894d129e22da97cc7df0fc61a7297bc95f12ed241e4c7890691fb263c47847ff91fa1c243ff8958927325cc49c4c6b90f60812494c9290cb92f3643f883f928620fa5b6c7eb0fce1f9463686bd18d52d363f38b6d17992d2e0058474968b1fac3f48b4d168a19845a548d3922e234a621c7e90ca6193437d85230a1a310a401c80311054bd644183e5119b200c46a47f38fe60f1c46683e4a5e70f2c97552f1878e11f494a52c983e64b2410452c383e60b5c96192bea5df0f1c0f987eb0fd219e433d83f104260f84102889d91a6245c44047fb913a1fec976c7f9000130063f587e90cca199c60052eb87ca139c974c8cd25cf25d447b48e392be238a972c04325c70f5c3f7c8bf0fde1fb63f68000a5c322fc4b98898a57f07cc95f4877900621da272c3cb09c94b7e94d88f4a5bb0eec1da82c0a51b000494681fc906325cc41841738086066c0b952d183e64b4296dc91711f924b6496865ca5b31974272892d925a4b5e4a188fa90f7197443d897512514b561e584e705524b4e47e8917113d4b4612f82089c4338842808de4a59f25d444d52cd8436081a965c1f305ae4aae32e92ab05514b2643d87f311360aa2963c6530c9a148a962c19b02094b0e10492c1a4e2226a6a3c2d51a8d4afe16b82a8a57b24b432e52bb91324ae64b9886ca56f4ac4955865ca56b1fa43f383bb076a4ace15e8714a5630acc153481d92e620723fbc3c90fed4abe93988e2a55b197415392ab925a4aa64a1889c8feb257c3fa52a181ba013c05f5295a54210e25b6c7eb0fce4a545b652a7876a0eb419a52a5922e239a5aac46b16a91fde21b88e30fee4a8e3fa8000a54349ec471529fa4fa238294ec8df253725cc45f52998fd21f942a88736a52f0f2432e52958fd61f9c34b869917ad4a4e1049281a50221ea5b6cb6d0d262daa947c68d1b524a3c6a852918cba24bc3fec7ff0ffa0002947c04b079207cc32e892f0ffe1ff40f98000a51b21b44b987eca517066c03a528980164a1e0278008a50b0f94941c8cd25031fcc3f8c7f1000149fe494927d92ea233293dc7f724f324ac32e52778aa613e293ac6970d3231ea939c95f125549c64ba887aa4df0f1c1e48deca4db086c6b6526b83e60822151c1f5054549a60fa82a4a4cf130c14586650dd1) (ReplayFast.packedGroup 6 0x38646f08adf1a45020e50192c681031f9c3f287e9191215f402e8a030ca61934041808117762b841a88add17ab03e42f193aa8c6f003c50187e70fca1fa46448bf10782195c329864d077e18dc31984c7097e28b463280e9006200bc041808100ba2d8c5308bbb15c20c1c1a893ab01f22b725dbc1c3175b195c329841a95a3348416382b917e50a2e5f887e70fca0a2c1468b63006228b20e1c00f14061f9c3f287e919122fc43ed8c4b098615e40e18a6115a2385467a8df11a422b7c20588db124625445a886e924ce0a345b1802d14592d463f387e50cae191435c8485096231b256fca030fce1f94329864d0a1a2b72568c7e50fce070c53087e91912312c2bc8bf10986280c3f587db07760ed4340822d005a0b1c5168bf3051a0c0c42586b90dd225344a7850b2731212e32b8645077e0eb456841c38386041c3f387e50fd232246258579001e1f6c0f283090292212c491896f12d31d2c285ca030fce1f943f48c890ca619341dd83b5058e148c5f9870118e1070e3f287e727722984625800f03861f9c3f28a030ca619341dd83b5058e2fcc2858d2501f62b720e1c7e50fce4ee45308645075a0f040ee8b371896003c5018d771a5a070c672450b8fce1f9432283ad0782077459b82b919fe337c0e1c1c303c21f9c3f287e9191215e45f886610986280c3ed86530c9a1914184810b18f2159438e874912d225bc4b58923123a212c31e814b0a162b762918c7095a312c413b87e70fca31b45f88bd90d7e1f9c3f28c6d0fd62f6436f80a119f12b064a88a81924620b252dc28d098e035a501c7e70fca280c5f48bf2944b115423a8c64943f0c1c1848b6300662982501c2ab18c520360289380802b2fc43f387e50cae194c1df83bb0472108c5b180151895122e2f48ca9143e1e72220d38d091611043f587e70fca195c32683c1077e0ed40d98a2501de203442b86b71502280c07480ed039600243f28a030042296c543c553025d2a063f587e7279a215a512c3b50c9a0f040d9938d144a20341e083b50c9a06cc3f587e710ae1adc5db8cd714b72edc7078d230fca194c326851b1bc2140c5688071175928969c6848b08821fac3f3864507820eb4079880d10ae1adc5db8cd71bc2113470185c3031e2b7c0ee480d8cae1934406846c9443146c3894a1f93122176491885c89174a9c245486b90d62b74560816d150121ae5438b1702c230b21e7c1f1079d122e32686450916287c43585ce943f122c32683b5078206c422087e90fce195c32283bf0d1a1a1438985cb08e2094c27484ed143e0fb4004802501d921ae21f93bc8917122c3f387e50f09122e32683b5078206c43f28657077e0eb44358a2b185a122c0749345144a2c5c0b08cbb19c201b404f809d10ae3064510827509364f42245c7e5145630b432683b5078206c443584410ca619141dd83ad0916359c56f8d5d0b4e357c566815703b234ac52d8b170212042c5ee93c318492b7e32b864d093a23c6223880d8d0e11d2245c0970fca1f9c61b83550bd230b437d83d917e21f6c32283c1075a058458b81d9159a2b7c70987990b52167c4bf8e0d101a12744788c190972122a56fc5ab19a6066c68f4acd81e249da515cd511b960cac6c8486b8fce1f945708add15821d9c6e544418882015c5158acc9017202c4354acd8882015c3f587e90fce195c3898acd26661ada566c0570cae19342388857176e380c506ccd7089a3782220c64d076a0f0450681b10cae0efc074938d00b6110450fc7eb0fce215c35b8bb7143d2a7e97d86ea952f2fc43f487e5186a198c5a84a8782ce057c5994a2b8cae193423683bf076a4e4c12b4a218fca2a7c3f387e517b22f546018bc4941b2fc43f587e90fce1f9432b864d0c8a0f041df83b5075a4f1c02c805501d206cc9e78857097e287c63186b7262e1a0c34284af04ea0cdc33d820d1c162f7439c8a0d03ce0a34510806d197a331416b8cd894432fc43f487e70fca2b7c5708ac1150e2b3454f82fd06920db433186bf25f928365f887e90fca28ac5068a210cc608046c24a1f8fca0efc1da8cd704a6280e54b8a0300e2287a54bc06d00de2a5a9e7c64d00b24f3a9e8c64d279f195c23653cd8d6e2edc66b484583c621129e5c57503c60c2407c8845829621140d253c9876a0eb419b537386aa17a43cc93730e8d4ef61da83bf049a1fac3f393bca78f1a4432b864d077e0ed402c825308e22edc42b537d80aa4df26b2c1e50bd203dc6544d619ac21d0c6b253c588d6215a9d5c1e527554f0e2a882f09ba303bc643c051001132161d18149116a211e4b5884697e31fac3f287e7190e1fa464283bb076a0af45f886ff18c637429e0c8b507454efe32683c1076a05dc0d753bd90ae1adc5db8db8924324841d1534ba6960e8a9ddc1e50296036c453c84712d620a216fc97105be202c45348a5931e22929dcc3c10776194c0ab4d0d9a1a069a9dbc96f276b248c42553b385021baa6efcd991b420fdc6da4dd380ae002200ac665002932a61aa81a8988f0c0c3a54b5f9ba632a46eb83fd1bbd2d4e3f587e516a619845af4b538fd61f945a98c46a76318f406b8807123d4ebe9d689189057211c4b5891c900f201c41553ad931e21829d5c14b108a06a29d4c72d274f226c4aec97512b94e9619592aa9adf07c40fa8d6e854b07d43f487e70fca)) (q (ReplayFast.packedGroup 6 0x55e0f681568f6f1f9c3db475f8fd21d7a3ecc7e50fb11d763f4875c8eb71fa43ad47598fd21d620ebc1e903ad076e0f481da8faf1f943eb47d58fca1f523e9c7e50fa51f463f287d08f6b1f9c3da47b38fce1eca3d8c7e70f611ebe3f387ae884307bc210488383da220a442c221074622d44b5888491770e8c31e92cf1175249e32e8c01124d22c645883a2993f0e8c45e88ba9913072c05e4c81894e0fba63bc04f01ba023a63ac0ef03964d7a61bc1f3259925ee02a8c3692830f1c296897a84f31974939894084e709cc1d4827898e3112c3fb4c6d80924bc2635d39f2745142e1e3850a9127263c4494c69a4fa21ba285c1f30a1531960fa92d492f7169c97548e78ee625ec4734bf3804602ea4bbc7bb12ed2f665ec8c030fce1f945f94c198016374260ad27d11352d5e3f487e50e721cdc1648525183121b60f8886c96a714d41f247f5808e1fd21e0c3c10cae0efc075800b01d12d1e3a1872a92c3250c4b041fd83e207f24bcc94312f12d165a28b530d762d143f487e716ae1d945a386631829313e6328c4f1bed319e6c0825f1b79319624084851bd9313e23e8e06855307d415443e1878e0f82436c1fd0cba4d9c4364c4d83e24e82625cc4b1bf6357a625c5ab0b4e35725adc7e90fca2fc463f866316b5312632686450b9e03cc2e44c3f8fd61f9c5f88c7b0eca309a5abcb570cca30fa623cc09119d30963c4892b8cba1dc497b892a9847012c3fc4c19878e4bd493548238fd61f944114bfb8fce1f945fd8c03184a1d8c6114c0992be2502600c97310da07e25fdc7e70fca306460f49778ee649ec4bb4b6183ea4aaa104c3c703e608225aec1f527492d065a08d2f1a8e0b646c14b4596a61fac3f48b5d0eca2d14617866718112d763f587e90fce2d725a9c7e90fca2fc45a98b610cca31225fcc0ef039604d25a1c3c7250924b649684e6967f1fac3f48b3f18022fe43318bfa9683351c16b82db1a712cfe3f587e916822d0c3308b3e988b21ec1034c419b860efc1d683bb076a35f49cb930e96c31fa43f28b5316c130f63dd86c8986f072c061493f92ea24fa60ccc750eca31da498c9310cb9305e3f587e90fce1a6434b8b5d99062d743338c4498071da43b3801497e72f64634876518cd2f663f387e5182630643b18c16978f1f9c42b8c110ec6302a5ddc44b1aad2ede5c7876517612e7636086bf17e12d8e4959296964f07cc6354b25813e028457b4af58fd61f945938b250d7a2bd25a8cc5b18b21a545d04b378cba49fc1f04ae190ae1fac3f38c4d15bf1aec5ce8695189d208e5e38c410d7a30f23fac1b7015200043fa8822909b078c07c83050295020e0a584090106213256ec365129906ce32a864906c206ca568c6c7086a4a944a24a618d8a198c394442189b60a7c075441f883e19442104a2d86d21ed2512c4d10bda196a374c7e30dd1287e0f6812103b9280e26c80e892d31f9c18b870d0eb525360f581b291bb0d543cd488382460c3c04048618c7e190c238484b8b021874265865a905f0f3425e845c905b18f49d781c89057078c1a38167034920962b8810b028d0a2e0f3806d0bce06a20e1c1e306a201ac0d4408981120d940c941af85660ae47e8417f861215f431e882b028d031e0298446810316140ab40158386031c00a804f012e1f9c3f28bf1078219341da828b001e03740048a2d0102079c14684c701b22b8441281af26864efc0bf898f02ba30dc59b8c8110c20dc430381c68517280c1dd83b50fca1f9c329864d0a4631c43f48c8905161f943f383c10776194c0ad8a61140619342918c71018e0ed46598d2501f204e45708d451ba206ba063c00b018d070e3f387e526ca2b84040ca030fce1f94329864d07760ed42918c71010203f40e1450b9106081a00aca03002a142c67d407f849a11b435b4015802a01fc4168415018f280c3f387e50782194c32683bb076a0b1c0ad850b0a462fcc53080c71a4920b603f8a030fce1f943f48c8917e2194c32683bf07760ed4163882d17e6198c5b18239006602042918a61018f03ec638407f80fe031a416ca031c2a35cc3f387e507760ed456840c797e21f9c3f28c4b09861fa46448579002a0f64330840911b6248c4b78a030fb60eec1da82c70a16311c5f9407f8fce1f9462583c10cae0efc00780eb145a031c03f463799f633d43a18cfc85171c040e1c2c117e501fe3f287e707820eec329815b14c2280c3f48c8917e2004c0e18cb315be327a00ac7e50fce195c1df83c100fe03ac51693a30029070e2be84c7051a079c330801301b6102c4178083917a237203fc7e70fca1fa46448bf10cae194c03f865f0cc2106c625408194061f9c3f283bb076a34941638d0917e60acc68b407f8fce1f943f48c890386287c0e1828b176e18dc3f287e700fe28b40f3800f0102248c41680d901b6212c4a6894f12da1fa464487db01062d8c0198a610afa25a2425c05d17e21f9c3f287db0cae193437486eb16a21a445128dd68107084c3f587e90cf502063f287e700fe28b40e18bb70c6e0a2c00787e919122fc43ed888712a21ba435c884b03fe08b45b18307044101fe0e1800f14061f9c3f287e919120f0432b83bf01d200c4017805d16c62984183857d0102020c6388add177601fc5708bd5069a4b745f94add8fca1f9c6328a0317e21fac11d86970d6e) (q (ReplayFast.packedGroup 6 0x1a7a676cced19de196aa0fc5c501e613daa0ec3f10cf9506e06180bd28330a4c0765417a5b6139a6b3c2591acd505623d8434a82714b41f254118c4612aa69ec3f107d934ee69e8d3b0785503e0e78269018550363cc940b930222ca334c6e30cd21c7c36153b988964ee2a04c4fb0b2a13daa03c2c9041d501616b8206a8070b6c10354018a4a4ffe27d84f4a7fb17149fdc0f309f14fe616c82a8a7ef076406153cd87924f329fac7430cdd4fce16b92688e0b1d0c38253f189a64cc29f7c55d025d3b4e227844b1da54fb62808fb6a7d7162c0ab53e985321bd29f3c12d0b0a15729f2c1b5022d4f8e3c985db11754d162989344a7c314b41f153df899a0faa991d3230f914f764718436a7b7355c4b947ef87921fbc6bb53d98a1a334a9ebc4e327ab0fc429283eca7a714941f253d189f6334a9e7c55326b20fb426583ed09f210449d053cda5464e4c4718cc4a5c34b841eb4095812a000c04853cb89ee13d429f93a0a78f175c1eb53c386221d6a249c493277f10341f542f587a64dc40fc42f385ea0e9c17953bd87ee0f4a9dcc4370b2a13dc27d83d6a767103420893a109f213dc2a585170cb54ebe10e8206998b0fc466253a58b2a149427c53a391b224629d0c5b50b7a196a9cfc93927294e6e115820ca7334a6c1e9539787e20faa9c9c7ef07a54e3646983e4a70308ac170820ea69306ac0c64b63886a238c5b141cd81de4d24170815b025e072c0e684aea6ef133437a537591a60f8a9b9c7870d394d9e371866ca6cb089c1065353831e07ac0d6865aa69f14142715349841e04c4115815aa68f0b64958534585b6045a99fc3ef07da11dc1f88cfca6670c2445d53198f721e1298bc21903f14c4e9cd930188f60f9297dc2db24d54bd69908116a5e321a41d14bd597aa258a975c805132522ae43488aa91e723cc48c52dda7360f8a957c3c908964aba96ac67d0cf20c6c967c5830eb54b362ca84e6a5770acc0fe52b1856649a2955c3f707c54a7666f87c8a52f037401c528587fa0f8a93fc2c90426083a93dcbd50cb949de97484e2a4e704e408a883f25d9499e3fe8e19913e49a270ac1cb0175384e108820d039e382e18682f086670cc41994e07923223642044e03a4d203ec2714dfb856a49a2199c333078537de2fe8369129937c69348707123a22626f0c47d1685361615587169b030fe41f14cc5998a0faa6bbc44b0a060f5a6b9c21f03f1359e16482109abf10e46abc52508ee0fba6a3c5a907d60fb423b852508724c244b94d4585024f0269cd2db10e934be136820c99ff0ac467f4d2d8a0a0ad4695c4e31a474b4c9344d2187e2347e23b83ea9a13140c5684cffa4d24aec0fe4cfd886a33ee94e83d299eb230c49286a099cb24a4670c95d0e55337e404899699b31e1c370869a912b225440b4cd787960002669c44b07ad331623b843497ab4b6c2714ad189c64b7c1eb4a95889e10d24c7c2a9114223a24c1c44b07a525d623b843892e716a4273496ba71e2462041c57b0105257e0f193468347078c0d1495783c62a524aac373267d253e1e48ad092871f7c9b9417f83ca05fa245c1e3091524ee3ef9374854b0f2c15249358aee2f52499c5e32795248e0f19300909b15dc426482583ca2092417c5df105d23763ef88dc922f1f8c9d949138fd24d3a45ec7e926310f5e1e283d68e971f843a547498fc21d223a2c7e10e89069e0f181a6834b078c0d241a983c606a23e3c7dd0f8d1f263ee87c88f8b1f743e240d383ce034a06ac1e701a90f461e283d087ab0f141ea43d3878a0f4a3a3c7e10e8d1e5e3ef879683f307c40fc43df878e0f7a1f1c3c707c507ee0f881fa81b7079c06d40d783ce035a372c7e30dc91bae3f186ea829707940a5414583ca05120a3c1e5028d050e0f28142829307940a447998fbe1e623cec7df0f391e563ef87948f371f7c3cd4435879210d221bc3c9086d10ce1e4843288630f242184439879210e2373c7e30dcd200645e8800915b22f4456485f917a217a485c9231225236e491890a915f248c46d4869924621a2000c8af0001228645788a0908722bc4214839915e20e240ac8af1029214e48b88529083245c4204837922e20da410c9171041204e48b88129033253c40c48f3929e23ca476c94f11d922564a78894911f253c447490992d62422481c96b1205235e4b588d69223260c48848eb930623aa026c98f0099243e4c7890e925f250c4ab48519286214241ac943106924964af893a903f257c40f491f92ea24d2408c975102124764b98954923725cc499465d925e197231ec9250c79246648f863c9173247431e48b7923618f240dc9190c790e8e45c83a2902f22dc1d1404d902e013240cc8190099200640d804c8003200400044e38796138a273c3cb09cd07160f081c4838f07840e340d983ce036256ec1f525610a9e0fa82a6840f07cc103420383e6080a102c1f304090f961e383e4839307840e44a1f8c42287a042c08515b928b63f38a2c940707bc501408183da020252dc1e714b520ae2ee882a997b1f8c9bb4cbb83e24d4a659c587269132a6268933298030c4c9894b6d973a2db2076c1ef01d903ae0f780ea81d307bc07441b183d606c20eec1e903b907660f481d88def1fac37b46f58fd61bd2379c7eb0de51bc63f586f0916b1f8c933415b83da056a0aac1ed02a9) (ReplayFast.packedGroup 6 0xf043b1878d0f1e1efc3c4865f0fd21f9c514844b199e38243898a9707d928a65f887eb0fd21f9c3f28ddb1bc6113c38981a7152e1cdc56a871f19591efe3f58ad7034e11542278dda810b2d3c1e0878d0af21f6c25e881b275a20243c48b4517e21d8c3b087eb0ca619343228a29010a172461f8179195a2cb43df871f038a31cc0838560810b0f045a78699168a2fc43b187eb0c9a03cc59a8181030a2ebc0428008966b2d3c1e08789168a2fc43b187650ec21fac3f487e7187e32b438f8c21152e1c4c60e83cd1bc528a64b7899717e21d8403f871d0e8e0e5498186b90d1d0f065a287610fd61f9c3268645076a0eb41e085c918f6300c31b49ef83c60d440388d0c8d3b0714405863c87831f9c3f58b450ec20ed41d683c10c6f0cdc61843c180fe1f9c3f58b450ec21a3c32f8b4f07e21fa46418bad13de27c43268645075a300c9ca8c7b127231242e7869b0d3a112411d8b5f07da0fac54b8553094e1b6c38981dd07822d3431b8b35013a28a25afc65f16be2f2c667844f17912f2e005880c975b1f9c3f589ef13e21d843f487e50cae194c326864525321cdc9e48c3118064e5463d893918922a5c34d8c6f079a333c5af8dd7089e31b45e4928919d92d6629284e6968b2d1403f8db90cc21a4c5ac87650ec20ed41d6833700fe1fa432b864d08d6303a5acc07f0cae19349e247278f761c9a5a2cda90cc201fc3f487e70cae19345a28b4f0d2e11ac6304b45968a2d3e03f8db8968b1fa43f389f5079211044d8d39f0d4111062258d9880ff1a0c03f41cd8aa634da05bc21b040901fe5a28db5169e11041f881cd07da26c45ac86570d0e191425780b3016e01fc004811d006e2d6a03fc4410d0e01fc0058b5a936307345a7844116b2195c3438645095e02dc5a289b1001201fc0058db516b736642018ca493632d6c3438b45077e0eec11c868518924f244d88db496b700145a781cd08820fc45ac86570d0e191425780b30ca60eec0ab803696b34e5c2204b4f968a377c2204b4588820fc49bf4927857207ea220c4411b6a249c2248d99078a515c6b649278fd21fac33d82130fce1adc11d8d99078a35b40f88926936326c46e544418882197c34381cd0fd21f9432b864d0c8a0efc1da83ad0d061a1439c827104160cdc6e589b10b924a642558bad168a36f254bc64d0c8a13a42e442a58fd21f9c38984fb1b620a946c849f7a8860a9a220c4410d0a372a4d8c9b1152e300c5ad49b18fd61fa43f389b118061d8c6188c330cc62d3a4d8c7e7187e26c43318b590eca2d224d8c7e90fce31f43b28c288e4735846b1444198861d8432f8687039a09643f283bf075a36a46e183c913ee3704341827504e236f4a238bf1175a11049ad804f001231249e48bcb17f60fbc23b8c3d181230b4331872324f22f7410589b0985b1fa43f28c7f180630d25e5c76127921fa43f38bcb09d61c4a5e5c7610fca194c32285611b624df42d38a2b185927de4fb87bb179527de3a186871b520f240e687e90fca27dc95e892912c2247c394866f0592084c34183bf075a083c138546ba88e36f2621cc43272151a60f88bbc9887370c3a183bf07760ed41d68d9918864c32a33c6fb289b51346cc54658a5a139aa31c7430e4d51860db80a8a8bf0f4c9b881fca8bb21dc0fe545b91a60f82a2cc213047607e2a2bc1f126d15156178820ea88b11241e941cd8d0e07329c1c9790ee5312e27485189883097c1024c05808e1ff25ecd3d507a92f4e0f98045089a2d8a5dec8bf07a907363428dcb0d0607346de43c18cae0efc07483c1190d2e764c088b6904701540c6807901750afe33c8db4839b1d84411868307760ed45ce944718824ad41088dc100fe0afc0e64b9d875a0ed41dd83bf261e36a43b0833710461fa43f387e50c9a191494c93830e6e17246d882c90a4a169c61f8c6509ce23fc450926905562e74a2287151b812e7635e8bd2839b1d8432b86530c9a19141dd83ad05de0bc41068b9d26b203c42a984af07da13e40278c050b9e07342124b9d802a1d841da83ad066e1fa43f286570ca6193432285190b922ef45ce8bd9095e31d45158c4b1859514e0fa865ca8a3169c273544f8d762f5a5e8c96125792efe0f99278977b2efc5de8bd0977f1bf43818bbe97a71d945e9544d9b8214046d8544b85aa2d82a24c2110fd61fa41df83bb04624cac20a8678977b1bfc5de54479b961eec6e154458fd21f9400a8c7f0dfe1bf49349443a5a61392a20c3bb075a0bc2937c86f24e2081a411c683104636f26ffd281040d319e6278c669047208c3f587e90cf20fc4343926f1bfe368423d8d6d03e22cda679c48108f633caa1fc3bf07760ed41d68da119d635f4633cc6725dd37fe3438da89bdb0f8440a88d499ab4e3c4ca4ccf9bfe37b41fb8dda90472f2c329865708361a0c32286870956208a5e5c6831b7901fe3f587e70cae19341df83b500fd2f261df83bb076a0eb466a8ccf07ee331a411cddf0fd61f944118b9d17921aec5e5543d87ee50e2a1dd37907c150e61f09399119550de1df83bb076a0eb46be543587ee4da2a19c6dd0fb150c6188875ca85f079c48c88b9100e211c06c839d029550b62f585cea85708ac1075429852a1bd2590cb2102be2b22a13c27304ea0a441075425871e076aa11c0330632056aa10c5870afe0fa2677c6e3273e)))) (q (q (ReplayFast.packedGroup 6 0x148c1638beb17da183c25c86bb09192d460d38ac194b6201c42d48578cae193403f8b4f08d6215a4fac13b1175215e5af88568e0b1fac3f3870517422ec43498bae8e0b08ec3f587e724ea2d42042cd990fd21fac0428679169e195c326807f08d60fc46d483c90fce112c4fa8704942b07c445f49f5810a1fa43f5867b1b522d3c22587891b82084c1e487e718c61c4c15584fb189a35b24f3c3090afa1d2437489dfa71e25b2220c1f31889021603f8db9088236d40428da907921fa43f383bf07760ed41d68dc10e26366427d844b07a24c3c46394528e0b277c9b444418056110494c8db5010a36a41e487e90fce1e246e1874313ea24a495e891f125e19bc382807f0fd21f9c1df83b5049e35b40fb8bb8888301fc6dc864d0ec219142e48da900fe195c6d885a7279230fc220869308d62f1a220c02b1b521f9c4f3844103170f2493c88e3257a4b5c0c5843092eb0f2496c47db92ea0fba256c07f1c1e112c6ee418b88ee2d641f7402b805631640ff87eb0fca195c32283bf075a12b413786df18ae313ca1f402b876a0efc03f824f18b207fc0c58da90fd61fa432b864d0776025c0158c570cf63174117800f08d630bc5068b3516ce285442b8ba305021af426386e915820362015cc590316096462f8c5b00564f245d2402b831636d462d8c5903fe1fac3f4864d0c8a0efc1dd867b0cf208bc015935726c6173c3ed4ba598b6062c32686450b9236d43edc3b5077e01fc1278c5903fe36a43f587e90fce1f6c32b864d077619ec62e822f270a11ac6178a0d166a28545238ba110ae2e345d28ba71746079c25d828d0afa0c2430185db06e60d2445d4c5b8d12316a62fcdb525de368262dcc5b18b24a3c02a81ff0316195c32283bf075a12ac13880bf1b6a31763f587e9077e0eec33d8679006208ba62dcc5903fe1a2462b8da118ce33aa627cda919e6313c67c4c5998ae0efc1dd83b5075a31ac6be4c57831636d2624c2d524d1310e02a8c8898770f144984c399856057c56d4c35808e518219dc07f06763872619c69516f12f1e3f3885718b61d945e34b518fd61f9c5a84a0d877e0eec1da83ad141a113c663844b141b01fc5064c2f801631da616c7eb0fd21f9c62f8c5d0dfe2f92610c04b0871307640288b8982f4e5c1ea427984f230f2608c3f107a9303e28083d497a32f443934bfba57a2f769549268979f1fac3f487e7077e0ed46308c5d0d2a093c5d24bc980fe4e1a5ddc3cb25b12ed633281f8975b4cdc0044b93802a1fac3f3944f179d2dae492869e96bf2fc4349801496b7015c0614b5583e621ec9684b4d8a6224b25a2c3c725212c5e5868b01021a2902570c763162d2b5603e80ec952f1a5c34a8c1095274b1c27a4a2980fe195c32683bf076a094c2388cc3089e2b846de49ed890236f23dfc44f1985062e03f818b1b710f7627d8bbc831736a4042865f00fe195c329864d077e0ed40c5846b1b32106c225824f1725062e32f86570ca6106c6d4808500fe195c326846b1b32112c3f587e718721a5461d40ad8e3e0f72042c18b010a372c3448dbd1b522d3c05683f10fd21fac37189ed1a3e0f2493c89291812247c997866b04b2084c106926d286d061616c8ce4815b1984056865f077e0eec11886670fd60ed403f824f16760fc432b864d1b72305c5aa40ad96b61efc1f8866103160fb41f581850af2021432b8645145208341088a93006e02b406e84af14971a246e540ad876a0efc03f824f17e218143f587e70fb6195c3268471166a03a45da8b6b14962e8c05685db06fa079425e8009101204a4a2089970e3a1f1a549c3b5077e01fc1278bf10c0a15e43f587e70fb619340058023129a2cd450d8bb516d6292c54981e7098a09fc2ed837d06120d5445d4a298cc2199c1da83bf00fe093c3df8bf1030a18142bc80850fd61f9c3ed86570c9a28a40058471166a2ed459d8a4b1746176c10581e5097a20245c4899706f21c843e34a298f7e0fc40c583eb0cae191401b80b30db612ba3dfc7bf041e00b401383b5077e01fc12781850b2a19842bc80850cae1934514815d152e4d0c994847115aa2cd66dc8d6d0482330a56acbf10c0a1fac3f387db176a286c5498ba30bb6079c262835500da343254bc7e70fca276a514c3b50fce1f941d6833513b71e146e547bf87e2062c44183ec836319341da804f00aa06c21e0c07f0cae1934235418b8cbe377a0c2cb4f0316061219dce0d089637a20c5c4411b5106166d483c90cc20fc432f81850cba4a94218847707d6377a0c2c07f0fd6195c326846b13b5021603f87eb0fd21f9c3ed86570c9a19143b08b4517e22d3c1e087650ec61e343c78789010a0cec2bc846b13ba31644ed8c0d0b9e19740c2818b02ba4a945638b1f0c261efc51487131c1128a60f187f70862011425b8d0c8f7f1fac32b864d00fe11ac4ee89db272a4a6c62c8bf10fd21f9427d8a970e6e315c38f83d71bc90cee03f87eb0fd2195c326846b18b902161e08b4517e21d943b087eb0fd202149e48c2e810b0f045a28bf10ec61d843268645076a0eb4042815d0b9e0cec61f40859b322d3c32f8b4507822fc404287bd195a1e243f487e70ca619342258ccf1c124a645104085969e0f045148ad50af212f43c687db116e021497f87be95ab32542258c9694532eec6ae47bf8ec20fc45a28b4f17e2) (q (ReplayFast.packedGroup 6 0xf7c6be8da104160f9c5c9433b80561f9c1e589e90b8636c20e6c7890fce275c61241b191420a9a0c4c02b0d1636f20c1c3d502fb4dc40fd417b88ee0f8205ac3c5252102162ca8b5880572e8495a80b5078200ac0be8085039a05ea0bec6530c9a146c5a78da90fd61f9c5f48c63289a05f42258d191bc6373415a8bed0d262fba0bec7e90fce3154629936b17c502d619d8da9001205f40278a0d00560cec004817d00aa0efc1da807f009e094c0d88b4f078206240c19359159a02d43c18a3d1aa1060e19d800902fa01541df83b500fe013c0c1417d8d1206240be8dd113d905f601581890cae19142579359075a1f9c3f2864d076a05f219dc1890fce1f943268645076a0eb407880ef02f9062669b8085969e01fc3f587e90fce0efc1da808503120cec6418697049e2ee219dcb4f0312021403f87eb0fd20efc1da86930d32093c5d942a58c260dfc99c41898cae193403f846b010a2d3c03f8bce82f314045684091942a0f5a042c08501221fa43f386530c9a2882048c091010a1f943f487370a4a1ce41648b4f1b5205e422584ad1b9a378c6968d1882f302146e0864d0ca6146432b807f08d61f9c1dd83b50582519c0c48c5481230eb41dd810705e2021404888571b522d3c1e4807f0cae19342358179089632b42568dcd1bc61c7c0fa946724f505e632686530a32041c322856102f238447108b1b18a2043c5fe41798e3e1c845ff4085a56a00ac94c8107054a2d040bc83ad07760bc46d48085079235bc19d8dd51a52388c15a8bfa86772d3c01587eb0fd20efc1d686891b7a09c4a24867b1b6a1fa43f5867b076a0efc03f824f167e1b8c9ad8b3517110a9695a802b02f20eb41dd810725320bc41078213000a02146d483c90fd61fa4329864d076a0b040bd852309ee1654152867907ce1b6c6ea8d291c4635e419d8de9056a143462646db82f20014329864d0a4613dc32b807f08d6024442b8b4f0fce0efc1da8689283e1e0c6de824f26821b6c56f8a3d185a358a36dc6530c9a148c0bc8b4f1b521fac2258a4d1bc61bfc37e8b66854b00ac107821104b24a646d48b4f00fe0a941f584770db61a3ca0f8dbd0e46012c21c88e1127e4cbc6da42a58cae194c9c5417b800a2a4a0bcc09110ae041c015807f0fd21f9c32b864d0c8a0eec1d6817902f61c145d08009054a4a643df82f10d1228a494784ed09de1c4c1f784af14960eec1da82c1075a0bc41df8d891682360c6c38d0b0e3e276a152c10710ae05e41524a579252247c9b34a3994ee042451c4a3394d6042c51942a58ca60eec0ab8da9079219141df83b5075a36c468a930f03ea0a942b082f11b861c7c3908aab14ae03e493d42a5875a0ed41dd83bf261e36c43f487e5054a1ce439b8dc114bb0b242928d2c94970844059846b0119276e15a8bda92872b1458e815f18151c165d089db02f205ec03f86570c9a11c4004809114960efc1da8253010a2cd432983bb020e055c3f3864d0c8a0ed45468ba715da291c184857d02162e7c2b0871d12861bec37e86ff0a3a0b045bc418384a6195c3268471169e36a432285cb03061c12525c7bf14520efc1da807f04a6195c3268471169e36a43f487e707760eb427683350e260b045068a3d1a962cd46828d5305622dd2514c7e70fca0ed41d683350f091efe07985c5031d05ee048817902f62e843df80550d1227b632b8645095e33ac5a78da913da28a23dfc3bf076a01fc12986570c9a11c45a78da9254e35443df8a3d8fd61f9c51e8a4b152e3032525c7eb0fce2c8434a8b1f02be2b1a51ecb8d151a057c57649db941a36a20c1cdb10b5235420bdc085149605ea0c0ca6515e2059c575417d866a172c3c2417b9b7a013c1df83ad04ea195c32284af00a202440bd8af519d606dc6a8417b9b52120467541798c9a0ed45d0817902f6060c9a0417b8fce1f9432683b50f0a06049a0417997421f9c3f281790f0a002432683b502fa4d020bcc64d076a2eb2048c107010a1f9c3f28645075a0764048817902f6276a0c3c0dd006d024651e8091020e19141d681d903ba0154042807f0fce195c329864d077611ac52f800901e6061c0ab8d290a360cec52e80f918a9297e32983bb020e055c32b864d00fe11ac04887e7149a29743f383bf07760ed41d68a5f1a0e2fa46318be71a2e0acc6924a5f8fce0eec1da80f7057a2f9a526c6530776041c0ab8b4f1b5201fc3f587e7077e0ed42258a0d1a32002c653813914be1a5c1278a4c947b02440838645075a07640ee8055169e02146d4807f0fce195c329864d077611ac564833b089628340c3800902ae34640058a3d0272329a048c09106aa4ad455140918fd21f9c1dd83b501224acc551c1070c8a0eb40ec87e70fca2e84551817902f61e12551c3c126d62d3c3f583bb076a0b1c553869315452e860428dca83131bfc5f141878fce1f940c481870f0902460838645075a0764048807f0cae193423885e902ba2d3c04283bf076a095c5d08799131221740d38da9008a0f246b7929097431fac1dd83b50df61bfc1638ba116fe1a645f24ba18d261a545ba40918bd206640838645075a07640ae8857010a01740d3885510ba23f44c487990df61bf437f81070c8a0eb40ec81dd00aa00ac1ec807f0cae19345e4846b01212d9e6198bec8123025c3f586530c9a0eec1da80910162) (ReplayFast.packedGroup 6 0x34a461384c71a6e1d7467c871d0e66306c9818c1f0ad6337a69bc65f0cee1ba460389510af62022694c659077a349633993308393193c1d987610f6a07a40f5886b162a1d8c55c8c2b06aa2c3c309837f03de288c3ee8659077a1ae437a8c270d7a0a34263833b03da29640f78a2303d22c3c0ef83bd075609c413a809703922fd41058b4900220c1468fc0d9100e205a0e4c10905f64bc40e44b1583d207ac3b4876507691d8e0f481eb0ec60eb61d68b1491cf012c19585ad13d21eec4734d1981e20014116820f007619fc18787049a2f0fc42928bea9a2b1fe42724bb199ca2ec2686c1e503c214bc0894d0b878e0fdc96e4d078faa1a243ec412b825618840ec4d058ada182431e4cf9862e1c3c3af4cf3808e0002676c1f3000133ae1758b5699cb0fb426583ee999f07c432e4cc786be0af2661ca1f0b0a04841d38156995b0014001935c994f140c1ea88c525ae31f2652c6270fa9320e07985c309f131f628184e498db15441f74c67906a21ca048c3c5012128ae93c8c09265d22ae1b8832f1156071a0c4c5950c9e191c63684df18fa172c63381ef03d207ac01f8189011600140c6831f1b2a35ac6c78c831a21062611d8a2b1b2a35ac0c48d10992f00140464c95848207e20c4c50305620622641c2b10a0627da63ec44303de07ac1d983bd007e1a1c21f8c7d1906093c04a4c8987660eac19b4c83990632fa0e6c7890399320e0208ce698ff0fc4109867e98fb07bc0f480bc98f707bc0f48c77893a02f2639c7890a1a0ae43844c6d98e6339c63683b3077a00fc6d685c31a9a010c65f8c770d0e093a63bc1ef03d207ac04a843b017931ce63680471a9a170c6d64c6d98da00fc0f483ab03d60ecc6d680f30f7e28a2637c2b1054d2a1e0f481ed01e22a1a636cda500963532635c74d0e29319e65f8c63808a3692630c7891361317e42393c098bb184c1bf81c698b70ee41d983bd07564c3262cc74d0cfd315e0848d3298ab0dbc1d147fb8ff60aa2629d29b25720f5407d81fa98a303e407b8182989f1e043eb4ba1899e2e825e3c313178d30fe1e287fc986716ac2734c3180aa072c63a80ef185b06342f8894c84ab10541f5425184a20ec412a4c25890a0fdc1f048a7851a131c3744567861215f40a488a701b1158e2b386410ac5303604e837b0391300e1868291041608da5ffc3090e8d2ff62d584e497e3161c2bf83ec97df152c1f74bed8a022fae27192df07a92fa609582f097cf0fbc36f86890fc91be637c93df26612f9614a8a2516b20faa5f1c0f3230d2f5e407801c979f14bc2714bc9907223225e3c30b041d2f16269942897870b941084bb9861e083a5d8c42507d92eb61c9862703b52e9e2f787b4974b0e343eb4ba387f250e25d0c293016603a258fc391163d2a9e30a8aa6973f1884a124b9d8f121c225c9cb9d0f312e362fd894c971317dc4a64b6d88060f4a5b3c3eb07de16042124b5f89b210925acc4d70ded2d5e136821088e7156c098446f88e6192c2374b4f83e207d487a4b418e721cfc2c1875e967f188c3eb4b35902a2322590c3f907a52c7e311943296370c640964af58272007a575c5a7152d2b7e2c79422959319dc11c4ac789ea50b427c4ac5845a0832553c581077d2a8e2408438952f10e4549d30909cd29ae1c5812b0c42077252fc50d07a929361f38736949707d46c74a3d8a5e4bca515c3b907660ef41d5930e94530cdc0c64a25899a1b5414a86f68de3135c3784a218c42075a50ac11707ca283642188d493db001493e881124e20f8c00f82070a4a04dc164813093d316b421c49db87924a524ebc1f305aa37fa470c04f01ba002c617808d06ca4d0245ec7332785215e2c1875c8c7718c431c863b0eca0dcca06484b81e2155427a431b863622f23f5c88b0489047e08f81568fd30c0c37f87468fcb187c3f247e7818202fc310812b071601540ec47e5871a1cd43ea478386ce1ad43da47238b220c740ad47058b22055a36dc6a70d9e1bd232dc6370de9195e005894c8ca7055c28f852301e215542f584f88c9b156c1f746458b221d7a31bc6890f6912b62f685f309ed08ae11582e3041d005600a93b287bf00549e743cf802a4d4a1e1c01527950f0600a93a08667005419943bf802a28921ddc01510950cfe00a9334867b005432d42c5802a0f0a161c33d074a0cfa015c2c5075e0b0a00ac02b0d1a00521dacc3916610eb60b08abe80ff01043fe401580fe00546dc433b97862f143b18bc0857f231c4ac41cd8e12139496d8958831307f469c84e4802b06246e581cd002a1e243b18bf116be1b8c34a87eb0fd21f9c6e08db50e261c5433c84fb05560fc46cc83c5079e35b200acdcb039a300c3f587e7076a0eb400a82bf0d7a18da15fc6b9002a51ac3f587e90fce0efc1d683c104e20cec5eb84770dc60eec15f43c18d7200541e0946a87771f943f487370d720efc1dd83b5075a09c46be833b16ae0f9c6d043c19b96073460187eb0fd21f9c3f283b5075a1ce41648337178630c44eb820b0dc619ec5b08dce86772db45c941cd8d72372c3f487e5077e0eec1da83ad066e4e443c4801528d64c3c39b873903ea0734515833b0a4a07d46e5802b1262197440188d325b60f0461f85c309ce36c21e0c2c90a4a00543f587e9077e0eec1da83ad0dc61af435d8db50cf619e410983f10406))) (q (ReplayFast.packedGroup 6 0x1a243a586f512e22b5c1468c9f068a093c54840d183d207ac53c837103de28044e986590f0e0d240688ad9061215f42cc87850bca197c160828504fe0a345488a9d15ae1b4c9f442c18afa0c243ef81eb0772077c1d98c9f12e21d2c37d86ff05822a922f2c3090afa16643ef81eb03de28040ef8659077a4cc456b828d193e0e8c54093b5131607ac32c87870f0a02b40f4864f0f221e6c2f2931512851e460f583bd0cb24cc456b898b12e207bc50084c70afa0c243ef89a303d229e40568a4b03be1a4c4a187910f3218f437e86ff037e06ec4988a5b028e20e496247918afa191c32c864f07561e445ff871d0fb21a2c23545998fbe07ac0f78a0103d229e4056864703be19641de83ab1c3616643ea886b0c262a6432f933115ae0a343719322953307a40f58a790c261f7c0f78a0103be2a6456b828d098e327c45d89710f221d2a54cc1e903d629e430987df03de28040ef8659077a1bd435c87c91326265c4cc8805193e1d2c13f8791153a202436a84bb159516663ef81eb03de280405681e903be196438e85990cbe1d244b28971131a327c142827f051a2a4454e8ad727d21b4c35c87c510d5166638e80ad1c361f7c0f581ef1402077c32c83bd2662385c56b828d0cc61a5464f8a85152225c43a387e90df6300455240d186921f7c3c381e903d629e41b881ef1402274c05686550772077c32c83bd01a21e144358e1b0b324cc43ae875f1c2e2b5c38e86fb0dc60a343e289911332260464f879906021784552870f159d16660568e1b03d607bc50081e90b322b5c349869512862a443c78cb700260044561867715091e3e0f786590c9e07b43c78677169600d23c7c1ef07660ef40f69389006d16660f581ef140207b46948671150a0b7601e8011196d034632383ab01a2341a0e4c6890fa903460f481eb14f2274c0f687310e5e2ab40998c56815b191c0f481eb075607b43b080ad0faa0724398872f0266034416e89d30b32057c5698aad021e34ca2ccc1e903da04cc5818b2b021a34ca16ec1e903da04cc32783b30ec21ed40f781df03d619641de8b0f144630ac55c8a59183e2fd43ef85e906aa043c2b8860d05f60ddc69f87891a861d349988c27051a131c45d40d18ec2191c1d587d50e3a1f5c32783b30f6a07a40ef81ed0b3216ac2d282dd064a0eb43ef80d102c2229458b8b0d0ae21e2e45c89090a7503463ef81e903da04cc0f781df03d629b44ff8aa9156e042417d83770ae214ec69f890d120e1e3c9b688b1103603440a442dd83d207ac3c541c9815a193c1d987610f6a07a40f581c905ba1e2e0b681670ece29fa16ec7610c8e0eac3ea871d0fae07bc0f58a3b05ba1e2c452816113fe131c25d8abb0da22aca3c5c3250afa0c2432783b30ec21ed41d687df0b4a16640f781df03d619641de833b1012197c4b793310e8e1e2c45d896d02c227fc1468aba92db07bc0f48a07051a2c4216ec64f07661d843da83ad064a191c1d587d70d721f5438e896d05b928ee0f481eb1626058455e43ad83d207ac1d6496d83de07ac452816106f627fc54d84c70da62aea452c1ef03d2281c26384bb16221b44584432583d207ac0f68a3502c2290216ec397072a0e642d2859903d2077c0f58659077a15f419d88090cbe25bc4a893310e8e1e243738b1102c22aea0e4c7610c8e0eac05687d70d721f5438e864f07661ed40f781e903be19641de81ed03924cc44528325161e288c6158a591852309c3ef8355061215f414684c705ba4e749b68c9f037a06e43c6ca5b0336051a192c1ef03d2077c192832913a6057c5978b3114161e3459648a583de077c0f581ed15722b6c56c8a0114762b5c19283290f1b1f7c184857d051a131c64f82dd92e2254c3a387890dcd07263b08647075602b43ea871d0fae193c1d987b503d207ac32f81c906560c94194878d05ba1cd656c815f165d0b764e9871d03de077c0f587e1061215f43a4896512da25c4452938f193e2edc19d8c1d02be184430681bb14022b2c56982dd04fe1b7439a8a98983b1ae40f781e91416229c13f8b2d0da62bda5dbc6b903de07a45db815f1416229c25d8b2d0da22c8a5dbc6b903de07ac50088a709762b5c3688aca8f1b193c1d987610f6a07a40f58a4315b61e346db4a4382be17a459849d383d207ac0f68a4302be28ea19dc7e1061215f460e874883931ae40f781e903be07ac0f68b0f144630ac55c8a5918521f7c2f483090afa1d244b6896f271e229c61386d11826184425d8808815b193c1d987610f6a07bc0f481df03d619641de81ed10d61f7458a8763161e288c6158ab914b2184c2f481c9015a0a14146828904fe2edc6138b4906764fa499886730cea1b546148c07182615f400984c5013e2464a17880703360352056c1eb1572193c1d987610f6a30ac2f4835503d22c3c309837f03da29640f78a230fba077c32c83bd1a6e0e8c64f899912e24c0c38e8d4b184e4cc432f80ad185219c460384c50af622ea056c1eb1572193c1d987610f6a30ac2f481e9161e184c0f68a5903de288c4e987dd1496077c38f857d183e20243a584c509761e2460380ad18260f9c6f94d4b83be327c4a981ed14b207bc51186550772131c45388bb0cbe15f43ae8c289a6f07a4587861306fe07b452c81ef14461f7432a83b903be0c1417d830906022d245fa8c2917c2) (q (ReplayFast.packedGroup 6 0x274263828d0fc626840b58607064a292c0ef857d06a6202440d889712a24eb413286e9181a198c0848dfe86a707ac1d9864f0bb62afc160c7750f69095e068816103d6080c32383ab04ad0a9610180d102c2191c0f583ab0db2095e3ec87d70e3a095c51d82a50bb61dd455f42a581a20c942be830903de07ac0b089ff098e0a343f182030c0e077c1d9864f077a22ec404896f0e8e1bec3db824f06a5095e32383ab0fb207bc0f5816113fe131c14687e30c0e0c941dc81e903be0ecc32783bd03da2b245678aa902662adc08482fb1a7e15c46a086e31a761d343db8d4327c60eb2101c1ef03d603440b089ff134205ac19280ad149607a41cb837f037a06e41bd837710d62a6c55486db15922aec51d84c70ace00443fe8a831102082c1018ac31b161f3456540d183d207ac0688b0f054a309c12b837f06f621ac36d8bc084af07ac0688ab903d22c3c32c83bd054a309c37a834d18720d542f486b903da296412b8c290afa0c2416081ef144602b40ef863710d6184c3e489971332202464f84bb04fe304c36a8bc08c6f19641de86f503de288c0f48b0f03be1b6c3688bc1182609fc30884bb11750d361d9864f0c6d0a960f680d114b2095c614857d06120b040f58ab903de288c0f48b0f03be0ecc32783bd038230e43da82a5037e0d441278b8e854b07a458781eb06fe1dd443541bf837e131c14688bb074606740d08a81276a296c0db8146837f0a340df41c1851a15f41848355054a06fe0e081bf03760e8c54093b50f190a961aa85e9098e0a342be8309117618f40de81b9273a296c0cd817e84af0b0406881ed14b207ac55c81ef144607a458780ad0caa0ee40ef83b30c9e0d3412b830505f60c045a48bf517c234a45648c2710d6131c30986390f6e1d6c18d8c390e3a301c2f4857b054918e60f68a5903d62ae40f48b0f03be1bec387870d183630e42f1857717250b0606881e9161e02b40f587dd0fbe326c43587751871095e0688969069a0b040f68a5903d62ae40f78a2303d22c3c05686550772077c1d9864f077a0e8c4598a81276a2a744c08c0715b22d24008884d183618e43db875f187219c42f488dd184e131c34a80db171e017412b4ad981a225a41a682c103de288c0568d2915b2131c613496983d22c3c0f5837f06ee21ac5648bf4869b07ac0688ab903d22c3c1d9864f069a0d545f0896918712b660f68a5903d62ae40f78a2303d22c3c32a81df074622cc9da8981153a301c18d86391836178c2bb80f9117606ec0a34a9da76a2a042bd8a988c731bec3858c390bd21e62160c1ef14460a241468b491a52309a068c0ad03de07a40ef81eb13a603440af834714160b0431586390c6215dc2b8857b0afa2ca45958b19165e2804567886b120a2b4c64f8289051a2b9454e8b2c95a719540f4830506022b9457f870f0635241632a83b903d226644c587c70e3a1d6c37d870b12092b3e32383ab0e5e341a500c1e903d60db41b98b030cb72b2443542c183d203440af81ef14160d1c4e980ad0772077c0f583b305822b940088289060a196c4358acf165a1f8c263879106da2c0c5648b2f0cc628049dd80db01ee20a457f88050e961bec1634a0183d207ac1d983bd00ba01ac12b81808f230c14144801107461e445408a00959f07bc0f48a0b03be19641de86f50da21b6c59180c115ee12ec592836f191e347a32dc9d3060a07bc0f4815f14160a24008834703be19641de87dd06e61e4464f83a30336266454080db0c5a131c3e48b2d0d721bd2160c1e901a2057c0f78a0b13a602b40ef81eb0766193c32d82c1072a0bec184830116062cbc57f8d29165a131c564886b0f861c743998b2b0c161f1c4cb8809148625a638687b68f8707a40f5815f159221ac0f78a0b098e0d1c32a83b903be25a43ae93c314862cc43c2865f0df638943cc898713124e3c40487c3114d2b2632383ab0e62341a160c0d102be07a405681eb05820dbc1b6837315ee2c0c435820b15862b24565c3b907560bba564c7cd1b8d2b0e1de83ab04e11b6e32c83bd0da61bd2160c0d102be07bc0f48a0b03d619641de82c1050a09fc146818115ee1b6c59649058f322cc2160c0d102be07a41608aff13a607bc50581df0cb60d1c9e0884707462a0454c8b19153a2cb442e8c9f120a262c4d6816314960ecc3278ac30f6e1bec3888b290bc62b22160c1df01a2057c32d83472782211c4e980f70582052a564c0f905164e4c2894ac381a2057c05681e903d60ecc1de8a4316622374556c695049e060254ec659077a19d49984a9980261314548c14b1403066c06d465b83d21f8c3f08b2d1a522cba160c1e901a2057c1d986590c9e0ef416087e30fbe2cb432d8b30858303440f4815f135a292c4e981ef1416058c00088c9002603dc1a380ad03be07ac32c864f07462174145894305820f4498a8de68583196432785e30352017423a40d193a60ee40f781e903be07ac1d9864f077a29e4500837101a22b6c3db82c10e1a1c2c5528acf06860c0407d857719221e445428d2915ae0a349e088470296003c0098ac915851e46008828918be052a2f2c00f08450b060f583bd0cb2034456d89d315b20c242be82c126622b5c32783b30f6a1a242cccdbb1b661b8c6db42c183d62b643f0864f07661ed43db86fb03d229e41b881ef1402077c32c83bd0cbe) (ReplayFast.packedGroup 6 0xeb43b185db0f2a25fc4c3898d271e1f1c3e4871d0d721d7432f8cbd157619cc33887b715050d2605686850df603443488655077207bc0f481eb03da059c0b689fd145e1e3443587690c0a0dcc3ff8a7f06921e5c4bf8987131a4e3c3e387c90e3a1ae43ae865f197a29ec33986710f6e298a3ffc1e903da07ac517870b0e1a29d453480fb1a4d1fa60f481eb15ae057c596479983d207ac068864707561f54435865507721d744e980ad03de07b437686730ce200f43f487990022005c51347e983d207ac542815f15c91e4e3c987e8833f004418280db033e327a3f4c65507721d740f78a2303da296405686ed0ce619c45a487b7807a00443ccccb7196a1eec65747938cb20ef43a6878f8d061bda3c6c64707561a0c3eb473581a21cd461443b581a207a40f583b48ecf0dcc3e3476582be2a9239ac1e903d61cd2388c0d103d207ac5fa8b0102c22aa236dc2b30ffe138a362c47713b518ee2a884f88c730a3437346378afa4cca2cfc7bb0e59166648788548a23004c5c5434f8bb61d9c2d842dd8e9a19e2160c74d0cf50a9649f86c484a72a4c21b4203861215f49a641c983921d9c3b28b3283932b8458740d183d207ac0c88d4c815b07a40f581911a9a19541dc81ef03d2077c0f583b30c9e07b405680d1040605b40b38a2f13fa0a9453d87e3051a131c16e82530d720724435868906e61ed43e48a7f132226544c685db069226049c7881b0f321ba42be86fb0cbe1d7c53e41c984a61ae416e81eb01a2080c0b681ef03d2059c4fe82a514f6131c3f181df0766193c1a681c9114e254440485db058229fa0e4c0d1040605b40b3834d04a60b740f581ef03d227f41528a7b098e1f8c05686550772077c1d9864f0cbe072438e87cd0f6a386c53f85db06921a5445b88b90302260440287990df61d7c53e86630fd2298c6008a688393191c1d581c884a707ac068820302da07a40b382a514f602b41d986590c9e094c3db8a7f069e21ac3c28e1b1c3e1a4c35d8a7114e610f4235434f83d60344101816d03d2059c32783b30f6e29fc1a485db05ba07bc4fe82a514f6131c3f180ad03be0ef41a688b713022ab43cd434d83d607a40f68a2f0ae215f453b8acf14f9094e16e81eb01a2080c0b681ef03d2059c4fe82a514f6131c14687e303da28bc05681df0df6094c53f85db06921e644c488090aee15c42be8a7514ee29f43878acf14d221ac180863a84a71bec16e81eb01a2080c0b681ef03d2059c4fe82a514f6131c3f181ed145e077c129870d0e2229f453a83090afa175c45c88050e96197c2cc42538c9e0ecc3da82dd03d60344101816d03de07a40b389fd054a29ec14687e303da28bc05681df0cb20ef41d58a6906860c041a6886b06e61a341d18c9f150226643e486bd14ce09d404b8a5b00ba11c41298a7100de06021a6c64f07660b0216ec0d1040605b40f581e902ce191c1d586010c0a168c2cf860314ee21ac539834f040603440b6816703d207ac302886b0c061b5c53942a581a2080c0b3816d03d207ac32c83bd0dea0a94302860310d61b4453942a581a2080c0b681670a220b740f481eb0cb20ef437a834d14fe0d242ed87df03de27f40f68a2f015a19541dc81df101226243cc86fb054a29bc009863714fa34a43ad803d196e1f343c246378df607a40f586550c9e1bf42918a74854b1bec0f481eb0cb20ef437a834d14fe0ee41d982a514fa1bfc2b3c2c714d114460f481ed03d628bc2bd857d14de0a9453e42dd840607a4068816d02ce07ac32c83bd0dea0d3453f83490fbe1ae40f789fd03da28bc05681df0c5a12ec2628a7314de0b7436a82a510d6299c53e837304fe0c24991420383d2080c06881eb14da05944d4837b94964a421bbd36d273a2a421a9c1e907ce126c58286611bf90d3e3ec87d70d1a191c32c84ab0aa237e216ec659077a1b4437a42a58cb20ef4338933084af0ee41d982c68407034419281ef03d2077c0f583b30c9e058430389ff04ae21ac3ee82a51576131c10187b50f6e1bec34682dd14761c2c3868ab51542175c2bb80fb116e346c48085a90a210b760f580d102c20a9455d860703d2095c43587dd0c9e0ecc10187b70df61ed43468325061215f41a782dd0b310d3e0f781eb13fe2aec26381df0cb2193c32f874b12de20242ec846b1561080e16e81ef03d603440b089ff054a2aec263828d03d2095c43587dd0406181c19280ad03be0eb43c285db1c36387c34a86930dc62a2c5588e17069e28ec184857d117620243c9896f0e950d3e0f781eb13fe1e3c65b801300222abc33b8a8285bb07bc0f580d102c227fc1528abb098e0a340f4825710d61f741018607064a02b432a83b903be0ecc32786b90f9226544cb938f0dd2197c34487b5075a176c404857d14761d7c37d89911302265c0ef81eb0bb61e64404834f0aee2a843878ab4854b07a40f5825710d61f7410181ef01a205844ff8607064a02b432c83bd03da1bd499886b90cbe0d343e483ad0f0a264c4cb89990bb6386c40282a5147634a433882dd15050a960f781eb13fe077c184857d0e9620243c984bb193e2acc13f86d51535095e0f580d102c219641de825715761b2c37a4257840607ac0688161064a02b432381e9075607b4152825706a628ec5648acf155204cc0848d490f9a341a1a9c6b903de07ac0b089ff1536))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c32f80ad0d22067c18d81c3149607bc0f481df03d60c944ff89a114da2aec557816b0c0e1f8c2638cbd0af6004c4a888af1012102c2ec85d725c5070e1dc865501a61e5c3af865f01a202b43488a4b03de07a40ef81eb03da05bc0b689fd133e28bc53d8a6f0fc6131c65e857b002625449c788af0816000446481c1123217649e341c181a603440f481eb0c0a18044358acf14ed06fe0f481eb147605b453e41a181a619541dc87970eb5067e0698655077207ac0cf8abd0f2e244a0cfc0d301a219541dc81e903d605b453e8349122506762be83091909034e0f580d3157203440f48a79149605a44d187fd03d6034c4d18a4b0cb9035e36b87d681a703440568691149607bc0f4819f13a6057c50589ad034206fc0ce839506520dbc50087350afa035c1da8a4311ba26144c3898b108e201c0e0814b06ee05240cd84bb0fea034a0e0c0d1033e057c0f481ef1416274c0d081bf033a0e5405686910652035c52183b511ba262454e8b19130e4e3c1b78af706da2c0c007801115ca300c32f8675197a1fa206bc0d1033e274c0af81a1037e067450087350afa07a40f5837310d60dbc57b836d160607bc5058347015a1a4432381df0cb207043f484c70386060435a8b1d00da179c1238951150223bc40480d708b611fc04b842716461b74257424783de07a450584c7077a0eac37586390cc61ae457281c9841609c20e1c4c700d60914448888b1502252c06d86eb001e004432f8c0315c907060f481ef141607ac35786b1163a02540368cbe837f07bc0f480d1033e057c50580ad03d61f8c3ef87e916621abc3588b1d012a01b464641a183de07a4068819f02be282c05681eb050a0a340c086a70fd106760f480d1033e057c1a389d303be07ac1d9864f033a18ac31885710aee15f42bd8b2b16521cd458c8acf15a621ac64f89050ec22c5438587b2833b07a4068819f02be274c056869103d6067417d830906022c0c39a8aff159221ac0d083b514861e1458a88dd131225fc4c681bf0c162cac39987990f861fa20dfc1ef03d203440cf815f1416077c40484c70f8e1fa438e8798834302b41d9864f0e1a095a0cec1ef03d203440cf815f14160d1c4e980ad0d2219540ef81eb0cb2205c64f88b30746223c476938f13164bfc9da8a9d163206fc3c881a1038222ec52185e7033a250c0a586af001e1fa4212865f11d50706068819f02be07a45728b1903de282c1a380ad0d2219641de862903821b9c3f486750dee070c1da879b03921b443698b251645070e0f781e901a2067c0af8a0b068e274c056869103d61ac43578181163a01ac12381c318a211720e0c09703d203440cf815f015a191c32c86b9090e2c8c34384ae8343077c0cf8347116606fc64f898b102e4e3c40381ef03d203440af8a0b015a1a4432381eb0756068406b862900d601b40c089430d6a1acc1da87e90f3618e43b081c90d721f5a0dfc1ef03d203440cf815f14160d1c056869103d6130426389430fd21acc0c0806b0fd5067e06880ad03de07a40ef81eb0cb20ef40f68b0f14b2288c48081c1033e122c39a87e10afa1a143c6886b06fe06fc61385e90cbe1e3a0d0c8171176201c0d080d68dfb1a143eb45e98fc21a4449d874b185625c43588c9f050a2e3a245c19f038224040f78a2303da296406880ad0d2219541dc81df12d2122c64c875f0cbe23ac61389130ce22d2401e80111961122e0688969033e070448081ef144607b452c81e9161e02b434881df03d61a143c6886b0fba122c613828d037e327c31885771316306c3ce870b1855122e0f481eb01a202b4342878d0f2621aa0cfc1c1120207bc51181ed14b207a458780d1015a1a440ef81eb073e0bec18483010e221cd45f08ac910d6184c0cf870d0e1e0ed460d85e90aee03e43ce848b131201ac0368809171e250c26386b3184d067e0f68a5906121cd41828b49073a02b432a83b90766193c4898685184e1ecc0cf83b4838302b41d9864f0df6070461582578d0a1eca0e0c1c104ae1cd20e0c6fb03de288c0e08b8f050a067c61387df120207b452c80d10caa0ee40ef875f12d2244c3388b49180e0c1454e83a284af1bec32a864f0dfa148c60d41c18df607bc511865507720ecc12b83b512d60a241468b49184e244c39a86ff038125ae12b83b50bd207bc51181e9161e02b434886470cb2067c61386b318161304036896b100e23b406b845b012e027404f84271782304c36a84ae92d707bc51180ad04ae0ed40cf8c270d66302c03681ed14b20ee41d9885b1aca07061638be0833f17a43ef890103de288c0f68a5903d22c3c06880ad0d2219541dc81df03d6070426387350ebe25a432f8cbd12a2254c9c78a81193e067c17d8b490e220c6c5648c0710d615ec309891884af24040f78a2303da296405686b10d6a309c605806d0bce25ac42d81a904ae03dc5f0496b83de288c263828d015a1a443238659100e23b49c78a5b08b61b9c04b8481084e1ae42578c1292030d441aa8c2b171e1aac05648eb851a131c54f4897898e25ac65e47ff898201b445b88eb08b51ede0f480d1015a1a141a4879702c20c943858b0b01f21eda3cbc0d106920c9405686850df61a440f481eb0f1a21ac3cb870b0e1a2ad455080fb0f6f349c2d686871a351e5e0f481eb14da0dfc30381ef13fe0c9432a83b903da) (q (ReplayFast.packedGroup 6 0x2d4a069c57d01a508ce11a83b704650e6e02b8c76823f0c3c08f4397809627a2095c38b02550e562c48cf886ff015c63d437d8726329218dc58d06350dee18e864486ef160c45e4353863a1c121a8c5f90f050d362fe8a2c869314049f0852d24ed0d1e20183d48653002401b80ef064b0c640ab42c78a36194423a42b78bea1ed213bc5d30c7e1742137c5051775095e29a83e28447302443e41c385d608420e0c5790cc21d220dfc2810dd106f635f86e883430a441c4820b04dd067e1db83b10579050e30c87d681a70c243a440d180de0912056c0d101a602b40b3816d02de07a40f5899f06f502b60a187e101a60344056869103de07a40ef81eb064a15f4184819f0df61a140d081610bba281c3c6886b0c0a06f400984c5038606fc404839b050a26243ce81810d620eb20dec0d303d207ac06880ad033e1a140d081610f1a21ac30281ef140e177437d8143064a15f43f0869103be06f422484c100da1ffc40485ad1312336c3ca80950d560eb20dec0d301a206840b081e903d602b4342878d10d618142ee8143064a0c242be87e10d222c1c0de86a5037f07a40f78a0703be2c444b684c7037d06f60f48b0503de281c2be87e10caa1964007801115c6070421241a181a603440f481eb034229b20cfc1eb01a603440cf8161034326840b5837a833f07a40d08ae303de281c0a180d301a202b40cf84c1098e2c1c3528b10833f0c940f481ef140e004414481eb14da1774184857d0fc21a440ef83b30c9e0ddc4c5863d0b4a067a0d0c1e903de281c06880ad03d619641de81a112da0a1413f818115e61acc58384c104ae06f436986f68343034c0f481eb14da17740f78a070286034419283090afa1f84056869103be0684435860503862c140e0822304ae130426384bb160e2c4458486b30d5e28940c083ad15e60d443cd837d2815095e06880d303d207ac43582230c0a29b42ee8143064a15f43f080ad0d22077c1d9864f101226240cf42238766193c3b087b30ec507060f481ef140e077c32f86750381070e00984c5037f0ddc31e41a181a607a40f58a6d0bba07bc503814301a20c94184857d0fc202b434881df034206fc32f81bd0383225c58841bd8c8e0eac0de41bf83d207ac53681ef140e19540ef8659077a070458886f7037e1ae445286d31612206c31e8af311fa4e749b683770142123454c800f07b2108c58241c18772077c1de84c70c7a0ddc0078238834307a406880d3064a050c05686910c8e0eac31685a30c0618045848b0d034206fc58886fd03d207ac53681ef140e0c242be86550cb21ae41a9863912a2254c54e83770bca2c120dfc659077a1b4437b41a183d218b434886470756197c0d086eb162206f637686fc834307a42d281eb14da177434883b30c9e252c4c0819f91ba095c1d6414381a6034405686910caa0ee40f781e903be07ac0f6814302c217740b38a0714822c4c0d081bd06361d7c4898b050cbe067c588896d0af61f8c65e8951153a202417d86050cb61c420dec1a101a603440a1816103d2059c58985dd015a1a440f58659077a1bec342878d0f6e21ac1d686050ec60d543ce897f131a06f41cb896d0f9219cc35c86f6837b1bec0a180d101a6059c0b081e916261edc1d683550bba02b4348879d130e4e3c4bf898d03d61a143c6886b0ec618140d081ef140e19541dc81bd072a1f1c38e875d0cbe19cc0cf86eb162106f637d814301a2034c0b3816103d22c4c3db83ad06aa177405686910f3a262c0f586850f1a21ac3ee81a103be327c0de83790e2106f63ee81e903be0ef41d58c9f06fa2bcc105868304e1068606980d1028605840f48167162607b452081ef140e1774056869103d62b8c00881a10df61a143c687b710d60eb43b183550f3a2614423884d16161c3c57d80f71a4d068606880d30286059c0f681e902c229040f78a0700220a2458980ad0caa0ee40f5875f033e068406d806b00da06043568b06834307a40f78a070caa07b452080110c9e20a4423884d0a462c2a0cfc4c7098a2c443388b048287034c06880ad0d2219541dc81ef03d606fc3cb81a10ebe067c0e0832513fe050c0de84c7098a2aec3388aae837b07bc0f589ff1506004414481c301b1050e0f781eb13fe2a0c0088289060a07a453683b90caa1d7c32f869103be0ecc04b81b7013e06f4559827715761f8c65e88eb12a2254c9da88890286088c15b82c7154109de32381ef0cb207b433886ed007a12c465082218ab60fb20e1c1ef03d627fc5418011051207a45368607077219543af865f03be193c0f68a81273a25443758abb0ce200f45578c8b0af618f42eb8523156907061dc865501a61e5c3af865f03421c7406880ad03de07a40f583b303da05b44fe8a2f0382298c18282890022070c53d86710dda00f45378caf196215ec2628329110e088c110827701b220a4423814b0572159a13bc1ff03d207ac1de83ab012e097c13b8a66865307ac0f781e913fa13140f68a2f0af6191c32c8a81115e0364204809707b212142588a72838707a40f681eb01a2034c0b68a2f03de27f40088289060a267c0b780ad0d22292c0ef87e3098e32f44a4895112a62634540888901b6088c97692a3106a207c0e1834d10d6091e3b4876683874ed41828809029617642eb92c503ee01d20cfc0d101a606fc1dc86550f2e) (ReplayFast.packedGroup 6 0x21d444f81fb24fe0a8a657c52f12e52b960ae8ae4977b07d42818bbc994b140c2fe4ca18a0217f264dc6090f1532660f181e501fd324606993b70291323e0878174991b3fcc0788f7e99170fdc52c4c859ff603c47c14c7ba38e03cc8534c77a27a03c48144c73900a034a0b1c10502c60a9a633d2db112130066008f8c98bf0f1c9418a5898af23a4a0a4c51878e50d2549ca932589313693f8b28987304dc0c3417b82f64a82615c5010a1a3f02614c2d522a1309e1588fbe983f011c7584c1d8482412260dd05701de42d2609c24128b9303631281d8981711dc9e9487995f2086c43c92b91651301e021909c980b49a416a9152980303cc7e0407588aa090403a4bff85724862582cb050e7d2fee2808bce97eb40f4077909a97c311549724bdf808600023fcc1f5078e1fe25eec83111312bf62818afc97b7140c7e14bd98a06140474e4bc985623a725e0c505179d2ede1598890976b11549de4b9385660ac47e44b8b80861ff25b5d15704823aea5a9c52116974b0457c4b3382ea214c44f4b31913e0a9a50ac53505b22852597c219165b49bc5944a8b89f62a2a595c87716511c4628682b90e212ca615881fa964b0b54591c219163b49bc0fd4b1b86160af258cc04725212c5657c8f8e96271d043374b1182ce0412587c3c718092c3610d81fa96170ac44484af984362be2584c211061a0832583c29b15b52c163dc86c896074bd444d4aff81ba00d2045c0dd01152bf6280900295f703bc7c64af985aa081a57bc59518c92bce171821095cb041c98d4ae38226045c17d814a959314bc5648a5895c304dc0814adb841a084418682388db7140436d4ad98806087c17a4a7d8cba49e49ca88c7124a4ae453e83d2940f281c34f4ad791ee3194990816982d2045a569c2d927512b3e175820e95970cac9564ac9a5d2139a561c22d280d2afe6338102957b22844be4abb88461fa2531cd7314c60f4a55cc3f914bd2ad62808f7a9567140c1ea4ab187f214045334aaf87f2140c5334a9d81ba001454e4aad87f20f82554c3fd1bda29ea552c5a900963452550c3a507522a7e12785fa953b061c192c32500712a6e31f864b09552a6615c850d02062a4e5e483d69523295401a48c396d6230a545c3f90f3529fe1fc8219027229fc5904a858b562eea541c5031503087c09c8403068e29fe59a801e94e7001c5394a7d976a1a7a53dc3fd043e2bd253cc52f07c929de28085031fe129d628085031f9129ce06e92a1017a29be1c781d88ff31fe45e74a69a7ba230a533c3d526f22962531c6970cd9296629783e294ab054c0ab858f007129462bf851a949f18fc324855e8bf7022c04785fb2681292e234833c9487185ca164a4180963c4251fc8c725b628ee9eb83d4945b13242354a279e6214047964a25800a105401d435f86be093a0c1c403043e060a15fc2bf18e5288e27b84f9141715fc2914a07924a21c2500c3f7078a2ef24ffd2d309c527de1fc8182925b0f1449649ef81ce023a4f4c8d507c5274e1d483b7044e51524d6c00b045a039c20b80388cb7118432d49a389322fba4d0c2111c1608324cfc22d041d262e207803692ff0e044bf4989874a0ec41d782f10472083a4c3c7651e2126163a181848ecb26143b28a6902ce2bfa3b2c16d0ec926165508be102c22bea209c41307d926061708b1b041d25fe1c1821092eb49a44b8c10d020525b631f86410a4525ae32586510a4525a6114820e92ab23241ea495397b62be40858a4e92972f7c57d810b14a124ee49d8afd021229524a1c30f02ad24ee087810d147d0d960468365011d241627a890509f1244e1c882748e0b1c1477c82b11ea924162f58522920310ec27848fd8a7e10441f648fb83f623be5ee8872849717bc3d742498496092416248eb8f721ce246ec8c9117b21dc450888e914b0acc44748978b5210da448c875113e223e44781fa8db70acc27186db11ea4ae494d81fd0d320f5a447c213280e49a2444cb4f110f0f1445f8d7690fb08b401d486b878a07c4025929090531cdc5d2873a903f0fe41ea479787e21e5c1f647ff878a19742fe88c717b11fae29685fc885b197449888c712ea0f5c2168cd68a8f10442a383ec8fd321d40fd47c3889610c23dbc04b00011ece0788eea8f3b150c27a479ba8760f523ccc3f907aa4de41f147978a4a17f23cac6e724d11e4e20a83ec8f2323a421b478f87ae10b427245218566312228fc5210c92147a3c6c21b0f070acc0fd4767889602423b1c2d50c591cd6159871183e20f1495e8931012224bc43b87090d3207f2387c2c905451c361d689308e0b0ae477846ff84b202da37ec5a717751b9e164873a8da30aa43b986b585921ace3dc873e8d630fe4355c21903051a9e36e873e8d4b14bc331c32b0b56319232dc4630679194e2e680ac8c8b0acc31cc32b0b5627da31bc1e50c6d18b60fa8bfa830b07d40c245fd879649ea2f4c3c5272517960258d468ba71f8c44b419d83ca0672101c1e5040517460fa88fa8b4b0e0417845a3809237822b3c1f1256d12c62c58652891b179c4f743cf80a20f3a041c1e50105122e3028954858f17cc16340d1850a034219dc1e50675121e25b8d0488ff07d4679445d83e24af222dc3c52545108e0f887fc82ff1f840bf43b5878a31320dec28103790eb61e38cec830f002c0c34235878e))) (q (ReplayFast.packedGroup 6 0x1a347e652c18ffe17947df52ad8ffe1794941d2b51f8d36166c288f2a4ff14c416b81f1259624c432e92bd0c5a4a44421880325b62584157934525f6139c396860701461da44554d858c5a061427d8d848fff19ac1ee81f1078a1ffc345868d15f63f3493f8fc68fff1ffc7df4de189f64a0a3ffc66b07ba07c41e28de1255a166c3ff865d09c236840248afb03e224c4450884305b24fe43168117055e22aa95bc3d519e62322956c5a71bc119ae7e592ad0ffe0f7495b85e502ba137c34885011f7e40a43358fc31f921a3434592a70c9a03d2335cfc903e2086c33552b787ba1ffc0f883c509f62bec53a82d5125218b493882ab15f23ff47e1526da4da1ed2495c78712554ad63458fbea56716ac1958897808e06dc44b92eca55b4ab47d58fbf25661ffe1ee81f10ffd4ace3458fc70d1a0f74348800709f629d49598fc3254e3ff43a6871306c61ed45d3926ca56713ec0f883c50dc64e543358931127222f415581f726e61c62956cfab07ba1d9c95b8de10b4e4acc956859507ba1a4453a92c11f8632bc94c874d256a0f9c3118736a583112c0f883c519de24c433581f711794ade22583dd03e20f141f583f126d14ad627d8a751f9a3f0c3a6840d0e261dec3cf80ad06794ace7e392ad8d123f326f0c44b1bc211dc21888df11ca4a6c96b83d327aa139a6f0c3eb07de0fc42928de0a54f4a643a683e71a83350439b52998e9a0b7433f829d26ed4a563a687170e260d8c15e5293a85219ea947c53105b207d495e8b61107e4b5c9a2816d09cd4a0e3a087169b0b1d046c25281907e045a70ec5ab1c3949fe29882d924f74af493bc9610b3d49be108820f093a36cc13483eb03b21f5c1cd8739006219dc93743dd87ba35b47d14bd58a022f5293ac74d0e7149be00383eb16ce192c32184d1088e1a342e6526d8bf2111a933c64b0c8613442e68446a4330124792513da10603bc80f50d186560aa283cd0a901de412a814c68b1f8d406ea2284469ffb1d3438b4ffb89be32d27f9c1390556040a526c6cd0dae0b743a68a4c966b2cd457a4d919b66001400384131b213e3e3a687368f2f140c0f987969a2b105468a8a24825304a41074f858e2e1c543cf851a9f07103437a4f7f83e636a26c1c65b067a16e422343dd87ba43f268ac3530cfd3316225804b19890f7687a8d830d1a0f141ee8d149eab0ad45ce4f2d85aa2d7277cc38d05d934fe39d87371a7e0fba6c1c3c5169e4e5494d8d829d63428c077904497cf012479e4857894e09b45f38b56862f1c64389831710ad3a760f98b189d17012c05a41338266070c706864d0c4a50921eecb4f078a15441f683ef07e2110c1ee84f09c4b1a248de4e238896012c99f4e1f8f0e387a68acb4f126222840799107210638849fc8d149c430cac8844e1f85561c6270ec32b12ed360e07990fb2106112c0258d829c370b549494e179efa03c47f74e11856a44c2707c3c51549383632681330172070a705c8771bb936d60f8821b1b6901d60cd80749c132d3c6794dff81e641126fec3910dba2cfa6fccdf901de03c486b4df9a03603cc83c45e588961792170c2e112d137ce1538ded820a059c5dd4de9a38a03c48234de7a2a603c48194de5a08603c48db4a7d878a11541208a7c9bc73ff40788f8482670bac2ad81330441378627392df07a5377e18f82a88267083c56f81329bbb140c51d4ddb878a07cc9714be1878a2f826ebc2d524cd02a612f80a88ff70b543fd4dd5856a18b2525c50d1fdd119e2338a4a95270ae4286844d1525364606e8a9d011a103c6c84d8b9b164342452c877114222926e7c50d1b9b04e40814dcb809646126e1c40315e9370602591be9b7b012c8dd4dbb867a0f0428b84f09b43112c6d04c4d878a31326dcc1f10ffa2c2a6dad281188112562528495067936ce2ab8db1894a0fba6a3c1f11a8d36a6225804b2799368646392a5198b33141e94c4d856231326ccc9271f712cce59982a88f1f231c96d878e9b2306b419e4d4b9a962c2a194c3290071362e02590a694d329a41eb4d898356024a6c3cd631f89360e1e98d2116c535f60f880b49af32d3c00044a389460fba6b7c0431d1535b65a78d629acb0f1422a804125c5358e1e28d4b0cb90f461f8844907a1253e240894e9ac303740464b07878a4b8a3f3cc81094e09b45ab8d2f1ac22c1c3f34d619902129c1368b571a5e1f9c01883ea9abb05d408782a8912f21440ba45e5912e179446f83f1273125d668483d7119220e4450897497ab14c416c8bd5168d354e96d8962882715142094d51836e4c7c2724a3b91fe232451d4d4b8a0628fa6a4c50303ea1e5e1e28797177923ce29885fc8e370b54968466b89f60f149ca893912364ae43718a570cd607ec1e6874105561c6c34d448991e612226a3c3c51631350e19591b48e371e1c38d4d418e7634fe1c68b3e9a770b642cf4caf882215141f64b45969e2d1244bc04b112d308e6118cae9a6f14142724d2986221d7a693d39d0c79306e60d80f301e2404a68fcfd501e23de20bcc52f02f110be297842e9a2b43f4078901e9a0b446c0789022885f0f1c32e88d325b629e4273842f252133e607790a6989b07d4498862d10ee3132676cf7701e23f0266dcf7b01e23f9266bd04301de428257dcafb1eed32f681f80ef213932de81f80f1233132d60ae80f49963) (q (ReplayFast.packedGroup 6 0x44220b2d2d925ca2d3c8c983c50cba2c3c7a492bd25ae20d43868b8b1da23f342818bbd18fa0fc41fc81651cce30e408052ef809616a42e847ff8ffe0a9a974c70d05aa4af45b0883f02d14b9696c92dd996a46d296cd2dd0b562d3c96c8fb8a5bf30a47d552dd8b560cac96e8b4f078a2eec95e84fb1c3d2f7e1e28bdea5bb16ac5a786530b563f2496cc503177524ae49592d38e9a1c4a70fd2a912f20a9c70f8770a58f1a1c34586f4a58332d47de52b78a5e169c23d92f2a51f11ec4a04cb589be32d2940c7bb0ed52afe2988abe984316a4610526fa5a23c4280dc0451d5d383e343918a9be70a6c0754d898c3e1f4269fc74d1a7d2afe16d8abe9a931a2c8c24d158b5223fc47493db184132d600087739ada3ee208ec6ed0cf9023e55e877280033524047800103fe04748bb8107196a43f41588d8924d2226c93882070426086468a8e5a823b352465a8001011e473482282d721fa0ac4934889925722ca410982190436396c08e91c49a9300046a491529b53084ca0e4d49996a313400090fc97170f145c54cb5800235240838cb51801352667680019a9200026a9c3930fb1000600083c51b52354c9478da91f46354c00083c524fd37b60fa83c50d8927fe298850113fe4d1a0b6c53105b207d497685d1107e4aa408b816d27f119ae16c81f525222d840b78b4c8003023c6f68e0f020e0004874866b1ab9000628183dd078a352c880910705b214c427188f70d0a2574884859f220637cc3458f15000243ea707cfab1bda023c0fa83dd078a383c7e38fcb1f8a0b64298868524f63f327bfc6e10d8d361629882d903ea3612707c3dd078a3f146f986850d163f347df8ef1000301240004df38fce1bb442b4ded9a9236a208ec11d0f25379655290fa9b5336a41ee86871f8936a657d81f5078a1b147df4d918a02229451d4173a63a05ca6afc2d725a1354e0478fca99f3140c7df4b1399f2412255fc5a70b3e354c2734a258272045208ec11d14491b1632e92db0d8925ce2e580ac8d8b25cc2d4804b0d891d8e15888bc811f2c4c55f808f078a357c87e82b10ec6454a6c4d15310f247126afcb13011e07d41e290fd0562406a41ec83d24d13576158926911423772633d2db18f92f665ee926896273524047cabf020e32d40478c00902b06dc0ba47fb8a0207d470747db83ea1fea22dc32b23c1062e0fa83c508b64bb42e8884f25523572000c5a703ea00042e888e91abd023e0478abf020e03d408381f5078a36a434286871f9a38d46888fbf0cba169c95292db0316139c22685251d220fbc3ed84771de2012421c47db9b66104c2338d90868f0aac5898716811f3e8c55f83c5011e31147d5408f957e3e8c6d486871bca023c657810701ea08ac7df8d110b4e1f6c02280491d223bc46d984671b124ab453a8b9318cd023e1e28fc3188a3eac0fa83c5000a001c10f8403126219749ca881510ee22f4463891b003a35cc155834707a619bc062806f047613ec2248741011e1c5c5ec4de59b521a147e64c4583ea0b5410c8c448fb707d41e285d108b6149447187da9b1300140038cc71b120af26d4c3dd1f89361e23f8f489ac707d480d46458a021912633cc6709c930a615885030c711b1629286c507dd2afe61483dd157e301634391c6957f2afc077864d08ee30a46b190a3239e07d460291b69ac730a41ee8cf38d0a471a662c0ef215d30a666286871851331655f8cc50c9a11dc07781f5078a358c32e92a51f1a3f341cb8fbe998b1a14614c1f507ba361a55fd045196a2afa329c50117750ce61d5864f07660ce43294c05809616b44ed4abf83ea358c57d4a07940e07e23a3d34b0e8d179655f81fa87bb30a466285e5180a0f740f883c5000e24c432e88c719e63cd424e83eb1efe0fba662c5e524dd073615c81cc985317941ee81f1180a36a48c2466ba0660b648ae45e58bca03c41ee8c050cd60ac41e28c290d1a4a0456592a908b930a61ee81f1078a24c42f2928109be0f74602866b056207c445092691b5230a46f24acb854e49a4195905105aa457a3ffc3c5126220e42818dec8bcb17943358c0507ba0ac40f883c5198a2b2c3ff4cc587ba301433582b103e2140c6ee8839114237ca3cbc8c911d233122f2c797250230140ae80f5020e0f740f885e51b5237922f2c3dd180a19ac15885e51bba47048a888a127e51e5e602866b02ba03d42ad8e23250246dc3cb9150980b4adc0798c0521354ade602926fa4de461a602cc0501e203cc940866b07ba07c41e2893120220ac4450926905aa4242758c0f3202130161ee866b24de0f1494081f1180a3ac28bbc2d505b245da956c74d1ffa1c542fa851a95ff001457f48ef91de2ca2602cc0512614a061ee8c4d0cd5301615888a1180949be1ee81f11ac619aa80dc8bd12613dfe1f884ef203519ae3358fb8810b021422347ff8d1a473a335d2810cd60f147bf926f05b2300495687fe9eff4a0433583c518023dfc7df868d1e5a3f32937c66b07ba07c41e28c0124de3f2c2a883ed07de388c1f88fbf088612742788ef109f64ada937c66b18020574940810707ba07c41e291cd22a64b048db868b0d1a473c4988b5d19e60b249378f3ca58319ac60092ad87ba07c46d452818cd633b270ec047036e4a0497647ff96ba4b1c7df466b878a0f740f8866b0ffe4ab470e92c1258f) (ReplayFast.packedGroup 6 0xe20bcc18b0a5e05e43fd850117f62ac43fc88f711fe19ac72747fb878a1fea362c3f918bd05e60bc818a8cd74c8445082d502d105e6362866b0a5e14045fd81790ff223dc47a88ff0892011c99092b9114205a416a8ebb1e4a30bc11d92bb21d105a60b482a88ff7456c377c52f03ea4ba2335c6c50a5e02941e2915b1d9a4a2433546c5808629d43fc466b83ea0b5470e8f4483170f1433586ef03161fec362489984aa1e4c20a822d0c3a19fc2c185608ff7062c08386ef014a137c1e2868d11321fec7a346c5878a1b148e04899950a374c02b849d0d0e0fac20684110ac218fc30a8621088e0e6c03e84748ff711fc3ca8ddd201d1e560fa92b28ddf0f1437787950a624bbc8d347958dde14c416c86630d1a46d2377c18b236518e699088f709cd062e0c586390e9a012c0fa83c50ddd062e0c5863903ea0f143ca8685154a1edc280879723b91e5631c81f5078a29dc552418b8c7237b40c546c583ea1b12377c6ef09f63ff41558c3f0f2a4bba0c5c6390b52012c1e287fb03161bbc27d91b5065624aa3cac525113e1e520c5d24d0656062a3b7c1f51bad1bbe0fa8aa48c7318e4346876f0dde43ea3bdcddd1f7d1bbe44c8d91045632bc3428689237e1d3447588f909f64b4c3ba87790f421e7c3bd87370e7202b42ab82e7067a0b14377840d05b923e66c891bf147620e426f8e591f0a3fcc7df48eb84aa105494c48ab917a28ea44cc4df078a32bc4558a3b09f614048df8ffd25a60aac3cf81f522a2369416a9269113e22643fe92b9008e07ec79d8219092a095472c48ab914222ac8df852122a122ae4508caf22a20b5493482ab25591dbe31c86ed8d1a469a373c5250dcd18e631c86ed0d16470a31cc32b0b561bb434588ab144e1d3419585ab17fa18e447c88ff05564bdc4508c6b05521e1c16488eb0edd289e27d892a9157289c5658abd06562ff445588ff11420aa41648b571e752b2e19583c5159614048b882d50cc61f6c292804719023d92565cacb094e320468b83ea95970cac5fe88ab11fe228415482d51e2619147984abd8a0614047fa4a27a252191492048ab865616ac0238d508ddb1bb428188ab1f9924b608381f525da4aa456548ab8dda140428184fb0b560cac4558ff512573ff496982ab0f0e0a9c55e877091571404455852512562a1469f832b0b5624b47a2492b944e22ac292832b0b56140427d81f5078a2b5c44b892b1ec12b5e27d8c6714ee1d347fe92d30e6e1a1c1b187d70c7e1ed2513c3c50656512c2d584fb020e22ac2928a270e9a3ff439d873706163be2513c50109be45bc5428a27125b011c0c548ab8b5607d449646ed8dda22ac8e18525078a46d45428d8714752a1624e83ee915707d42fe4829893a0faa376c1f5150904f63a682dd253219fc14e83eb0dea190c328855f1051029609e80a50dda2fd23c7c3c526250e667bf83988ddb029409e8ad703ea2bec28183c50cba02d43c78cd687e71bb433c413d827a3ee45a78ad70a060f145529184827b2b5c1f9813d0a0607d41e28de48fff14b488343f3827a0ac40fa8c3b11421ffa09ec13d0d1a3efc0fa8e8a873349f493883e11b520812052c3f325e63ee40fa83f30a5e32940fa83f30a5e2b9409e8761078a10bc2fe92bd0cba4a4427f84fd107e4b5c4698d0d09ce29e452c8603096e0fe42d88915121e4db4405881b15c60e6405281c6910f0b540fa852f257a19749488b610c5a20fc4698343022e29e430880a511550fce65a83f3230510b61e2842c87e74b040fa8ad7078a0fcc32e850303ea04f465a86851606221c8944b03996a48fc3c78c3e87e74b0428181f5078a0ac41f94ad78d1a04f24b8c52f05b205b44b8816f02d62c0c9fc49718a5e2b5c273472b8e321c4c155874124d24e9c39548a9843643e20b2c8a9065d04f60b2813d198a04f48288b4f12e214bc652813d1f992c4e3a0867e92e304f496e43f3a72a17f4316883112e104f60b2813d07e62fd2080c1e302010fce0b283f30a0604f49879309027a0fcc2818165169e0f14343868b162641e461d865d177a49e42fe8bbb10ee228446383db18120f5c98a913c820307940805315856207f415386970ed21b0a987cb4f0dfa335a984c13d02ca32d4972d09f01de410209ec3f30a064a0c97283f325e604f297ac57f0e754bce28192838a5e4bc2666d1010d0e43ea633c2e704d2084252aca5515fd2c2e8d68687234d04f609e928292eb469c0228ec0891b07840f28110827b0fcc0b292f30a060ac44ba8449196a00140038c6708a211548a78b0b106e4b6c081810518fa138c09e810d0332167467f848d0476024c6664c6798ce32d48d64c67996a1a1c8a791a71616169c63352f387e6140c1588975089205945a78cb5000a001c1e282d524d233fc44f823b106e231c96d87fd020604141ea8c7d00d204f40cc84bd0b3a024c666848ca5e32d3c2fe52e5996a460a941ccb521f149b62698c388fbf1f743ef876c87e7059457d92c1169e0fcc7e582cf085e4a0a1f9d2c1169e14bc6858fc3000e0f1432e842f0bfa234c96d8fbf09f629d453c84e70d0e3ff496984770b2a0d8c93642cf8a5e0f1493d88f317a219746858b4d059e140427f84fd0fc21d2c46988410b3a25bc1f18d0d07e6202296cc67f18730a7437a4165a5b2464c5a783c5126205948af8fcd0ec6)))) (q (q (ReplayFast.packedGroup 6 0x254c3da4cd78b0a162c27a4cd587220842662c383178532d614d80ec994b1bdc3419330994315fc2fa833c99171a14344937698bf014402985ce98a70e2c09881d6988b183c3ee828d0d764c92614c73b0fa90aee17b82a10575308e21485d9181b22dc48885b097f71aec3748cd50f912f6e14986de97b3014c0044bd5885216c25dec4e10b5d2b2610682ec9067136c5644111822220ca5a5cb4b1b1a343c1588d6896970b246c68d0f03ca078c5ec80fe82234c840884b3786c225324a9c51709ed07c61e381f107ee2cda466c3cb0ff909ae1358bc2843b4ebc10e88cd1b8524ee49d8952963717ac30c833c96330b546f84815808e2052581cb03163216a42d59228963348bc2d692249607432486085a7217d2b96572908f2116169c8444ae5a27e16b42d591348dab133436a94288bdb17b421d85ce8c7318e408b4ae395c645a48b585051f5d2b8e57193ed1f652b8e286850322e92b5e2b185610b020faa568c0bb181a02fa565c34305fe22c2564c29f01d1007e407821918a6007a55ed269113649f412b4aaf87120a541624a0183e22802475c5eb09d22942443c5eb0afe185419e4437808a113421b476b8b4e1daa421c35716350c2e18583110e291fe61588faa8c8b185c19e45fd917e260a0bec17d07a513fe20693df0cf10b3e8cf825f229907ce12081fc83170f140f9818b252224c432e803f1006234c57c8c8b0c89062e16a83c503e613fc297818b0d161a34650910321fe442488282cf0bf9062e27f852f0316000c16a83c503e61c34498862d1252210c40182b124fa045c93583e5036a0964051847701863bc227fc18b000613fc322d0f90d160b541e281f31262210c401864524d6127454282590ff113fe0c582d500720f140f9868b0d0e49fc498862d1086200c158926b040e096410c8fbd00060b5427f92d11de22a1424e87f981861b6e29293e489ff474c8f291db1cc21fe447585250db6478a0c5c2d500720f140ff81f3031614bc65084ff21fe44146c285fd8c5a17f488382ab09f63ff227fc52f05aa0f140f989310c5a24a44438b610bfa210c40182af055a0ac493e832709fe13f408b848d24d6081c1f283e304fa12dc3088d1311752a9602c90828c8b200c322450b87f208642854a6785623bc2520c0511b05289e265926693ff0f24498497187921972496c3c70ff91ede1e487b68ba30f2c2e845d383ce174a411c005104524ae6de8d8a91f3012452041bd897206f243dc00b252d062e0c58039014a126e9bd90828317062c1e28c4483eb05b447d418b8072062c01f805900ae42440fa83c50fe249c401c909f1e224294722871b04aa126c85447fb8b2a065a3fcd1d30f2639820c5c0a5001105b61588fbc807305b429781f51a1605b40c5803921fe1fe447f8bdb179d1fe643b88a10cd7223c190c2b11f85062e0b6852f03ea342c01c816d064245520b6c16d031637b433547958d0a476a3bdc68323c11bbe14e86f88cd719ac1e28f3b08fe1dea335c6ef0cd61a148dd80a5078a1e5472c8403177a3efa3cac1f525123b0c53e90fa8ddf00e48dc466ba3863efc61490fa87371a148d6417983ea386a0b6c17907360f14335847f1bba011c0b68fca8cd7137c052810702ba00e43778f1509be0294083815d00721bbc346866a8ddf015c24e8a850d1a1a1c1f5858124ce1584212863f0c2a4a2423a8446873743e40bc83c5073636148d9439b82f200e41cd91b117aa46ca362c023017d0e6e92489ff248d05e60bc818b078a0e6c23f81f512610e6e05284df020e057401c839b1e2a137c052810702ba00e41cd81f5078a1a3458c866b9e9230a4778439b9ba6015c24e8a851b66319c34683eb0a8a07649338425004a0e6a0c5d0f90cd6062c0238f388cd700e405291ab0316010c76092891cae2a0c7de418b83ea02d20bcc18b02f243a2322cf150e36440a0c5c68d02f20f14796910882f31a3401c83c502f2062c8af83c500724b7c0c5c1f50316476443d8af883170b5419587950cc60aa4292889b150a49c457c8f3e82f300e48da832b229e0b541548b4b235505a620a867e827b135c9f44039831607d41e28971184600e48e08039078a062c4b8813d1cca2abc7e5413d82f21a3401c83c5031625c4297899f0592198c8f64039878a062c0fa8c2302f204f401c81691cb22abc7df41698e9a08b433f822b07e2299c27d9294807304f41e2818b03ea308c01c81690ff214043628e7a82d337045588e58807304f41e2818b03ea308c0bc852f133e0b2470e81690086370487d8f3b1d86140401c4169878a07d46118abd0ff104f60c583d90cbe041c26f868d0cd605a4343868b027a0fc453384fb25a63ff41b187b50c92192c20e416982d244145588e4882d31bbc558864502d11bbe73183f923d616ac564466b82f21a340c5852f0cbe003c116820d133e0b24331816923d61d34160867f0d0e1a2c26b942882d30c84297850117f61fe447f9109056637146e4816882f305e40c58321078a25c48ae4321878a1bba0bcc18b03ea0f1461186ef22a20f140c586ef02f2393c5578faa82f30f140c581790cd61bbc0218ebb008e3c94052928882d3210c43b88a103f607f40b482a705060b341698321110919ae3fc84fb1ffa0aac346892c80730374005852f179e2b445f588f508920fc495c8c2f28b2) (q (ReplayFast.packedGroup 6 0x56a0f5c47d26c107a63fe889f27f1077e2a893fc83770f241bf41b994722aaa084ca3114f102b623d839680df13ec5e7406b80de1ab40354073827237c441a80fe80e30fdc2f4406f8c9e1964035846d00e6014403781e903d606341d983ab00e20cda039cc8900e31964327806b0d0a11aa037c1ef03d60014678406b9b2a02b434685c718c602b4035844d08aa1a14700406b80e602b419c8071049a01ac037810b021235341e281e903d601543df8dad0ba2363a037c06f077101ae0f581ed00d628da038cd11015a01cc6738d4d0d0a36946db83c51af2232466987ef1c0a17a427d847708fa0fc4a0f83eb1bdd01ae0f781ed148e01ac4fd406f83de07a40f5806f14e201ac504406f83de07a40f5807100de27f2039c5c7015a1a141268339078a010c3f6881d17be23a40f481df03d607b46498da51a2236dc226819b17c22a345388073146e141c2848435050a090c0dd81b9097627d22e3c1ef03d61fcc65f44ef8b5a225a1dec4fb160d0ee60f781e903d62bb4532806d14090dfe23b8df4831313ec53440ad815a195451440ad87660eac19b80ad0c8e07a40f5864f07720dfc0c685c718be32fc6ec80ad031216546ca8da5089a1e421bfc3b307560cdc6c78c89015a06242ca833903de07a46ca8dc71a9a0f14195889719ce015c1bf8d9d017a24b423b8e1b113e213c1548c8f16850ee664b8cbf07660eac19b8d8f015a13bc0798339077207a40f583b3077a0eac0f68dc7261a3534195819b146a29b40858ab69a0321dc49845c783d207ac02c85c7031d33c6126932886730ce469948fb856623ea671c44b1e5933761e480450ff92a560228a9498b7010c3fe4c17901e1fb25f5c04711992bde2818bea951f08640fd4a878ffa22022e5c3cb0b95297696b8dec946349f449443398672363a2e3c5c30b8e28a22e5d08f09cd03ee5448a3101f62a3a19cc339150e36742e58189078e0ce407881e903da04b41648d6b18b60ac44fbc7fd1c311fce12680948b970ecc1d580ad066a07b40f4833901e207ac0c7812f015a0ecc1d58337025a0b2402c8055007e0c7c34485cb06722a1c3f948ef856223ba3f9ccf10fe527a61e389e88b970f1c3fe889f0b9649a23f9c52505521fcc44d45cb99ba0ac46714339867236b2232c2191575111628089f686730ce40778464867311142e58a5d03d207b457b8339025e14941e38d0125de1a3468d4af783d207b409682c9025e149457b803f078e17462e887fd0b2a227c6ef80ac8b97172c6df46558caa36b22e5c44507b211940778c170b95334610c8204982f11940778a2908ca03bc7fa446586721a3423244459b5a111432ac0a51b29172e32a864703d207b49f744459b3a36546d681e903da04b40978525059236f451486851a22140c6ae84e311ea23fc94d88a105520c7c05685cb088a305a2e5c0030c8e193c2e58dd11aea140c6698d0908aa33426dec2c915ee36f485f4af783d207ac0c6818f063e2bda85fc0ad0b2a06242e84a5d83d207b40968a5d025d423e6bc88fea1130f143fe889e94530ce40f481eb07660eac514833700b2063219cc64706713fd632a83b903d20ecc0f6812d025e1ccc15e8f8493d335e44f44dd9878a0f246ec47919af21e4265dc44d197538161e4844f1fea10d26facff5087137ae29a8b42968f2d1c4b08dec99e338146f58cf11be9381623e84851c0941e61f08d7911a93fd64718e1a9453191c1d9864f07560cdc2e480ac92e716544ed44658c8e0ecc32783ab12e509361d983bd049a11945148c9783de07ac0038c96945311941de83b3049a093c0f781eb145202340288685191133c623d848119e128a61d9800303d207ac1d58ff5145232227fac3bd07661a141274c898c8e193c2e78c8892e70cd44b94f6185d6157265dc3c50a1a3d825a7ccbb0a1a4dc41eb407f969e01fa466cb4f119931c65a78c708bfb2d3c2fe47eb969e1faa3c7cb4f0f1d10b65a7842c97bf2d3c5ef4f7f969e49ea5c5cb4f17151c365a7870c816b2d3c05a4c3b969e30ea37ecb4f0df93a2e5a78e8a91e72d3c47949ff969e27fa329cb4f0ca52d365a78b4c9c3b2d3c70e4be1969e2f826b2cb4f1ac925c65a7897094fb2d3c53e442f969e10ba628cb4f18a13d965a7928c961f2d3c5874f61969e4b8a496cb4f12591ede5a787b69a172d3c685426f969e09ba630cb4f18c126c65a789b09e632d3c94845a3969e168a5ddcb4f177528ae5a78a2a93b72d3c4ed4a57969e295a13ccb4f04f12f465a78bd08fef2d3c3fb4cef969e33ba4bbcb4f12ed3cb65a793cc96c72d3c5b14ef9969e4aba73dcb4f24e51fbe5a787ee8fe32d3c3f847ed969e1fb270dcb4f254537c65a792ec92632d3c4984ded969e4af26f2cb4f2729375e5a792788cbb2d3c32e4929969e24a23facb4f0fe92d0e5a78b429b9312141f24c3f969e30fa44bcb4f112d37161fc85e89b7b0ecc1d583348bd32d3c2f4446588ca0ef41d9824c9913322405647fd969e1ff2583cb4f160d1ab61d983ab087e1a3419b80ac88cb1ab41d983bd049e11946d246ad8cb2193c21386ad08d50b7e16f8748917f2d3c45f4da9814a45326c8c3190101362e05290f699ab335439c4d87814a3eea6c2c5870839335e66b8156941b28341f14d83890a1b226a8c20f0522084268bc22504ce0832686c7b1174e) (ReplayFast.packedGroup 6 0x29261b3835d06c62dc43b4837106d22a240af81e306820ec4524884f0f922dd435c86bb16fe2e3e35786f489730d9c1ae836316e20dc41b48a8902be1f840f183af06820ec42b78b9910c64eb497f8b9b034e206c02e84b9096a2e3a5cdc3b1075e0d8c1b3836915120d745b8815f06e22e6443289090ade0e942f185dd16f22df45cb86410b16161c5228b7302160f6c29e871d0e3e2e143bb87d4972f0d9c1b18369151217745be85d5172e0cf25ccc56f0fc2078c0e381c5012e027c083810b141e2914075802d001e00bc59c8b730cce12dc1ed840911b224642f193eb16f129260f18991132e4bfc4348809034e071c25d805d012e29225cbc36706ba0d8c5b8837106d22a240af86150c322dec5c2856f0e3e2e5c3e5899710d20714083810f02162dbc4a18a44972f0d9c1ae836306d22a243f081e307621ae435d8b7f0dea1bdc357865f16ea179c25a881b06764eb404e8a44972b17fc31186170c3a2e145be8b7b0ed21c7c3e34b698e161d6a0d0c10706ce0d741b18b7106e2071443192ff10164eb432884b30c960da454481e30682179c0d3806d141e136c26c84cf16fe2dcc5bb87e3090e206c5bd85790af62e04522870b063a155428e40fd82be059c5748b7d0c36076a07cc34110c64bfc0d3805d10164eb41b3836301fa13ec07b83af076206840ab815b005e00845b98573172218f43f18b7f09b620cc9be8b6901f12e461b38363096612f42618b8f96ea2dfc5b4c5f9163f1abc23a41a18ca216442c7858501da2e045b98b7b005a1f8459c8487060e2ddc4588ba104fa2d9204ecb7106e2057c0f083af06820ec40e281c7020e025c0ab815306a6020432885690b1e2e045bd8b730fc2043c5b7809d141e00b40748b3900ba0c1c33381a710b2217442f88050746121c3a4827d16ee1c7438f8b65163e2e1204ec7e1012e2dc41b8815f03c20d0404e84c516ca22dc97f81a7019222ec18381a116712cee25e88b725fe069c02e806d149303a450740f981ee03f45ba8863275a4bfc0d3805d01da00bc5b984bd079a15cc6aa881a81ef03dc52280f916f103de07e80f714912c6e04e827f01b120b60f084bb013e20b2578c4e10c021e2a416c61110590e161c281dc95df189c0ec41598052056208dc11b00112bb608c93ea95cf32b49be4ad38be6134419e4a518be632cc268833d0a96294218ec591063a1d6a392c7250f8d2ade0f2857d10112abe3f18d4495571cbc30f8d068a67131c2994aa7a1f246b41208ec0951b46ac8d686e3235d29e6264932c94e3042c0a44a6d8a9a13e2534c49311fa0cf42a584a294630f1c51893e094cb133c65a4a4795a64fe2521d3831bd929062c684cb067928e62969056946f13a438c4a358656399a15dc343057528a651883e0943b0f24494927d0e1a10ac1f04a1b87f2007a50cc2b11f95285e1e48f30940b314c0ed49fd940a27f48e54a1385723a4a508c767230128268c091a506564272502cc2b233214147dd49fd94ea46824fdc9fb05620ae490a49fba0060acc7eb49f593ea0ac45ff49f59fb20acc80449579fbe0acc806489d882a0882443c8872105225e35c87c8910f3abc12090a6909f180c25a8c228c1b0c7c0ca4511a23e113489b439f81d60c0618080b101662b9a180caef015e2da20c0c28118a9020e2b486410ca20794292808301ee03e45be8b7116f22dcc5bf860102ce16243f1863d11722e0442f936d100a235c1848661034e070402e884f029214d420440838ad219440418181001e0c045d788970fc603ac076805d12be18343048af101622ea2180c00f0ad219440f286010602255c31e805d10be03b4415851114210c0600786510fc62e445d98b9902ce162400b801317562cec50d8d0309c232d40288d1d01e606520c0c56903ca060430083010c7a1f8c1cf8b9102ce2112180c85f26da20ac0a5830116e106062b4864103ca2e3c5be8b97175e0c043f18845029605740af884926da0604403848703b62ea404b80b1143214ce14680d8810715a40f287e10612221c0a593b5108e25bc45c8601172e2ebc33081c10a66020a443c7e10e8214942b486410ca2003c427805d12be255c306860915e2225c5d480b101d5213e0f2800f01da213c44388970bba180444e87e1116e4bfc4fa80f716e6004c50749f582fe041c08581a502ba07640c0489d9736004c50e4897972e004c50c4887910e2e642638a12910f004c2618a1a909f2e540098a1683db04bc09a858b03d91fce0e5812e8223373409c81108fdf063c1ad83368cb74d64566855307be151c30b865b19ca16dc19e479185aa49ac5e68116854b226c47b8e0284531b8c1528928844b089411482c48d5b1ab47258e4d056a38ca356c6ad1cde0ae471b46ad85660ac471d465b89ea290c27c46598b4e276a102c205113a0f92035c06b194119560358aae8c9f01ac58d464780d6221a233c06b08cd19160358a408bd301ac6dd449580d612522e8c06b0cb5092603582488b8f01ac553401580d600521efc06b07bd0f0e03583c2878301ac1e0433380d60cca1dfc06b077d0eee03583ba88db01ac9a8433d80d60cf2162c06b05890ee63db8796876701246bc42538b4e094a1d5c05503a2506a1bfc3c5067322fc1eb430f8016321a126c06b0bd6146c2a88ce50c8a0fba121c1cb17f207be09781ed861e))) (q (ReplayFast.packedGroup 6 0x186c313862116fa2e145bd83730ed205fc48a890b115a265c196872513ed060619e85ff06e2027c5bb83bb08da185c5bd8b8516fa1f743b4817f122a243c485880b1036265c0e2852b0f8d05fe2d785b109c2109c6548b7881fb2dc4544833d094a17fc42a898d275a243c07e817f15d20dc404f81c516ee0eec236861716f62e145be87690f8e14c42d7417f8bfe186c313862516fa2e145bb8373172d03f642a890f275a263442f8b71151212942ff81e308e22dec21d8ae90c36189c3128b7d170a2ddc3ee83730ed21f1c25d85af0a5218f2008c36306ce00cc507802f06d22a241ae8b7106820e9432085690b1a16042c781a117022dec5228309019e025c00893ab02960174036884916ea201c2998b1f16fd033e06681a510b2211c0a38825020e077457440cd82ba03f2008c36306ce163c522858d17020c243f0858116f60da454481a10ad219040f1835d16e20ebc1a083b1074a025c008806d019a033c5ba8181034a20ac0ae815f16fa2ba40ec810702fe18243058b77170a1ddc2f6418190b2217497f8847074622dc412836f0c1204ee5748b6501722dda008c58f148a004459c800f0b1a2e04184858116f606842b481a910aa216442d8893108e201c0a38a5b021a2dfc5b78675180608dc5ac8b6503fe1ae41b7827f04c900ce1b4836706c62a240f1835d16e20d041d883a50066291409d86410ad216342c081a117022dec3f08309033a003c07680eb00ba06a442c885d10be211c4128ae9015e02c45b28b7706de060430483a316fe18f413e84b516722dd433a86af27e1067618487e1108a4eac0ae815f00ba03f457480ed015e07640188b65020e2ce41b7827d033904ee1b1836700662914017836915120d741a083b1067a04ec50180ed012e003c0188b39060a13040ea80f689832dc454484a5108a06942b8885516f64eb423844a582be059c574861b16f907561b38363076204ec07680311672280c0178033148a07542918363060a00bc19e85ff06d20d9c54481e307621bec3d4870b170211d43f0857d16ea129432f874b12de202425a84bf16ee2dfc25486f4894b106c2528bee83ab00bc28d413b805e0cf41b18367006629141b48a890682017409d800f0062037459c8305126a2de40ea830f01e6146a0eac36706c60d041b48a89126a2de41ae8b71074a03f40d3885510b226349d6890f108e1304574862103aa2dec0838571029113062ff836706ba0d8c5b88371038a071c0858b7b0c3a2e645bb413b805e0d8c1b3803306d20d741d78341076203ac09d804f012e0cf4544800900fa10742608b750c4218542a584710eca146c43192ff077d04ee017833d009e025c02e836306ce0da4544835d06820014049813b01ee06a442a93ad08e213066d8841c88e317fc5b886210c2a2ba43b2843b86e2071a09dca511b6232ca019c3af0b1e04ea017c36906ce0d8c544835d16e20ebc1a083b1074a18fc32485f90f4a17d43d685ef16ea2df40b383bf10b2216c97f8847100e00bc019813b16e22a245be816716f22dd4522843b01da03ac0278093000a06547c8841d1f36112c7ca849d088d10ee0078031109a2ce2019ca8916ea00bc5b88b7d16f2078c04a8a0f00da13040198a451d3e32e42bb8769116e2e142d087d70d163a5a019c15b001e00cc06d8289167100be07b815b15be003c0178b39141e01b4260828901b50efe0d381a500da03dc507813b805e056a07cc07706ce0d8c06484b916ee0d745b8837106d22a240af81e30682218c43492ff132e069c0d28b9502762dcc0d0833d0bf217d45ba8b7900da03e450741a18b0e163c07b413b868201dc1b3835d06c62dc41b48a8902be218c97f81a700ba202c06484b916ee1f840f183b10af218f426284bd0986283c5ba8b7f01d217e435786f5094211c203bc36706c6032425c8b7706ba2dc41b883691512057c1d885d50c62178c2f385dd16f22dd45be86170876191c19e8b7b0b16161c5228b7302160c240e28865108e29c40078013141e03b403e8077001213b43bc85c881930d9c1ae836316e20dc41b48a8902be0e9432186510192179c2ee8b7516fa0efc26a84d309922dcc5078b7f16ee198404f81c710ce4e3c45386b90d762e143bb87d6819312cc1b3835d06c62dc41b48a8902be1f840f183af0f0e20b406493ad103615e42b7857d16e62dec52284d1010206845ba40c98966192c5b8837102be1f840f181c701924bfc45b85790ade2dcc5bd83bb09b22ddc04f8a0e81932dc41b8815f038e0714259882d09f61f844da8341034e0694020809d0ffa29144ac86370afa04ec55b80c912de283c26d84d916fe2dcc33087090e9520b65b8815f0fc2078c1a08b790aea22dc31e92ff1016069404e80f689730d9c1ae836316e20dc41b48a8902be1f840f18341076212e45bd8a49105a215497f898d275a243c0e38097013e283c075800f17322de42ba8933116e291425b802f16e52e661b3835d06c62dc41b883691512057c323806b16fa187c5c28b978ed21f2424085b094930d8c1b384b916f60da454485e3172e15fc5bc482d86c60d9c25c8b7b06ba2dc41b883691512057c3f081e3075e0d040d28a4916f203dc2ba8081013a041c07c882d141d29261b1836709722dec3f083af0bea191c2bf806b16fa187c5c28a490afa2914040854f0a35) (q (ReplayFast.packedGroup 6 0x1e8c37a405f86ce0d8c02f8b8100660d745b883b106e6036419e806716ea1abc99886f50cbe1ae4065806b0b162dec522860b0e3e4c0c97580d281970ec41b3836300ce2dd435786f50d724cc432f803301b20cf4065835d16e20dcc0088b7300be2e042bc80fd06d22a240f183af074a03e45bd85930c161c7c99d9303096e13144c98b77141e20143a482fd060e2dbc59c802d14ca03ac178804f00fa046a07cc36706c62de4357835d16e20dcc1b48a89075e0d041d28585148a03dc0c0872116de2fa4574815f0c2603e449981c7001e004c04b8421141d06061b980d312ca259c4c692ff0f9620ac0d48b7716fa017453c40678066036419e80cb06ce0d8c02f8b8100222dcc1b48a890682019c309860f0c162ba45bb8b7b00d616145bc8a4501ee0f340bf8b6f0e423faa0bfca6b025602c40ae8a0f002624ca033c36706c600445b984bd0066036419e835d16e20dcc02f8b810af203f41b48a8903c60d0431e881b10be263403386b926061c7c3908b7b16de01ac2c2882d01ee2ba40d2815d0255019e0c8836906ce0d8c54481e3006603f40088b7300be2e042bc84bd1036263406c833d06ba2dc41b983b10dea1bdc348865f00ce4c0c38f817e80cf0d9c1ae836316e21d841b48a8903c600cc07e801116e615e425e891911da22e446b83b10682042c22487bb067606045228b7b0b162de41e6882f080a115c03383db13b506461b4836706c62a240f1803301fa00445b9805f170215e425e881b131a036419e835d16e20dcc1d887c70f921c7c35c8b7b0dea01ac2c287a316f203dc1e68fec821712f40f181670ed2213c3028b3b16ee18f404b885f101610ec0d38ae900da02c450740d986ce0d741b18b7106e600445b9805f170215e401980fd06d22a240f183b10bf21eb42f78b750dea2df425e86b90ed2181494e40cb86ce0d8c0088b7300be2e042bc803306d22a240f1835d16e21c74065833d0bf217d42f7810a81971ee402f803300220d8c065819101b23ff4035873683230ec435186f483030d9c1b1801116e62dd425e803306d22a24035858516f2291407b83cd06761f047f6417f96f601ac2c28b7901ee0f347f440d98cbe192438e836706ba0d8c5b883730f722e0435c83f30f5e1d8439b87c50b0a264c6398a4480bf0ec465283b1006603f41b3836300222dcc3398b3900be2e1435186f50d721b343448b7702fe03643d58757067905fe307836706ba0d8c5b8837300660da4544871d0ea61d343e5833d049626442fc8b7d12222dd40b3876917a9042e5ba8b7916fa12f424540d986ce0d8c1b48a8903c60ebc1a092cf0eb60c745bd85690b12291407b860b16f2005c1828935029601744238b911171017e1d280d900bd03f61b18367074a1f8c3ee87e116fe2e145c0805f019603663a987750fa9032e1d88ca480bf0e9419e87a50d961f5a019c36706c600445b9836915120d745b88341076218fc32084a500662dd4065805f0fc61f745bf8b850c4e11b430c8b7716fa064421492c71ab5032e320863f06ce0d8c1d785730af215b45bc8b8116f61c2c5b4854d0a31017e25e84a50bfe078c59d863d012e202c21d8ae90c36189c3128b7d170a2ddc3b48c2280670d8c1b3835d16e20da454484a50c8217fc31f801116e6078c1a083b10066283c02f8ae906e2032c4cc80d901fa18f425b84c316ee2dfc23686170d5e2e145be86f50ed2225a07ec36306ce0d745b8836915121294320863f16e61f745c2846d0c32187c5bb819116f60f6c1f48d5881b319042ff836706ba0d8c5b883af0ae615e42b68b7917022dec5b486150c3e1c745be8b850ed21f1a065c3410762217c40581a70876017404b80e880bf12940f180d880670d8c1b3835d16e20da454484a500222dcc0f183af06821314019805f148a15ec0658ae901b3186c31386250c422df45c28b7716f61da43ee8373090e22b419740cb8c8217fc31f83710196027c5bb846d0c3a2e145bd87dd02161a72065c1c710ce4eb4403881b0742036202fc36906ce0d8c544835d16e200445b983af006613142ff81e30762032c574809d00be219c07c8807170214cc06c8b7f05121abc6928b38819719042ff861b0c4e188408f8b7d170a2dec5b787690fba0dcc2b68cdf0e49017e26286410bfe18fc0f1809f013a2ddc9d6846d0c3a2e145bd87dd0ada206a019c641005f003c009815b148900461b4836706c62a241ae8b71075e0d040178033141e004419e84a501fa06940d3805d00da2dd402f800f02b603dc4b687a908e9017e1a0836306ce0d745b883691512078c0178033141e004419e84a501fa069c02f806d16ea032c2ff83b102fe2e14313846d15d22ddc1b881c70976219c403853316362dfc5b286d3171d05fe1a0836306ce0d745b883691512078c0178033141e004419e84a501fa069c02f806d16ea032c2ff87dd02fe186c30b85c715d22ddc5bd8c5d097212ec43393ad1702206c403856b0ae214cc5bc8a4516fe1c2c338837a82ff0d041b1836706ba2dc41b48a8903c600bc0198a0f00220cf425280fd034a069c02f806d16ea032c02e85ff16fa1da40c085af0b6205fc2138b7b10c232a431087a90f462de40c8850521cd06061b3835d06c62dc41b983b1122a242c9ce89970a661f245bf86b9171d032e02e833d0bfe26d4065818115d2) (ReplayFast.packedGroup 6 0x2de45ba8b7d00ce2e141b9807717021624385833d16d21d7c30b871d0cbe2ddc0418b7f0d764c0c4ca938f0dca1a443bc824a81071abc37a8689049501de1b3835d06c6019c5c28369151200442ee8b7d0bc62de432385e716ea18d431485d506820ec41d2807715d2186c19e85870b162914067808316fd033e1848b7316f61c7c5b883730cc207041018965051a0a044c68a0f16ca4c0c057936e81071abc963846a80cf0d9c1b18369151200442ee8b7d0bc62de41d286190c9e1ddc2c385890b161f5c5b98b81148a017c3658b7e80bf0e941b3836306d22a242ee8b7d0c321ddc3eb87d50e3a1ae4319866113ce0a04019c6d916c900461b4836706c62a241ae8b71075e0d041d2801116e600cc07e805f16fe03640748b8501060cf43d285f50f5617bc3eb875f16fa1ae45c08661033a019c5bb408386ce0d8c0748b8501b200445b9805f16fe130c019836915120d745b883af06820ec41d2856901f2034c2c1859116f6291407b80830eee1f5c3ea86b90e622dbc08682fb028e033c4248b57271e08c445a8b3881a70d9c1b180f916f215a40748b8501b200445b9805f16fe130c01980fd06d22a240f183a51702198406b88090c7a206c4b7895110be243c0698b7b02161f5c3ea86b90e3a1ba41ce874882170da41b3836315120d745b887610eee2df40b38bbc81a70da41b3836315120d745b88341074a161452280f71056034c3bb8b7c81af0d9c1b180e9170a00cc1d280d70d721dd43eb40d786ce0d8c0088b7300be2dfc5c0866101f203a45c280d9006603f41b48a8906ba2dc41a083b1074a035c5bd8585148a03dc069877716fa180c0c040d38faa401c38e80d312ce3f5c97f832b0349035e1b38363074a18043048b7d16ee1ddc06b40f986ce0d8c0748b8500222dcc02f8b7f098600cc1d2806b0b12046c2c58b7b17021ddc52286610fae1f5435c871d13ce0cec140860916ca1b745bb40e986ce0d8c02f8b7f006600445b9810b067a03a42c48b810cc20642074c03302160cf42b480d906ce0d8c0088b7300be2dfc26180fd06d22a241ae8b7106820ec41d280e9170219840a586910f4603e43058b7b0b0a291407b90070f7a1f0406989df0dc903e634881e307620e94404882d0ba6254450786e5122e1ae435d8b65060209d2074c56903c6160c2c88b7b148a03dc30588b90c7a257c423885f00ba06940ae815f15d207640838145001e004c0768a0e81b30d9c1b1801116e6017c5bf84c3006603f41b48a8906ba2dc41a083b1074a197c07c80d90d221e8c3d687d7067a2e1433c85890ad2078c2c1859116f603dc30588090c7a257c2e9895110be017450786e5122e069407486bb02be0c0206cc0f906ce0d8c0088b7300be2dfc261803301fa0da454481e306ba2dc41a083a501b22e040bf8b8506e6042c19e85690eae160c2c885890f5e2dec07b87610c16202431e899710be1f240d286bb0d7a057c09d80cc821700cc07e836706c600445b9836915120d745b88341076217e42fa85ef16ea2de45be8573021505fe1d287d70fb21e943a9833c81b303e432f836706c600445b9805f16fe130c01980fd06d22a240f1835d16e20d041d2857902962e1406c87d70fb22df43d2871d02ce0cf40bf847500ba069c42c92ff100a22dc0698601148a16145bd417f96e22df40b383a50fae1d843ec857903c62dd44278b770d1a32bca08414b86ce0d8c0088b730af200cc07e836915120d745b883410762052c19e85f90bde2dd40858b7c82970d9c1b1819116f20d745b8837300222dcc2bc805f16fe130c01980fd06d22a240f1834107620e9432481a116f6161452280f70296183c3098b7715d205fc5b787210406034c146828112ce283c5b292ff016603340d2414b8612078c45c863712be211c146805d0296283c00780ec8343182c38f8809132e25bc3e387450ec21bec3d7419186ce0d8c0088b7300be2dfc26180330bea01ac19e8b7b0b16182c38f833b148903e61b383630022017c5bf803301fa03e42f7833d032215a435c865f06ce0d8c5b984c306d22a240f183a50d221e8c1f986e50ea6160c4a887d516f620243058b8483230d8c1b38011006603f402f80f90bde0cf42b486b916e62dfc26183691512078c1ae8b71074a03645c283730cf21d5c2c187af16f61d84305929c81f303e432f836706c62df40c8819d8d720d9c1b1801116e6017c5bf84c3006603f41b48a8906ba2dc41d7834107620cf42fc85f516ea2de41e6857302162e1436e8b65037e254442e88af1056102c07b800f02b506461b3835d06c60da407c84770d72197c008805f006603f41a083b1074a046c0c085910cf106065bc856916e22a245be816716e62dfc26181e3148a03dc041882b16f6216c97f8583271e22dc5c088a7037e181c4998a0f001e0e7a08dc36706c600445b9805f16fe130c019836915120d741a083b1074a01ac08d40f98d72197c1b3836300222dcc02f8b7f098600cc07e836915120d745b8834107620e945bb868301f22df403385f500d60cf408dcb7b0b16020c52240f98bde0cf42f786890cf21d5c3d740d98bde1ddc3ea82dd0f5d019e5bc85730986078c0b38603101218f44a8885f116a229c41581a71672283c07b805d005a32d202fc03306ce0d8c02f8b850d96019a065c1210101019e1d883a50fae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2de42f1835d0022019c1d28b7100be03340d2885b11da216448183af002601dc26684d316ee2dd4307860300da0f345c28b7d105e144c3bb86910df6092a02fc3a506820ebc1b4836306ce0d745b880110066019c009862f0c8612cc3258a8903c6025c0178b770c1e18243018b8516f62df43bb8aab0fca1f5c5c08b6f0d720bf41b6805f16fe134c3698b750d162d9403685cf04fe05740d1405f851a198497e402f899213345ba8b7f00da2b041454013951201dc5bc85e30ca2017c0ad8a45005e1f8c64e8b7f0026135c5b9402f8ca212cc0f1895f0c7a01b442f8b75034a13440668b73012e00bca17405f95122de42f184b303c6003c0418b7f0fc6246431e880710be14cc02f81a4810703145bc8a8909ae134c5b98b75012a0f340368e9480cf03141d28341075e2dc4544807716f2178c32884b303c603dc0ab815b001e020c5bf84d7099a134c5b98b7716ea02541e680c900da3324033863c810703dc1d7865102b6003c0ab8107074a0d045b8807716f2178c25981e30fc6020c0368b7509a213245b98b770192206c48c93ad120e236404e8ae902422dec1ed84070a0614e2064c6090c222dec0908ae881070a343f18b790bc6190c259864b03c6019c06d863d104e4bfc0d3815d02be059c0668ae916fa048408c8b7b199618242488b7680ef2de42f186510c5615cc2ba85770ad62dcc5c08a4516f6134426584d909ae2aac5ba8b77141e2dfc5c283730d7601dc1df815f01962ba203bc85510b626349c79303114e1c7432f875c80670044328836706c60ebc0198b7f09ae2dcc03b85790af62e04522870b09622da203bc3a506820d8c1b3835d16e20da45448011096600cc5bf84db141e134c5ba806d0bce0ebc32884d716e600bc03384cd16ee192c0f1896b0a361c2c5c087e10c7a121c3018b7b09d22df2033c85f273a069c06a805f812e0332019c0110ca212cc1b4836706c62a240f183af0fc6017c5be85dd0066135426884c9141e2dcc5bb860300ce2dec2b683db1172235c01784090cc225ac3858b8080cf0d9c1b1805f16fa004401984c916ee180c2688b7309aa283c1ae8b7106d22a240b385dd0fc6194432184b30c96078c1d28067170215e433088091036254448788a70d721aec5c287d70ec21e8403b406786ce0d741b18b7106d22a2402f8b7d00ce20ac008803309922ddc30184d5141e17743f186510966192c0f183af06820e943858b691556147438e8b8509d615541b986bb19ae311499d81411489019e1b3836300be2df4008803309922ddc30184d116e60da454485dd0fc6194425981e306ba2dc41d783a510aa4bfc4c688b70af22e045b48aab0e3a091c5c2403386ce0d741b18b7106d22a2402f8b7d02ce177400884b306820e945ba80330c02180c3038b7b16ee2ba426784cb141e2dcc036828d034e2d4442d8097100e287c06d8013148900ce1b3836316ea0d745b883691512017c5be81670bba1f8c00884b303c60d040418b8101922ba40198a0f00da033c0d3932716f500ce1d2836306ce0d745b883691512004425986430fc6017c5be8067170a059c2ee81e309b2133c5b98b770af21984404884f12a21d840de80330fad033e3f181e300da069c5a892ff012e22dc661857d1489020e008870b12d5019e1b3835d06c62dc41b48a8900be2df40b385dd0022194432583af06e61da4302806717021c2c5b4871d0f8e264448880778b5e137c28e40678c0a0d9c1ae836316e21da41b98369151217743f180110966078c1d780c915d2019c4cb8809156e15bc52280cb16f5019e3e387c90e3e1c8435d86bd16f62dbc5bb8b65017229aa02fc0110ca2192c1b4836706c62a241ae8b7100ce2e0402f87610f461e843bb8b8506e601dc5ba85e70106312c5bd40778966135426884c9141e2dcc5bb828d0cc2183c5fd405f86ce0d8c0338b810022190c259864b074a01dc26a84d10992283c5b98b77051a15e4330805f0f5e1a4422f86eb0b92252426f84e9120e2dec1ed86090a6e1c7438f87d51709017e1b38363002201dc2648b7709a22dcc26a806717021f8c32886430c960d741b483af06820ec41d287a901ae17242e784ed09d211bc5bd80d318be4ca40058609031a056c522805f019e2e1206bc43f00ef0d9c1b1806717020044321864b06d22a241d783a516ea179c03b80d309d217242e6805901ae2e1406c862b0af215f40648b73148a2ba4576812102b2002206cc42709d20da41b3836315122dd42f387e30022194432184b303c603642ae83d9091e2ddc30786bb091103661b3835d06c62dc41b9836915122dd42f387e3002212cc0f1871d08862ddc307933c81af1a2c3eb40d38f520d9c1b18b810fc60044328864309660d745b88341074a2dec0418b850fae30a436b86d916ee2d94304836f0502032431b8ae9023e2912041c56f0fc60044259864b06d20d9c1b18a8903c60d745b883730e3e182c0d0933b0cc21aec5b984cb16ed01de4b5801080cf1f8c37080110ca2190c259864b06c60d9c1b48a8906ba2dc41d783b1074a1c2c5b4875f0e3a1de43d786a90d061a1c3eb85c9170a13a41b98b7b0e7e182c03393030d761af45bb8b65099609c4105867c80cf2dd42f381e3132e20242b884b1148900461b1836706d22a241ae8b71075e0ec400885d50c5218cc2f185e70bba) (ReplayFast.packedGroup 6 0x13640188df28a732f94106432f878a04e419743d187a2191a29bc73f0e72293c1e886210b060cf2295c00704da030a294c0a5232d148e1209316880b0f342ef93a30809147652e84e68a3309047a045138b02136419e410f817a12a4087450f8a8a0cf2276c40b0a0a14348f944cf8a061faa261c2d505ae32420d7c4c3240606bc88544b78bae2bc2204c4b70812284c75a44cd876209c2262d07d05ae415a22bc4571ef105960b288b08987130c15882b31fe1130e7088fa6892f06ec1f741b985623f02087c497067904360dc8a33021e043451744c187962d3216ed2d319b20b721f4c55107d112ee9ba839489730f1483c447584420bac567867708e90b9e17382e30589023e04793f8896f102415a82b31d1d12d62a8849914820fb20b9c5ab02e62ff2259c3c507f211ec83c44b1809e037456844a587ee4d9a245c045089a2d8a244c0010011121e55c9371124d07261488389039111d62ad873a88e3170c02c84470932123c27b84f9028a15fc2fb833c84cb099461e446d817a29bc05f445988b23e1c834850320f5116622c8f810a1a418a22fd02d20420ad47ba44598a0a2ad222bc2b10572417221dc25711a60e52214c21904363972210c25f1e01102e7ea8fdb0a023f3a204ceb917923b5a203c02515a90fce3be8ba687a3190c328855e877f01143fb43bb808a285a1d1c3f715ed0c2600282eb06110e861e58de4873f1ea43894109879604221cec0590b76190c31f88f0872b0f1c32e438788aa090467a83d6870b0edc96792d5053a19fa0e6c50503990dee5e382c486e703643b243698996136405e43678cba12149c641e58f6e23a20f1c0ff1b3604046d585531a6214940f281e102260d9c41d40ff9a1e36341e381e503c635a415880ff106a37b21b3c8311a1e35a464c82b11b190d06029833b80160022197cc1700350cb65738c75063b0d6c4a6430982621c8c39d41018202364a094c12907d90c1e2f9833c860b11f432c41019a1e040441c8c3a8203140c0804301901e20ea17dcc671aa20b12146c26917850a2e1fb8a2885130b6455e40fd889603f2140c12d0a92056a13fc97b18162fe2132cc4707c9092e024892c848f012455142378c365092101c1b50a4a04d20eec2c506664d220eac005038f15440e2c4f9038313d41f78ce50c2e17ac5f8833c837f0fbc39f8623070e1b5c62741bd8aa224120d4c6890de9068633f8f830cf5058e0b181a08347162497a4163835247740d184fb09d6462c7e282b502c646b40de915705aa37ec0c9889b113e397c93888c70f26474458c82070cce06fa0dec163235a06a48ee918b09d606f20dfca5f233906f61f683f11f8a0ad48ce910111ba297a0b1c1a923ba068c27d919d078e3f148c582b509be31ec0b188c914be2ae41f883f71cbe474468c915705aa37520d4c19d238e46741e285150a2e13ac63d84fb035246b41f783ed092a0fc47a08e0912a906a67e2918b0352068c0ce91c71f8a46741e2918b0a2a145c0798c7b020e13ec0b188c9037a227c41b8c5b161e37347648f411cbe23841e88a9c837b06748e3918b09d603cc0d1810724d20b2416c91df0e7e1cec06c874d06a60e5449d4163878a20e445081631af106a61589100834b0ac444741a3a09203c40d0d1c7033b02948ce4193a4d22f746e64191889a33f20c4c3c9211d060628284e525b6333a0bfc235182a4fe20bec6211905057e22a8b2082b30b5c9d7414b97860b941c7812c828b063c1c28194828313d42ca818882770fe410c817c8243112c628411f88f6516c4b8411b88f63be2085c4550482517a07ec47d16c503e6383891d1bc903a607490750aa6490a074c5510aaa41ba06dc2350a6a23444b08d3a81b30e4c57740d78c161c9206ac1dd03b6034e077937a819f0e941d88274819b064c14783a504e9032e30b84ae8193012c04ec0431d85020e02580778b5a276a036c21900cf0b5c596405f9f26405c84390cb216621e484b40338b020cf2017c29d0cea2d62009c29f17b500461b3836306ba0da41d78341074a2dc454481e3002212cc328803316f2178c03b8013141e136c26c84cf09aa2dfc5b98b7716ea1f8c1e6802f01ee055c0ad80c9001e00b448c8b3911b21994205402f86ce0d8c0088013141e13645b9803316f213545ba83cd09b62dfc3f183a506820ebc1ae8b7106d22a2403b85e30c8612cc32581e3005e18f445c885f12060694415850f02ba2df426f87790b9900be1b383630022004c50784cf16ee13645b984db16fe0da4544803316f2178c32184b303c60d745b88341074a183c30486030c222e145bd8b7d15d21ddc55587e50fae1f545c08b6f0d721c7417e866106da070497e896705024bfc5b281a5015e0332009c03300220d8c1b3836915120d745b883af06820e9403380130c5e00bc5b984d10996135c5ba8b7716fe01b4145860f0c12180c146885b170a2dec5be88070eee2aac52d87e51702025c5b782fd019a0db40d1402f874a0d041d7836906c60d9c1ae8b71002200cc0338013151201dc5bc85e30966017c06681a510b2216c402890311da020c5bf809d16ee13240178b7500da0f3428784590b3601244ed409d8022190c1b18367074a183c30486030c222e145bd8b7d15d21ddc5558a6b0faa2e045b7871d05fa0702041c34106d20d9c1b18a890066)) (q (ReplayFast.packedGroup 6 0x153c0e981ec853f0f141e3919508e21eac25a86b904b20f1426982cf00ae1274542868707d602fc05086f1053e19c40d044d388e212d435c8259041a028401783ec893301642e18447159a1fca238c7ab096a022424c86bd0d82278c3d0849d0f461a341a785c3159a11c21a7c3c5069d12663d584b50d7209641e284d5059e1e84269820d0422126405087a3038a1a340798a0905862e944ec44d589aa1eac1e283c70d1a465425a86b9093a2a146c4880489ab1eac1e283cb0f421ec454244b587920f1425a919689a71a2c12c83c5059e083405083ee89a3127454293590a8912d634583c5233d07be0f78134883703c40f643e9878213c2044c3c9078a02248cb40ed8536135403e802301d90d561e283c71eae3d7c34583e91eb61f447ae87bb1391022621e808907de1e821a8c7bb011d0d3e50482c313a90a6635d918281ef03dc7de41c9896a3502044c3c50d16467c04487cb078a07243dd91a483931e841e283cb233215448d141a789a2106a044c3c5078e02248ca87cb078a0f2c34587b11b11022635f89bd011227cc2698299258d02261e2868b0f961afc4de87c1087a10fc4f289eb0c0602240e4919e811327ac1a889f90792022414789a504a201740d389d906b2093a0d3c3550bb6059c1a78599034d1afe3d087c70f7a0f141e591991d7e152c35f47bd878a1ef23e3c3c50f8246723dec24121ed1afe29f85d08d77350c84f41c98d760722321c69313710a760ca8b8d088d02861e283cb233202843d08553053917f602b85fd067a111c2e884ad01e61f1a14ec3c5207d02863d083cb078a1ec41e291a30f960f148d281070f56028414e86bf0f7a159432192c68f7b028414e87ab0ca24b1a35fc29d0f561f04345802f26ee0faa050c0a10f45072635f89c881431e843e587e51b12041c3d5854b0392170c22185b3014107262a581070f56072407984f70f7a10f43f9c49d08e11ef602c84470f5f15d41f541c98a96041c3d587cb0392192c24780a18142151602b846d0a260faa0e4c54b0a7e041c3d581c900ae1274236844707d60a6c01885d101d9072608387cb078a288450482c313521ef44ec40a194420724050854507d507261e28291039209d4139897f141227644e582d90f5d02863f980a10f7620164f986bf13c902861e290c501423d6a3f9c3c50fe51ef63dd87bd21891fce4e1899d1392269c3dd809f1eb51f9634587aa860328941808af48fb3258c4208a24814306dc4d5899b0142269a287c5570a1d1f5618f93188f971a343d547c9944a0ac441e47c788da03b4a0c83a927ed1f1610d80668f831a1c3d547bd836e3d6a3d8c55123311ebe8fd87bb23e91eb616189be8f570f241e291968baf175c60647a387960f148cc47a1878a0f1c8ca477da82a4a7c98046c791d21b1a0a0c551028218ea3bbc395090a516a208cce508220fb23b4c45507a51d761958fcc8ddf139c9738a248ceb19d4377474b88aa1d123a4c02b06d51d1646183d28bfb16ec2fe47298a062c1a392c3c5117e0f4a391c50d06fd146674385191e291046208833c8e431e8438a471f8052163c212470d8e1a29dc52592448e1b48747f08181243d1c2e29a8d0a84531eec11445af8b5e31a494240aba4d611dc055460987921822149c04908fa1682055c25912f500ee001803b006a02ac1498a028d97282c2fb81948c9f13d427c8f8f02861d3428a86cb0c9e105c33c47098a4a2fe237bc52d072a4b6c61946eb9bee0652374c13702591b9612f871b260e30d236ec5c50c751b6629781168da70fe460744b98e0e0b7e1b682fd05bd10ce1fc84b8865f1384219423b88920f147b2860f00e608ec1e68199065e031404a46cd9c162ca2363c8c927710cd61c180cf066915ee2bd81468d5f00b409646a980aa030a26cc02509b203b2142c3a905091a9e10886a707dd1a8e24f833c8d3b029487e46818a2a150427842a5863e05fa08acd3b12c6257442082a50229189e1e586268ce70c640a9465b841e084410982590cb5004600887b0850b0a6c568406180c20a149d84667924e34e49a746619442075c31283ee86330c645dc43b3876627fa32dca2b1a42295a323c21116122b6c1d482f08c6f345419581b08c6b0f240248db88c53086c31446338a620b6408b46298c522ca2318c4770a5518be6808b288c5724fc3634629884621d2313cd791a29187e0258a168c370b24582461785ae2c8a308c7b71a29183e6f888351b99182602487fc8c0f2514364451d8b4e1472302c67f24da19e22ffd2d90cf10b3e1678f368bfb16cc19e45ed8896334c1e984fb07e20b721c6d40505ae084c39487410d01050e3a68f8f0e760e340a145e78e2a1c642c494308bc7012412f894e8bbb3abc75e832b1da117561d886711949174e07f81e307dd173614782930bf5171e13382e705f516c61758134883b1d34160867f09ae10722d7c21f03f512de2b584b68b430f1c83c459b879217f2276c6fb09d911c6079847086cf0f1c1b34181879606020c8c04901f903ee022819081ef03dc07d424381de090a1d5c643075513be1e484ee8b2303c432d440789a2101a1bcc0ef0fe5035e1bc80d68b0b185c2f643df81e20f7a2bcc4a707d50fce1ae83f28aeb161c56945718c4e354a2b7c1011b5503fe07f8d9a8ad30f1c38643638e9a1c4c1b18ffc8a8b) (q (ReplayFast.packedGroup 6 0x20f64af884f0d06154469f883c92bf257c41ed0a3213642ac2a882b3107a1e4c5928e4492bf1a0c8518551028618ea245c48b21392566120891092ab18bc7c8482582422092245c6850916420c85089550a063e324aac767214d0a2e41d90dc811302241454229811208a2314c0890c5125460448aba8c5f0224317465b8112196a307c0890c1d0ece04483b2929f02244c2494d81122d1a039c08900e507a604481e892930224521494581122d5249dc08913ed22fe04488be926b022462d407f811201fa0bcc08902f11dbe044876e92670224a25493181123dfa3edc0890fb524a60448db4924f022470e491d81123a7248cc0891ba9245e0448e08922b02245ae491181123d9223fc08908fd243e0448c60921702244d849078112275a22ec08908b9240e0448a56830b02240c24279811209e2480c089177d23c60448bd091db022467748dd811225da211c089084523660448e7a8fe302243f847ed81121fb246bc0891c35230e0448df0916f022449848b581123792457c0891bad1976044865c915b022449448a7811235e23fac0890fe921b6044886c913702245b0489781124b2a417c44d1bb5122e24590a28f9f10ac9de448ba142122c3e7882e8f1b0224680878c905f1a24342909d214e112c852909f215211eca1e45e38382429a245d0a30bc6428484187cf0d1220bc84e844b213e42ac84d90a9056611ec388813b1802122c72247cf8c5a1a14853909d038315441ee81c10c75178e2f190a28eeb0aac63545e38c5a428434286890afa420c853874d213a427c7c6909b2152112c23d8ba31c8a193c80882d5165a084c160867f0dc2135c1f887450bc61bd4a1488871e220ea4258464f8aaa03c432784f8873324fc1cc457d8e9a0f7c2a88f8f0e761f3c3ba830b05d9130e2be84c290d3084c58945cb8a5a172a232c08908c9219e3c985250312514228ec0890a3921967cf88638a0610b2430c7930a4a514242fc6532155217626f8ae510b91476296851c90bb02246f692d718fa3e2a316c62d2159216e1fb8a1d18a107ae22581ea90b30fe42cd48558aa61e4a3fec0890ff918b631690908acf02242b3484f800242d2426d09f214e081c225821304320f4c0f58e4507e23c4433e887b0dc2221c34f462da10621343164827a152427c4138eaf08f64a245568e44909b0b5c84d462d8112426c1e4862c907b20f48514849889a0efca048090908b30dc852483d8d82404241dc501085920be34290a6905b43643888f9689172d8c245882b91f24a247574827a4de42a235fc6bf07d920964448f928f1b432c867878d2165202e40585e48d83154c360481b84361102405d2a92561202616b8440900f08642204805825a2e7c09847f38a621f623f7d27711a11f663ec859e8d9f0b9c66a82c4852b0834160874d052a1b3c0d04347811224c46f283c510ee246c27d834703f50476116841502391fa628082b3147e1fa23f2c089041a083c12c82c904f2355c7bf47d18a5a36023e5c213041a083c12c82c914c11f1e0448d010a451f0615885031a551ef643a8c948f431d043d044418112110219cc08908aa0ce21a4c3f906911866078884b05d613e439f86190efe50b23dac089117e2ae23d8c0891ac51eb604482190c5d193e32787ab8efe3e3a3d1c0890c591e8693e927107c631fc10340f9811203e23a3cd8118d22a3a378c089150e4b42360c0f103822b3235fc45b07d51af63bf87368d7714340c946a389f63fca34cc25106d51a5e1ee80088d2b0834a1482c08d2716d44a9467189023be20a0c44b028117960448dec8b17355c2e545878562179201bc58b0b0e00da183c4c9060d19962a980f109e5190e3a984190cf10c9619280368c270b5c16a90748bb7169c1df40338c2a00ca2ddc47b0915136e3f7819689a30d5c19b44bf8432390a25ac089164d1286616935e88b714fc24a44058c461f421f3c7e105660abc3a343cba71a0e521e4c2b11f190f1e1958f1087270e4c5d684a1167d0f160449468825f2814097435581e603c454e887b030e19243208d910b1623844808a72869f462c22d90a6853f02941ee8001241907860448f3083af103c19e408987920f140449196826b032c27c40cd8e6e34a439f40a184720e9ca13409f8ab604d2044c3cb078a466404487a1013e033434680a0819b2a1424e805709d2111a050c09f0d1602842fa80cd019e1a1c3da40cd81121e8424c80cc814302243d084990142033614f83c514121eb2050c68701421b541a784b5051e1a2c067824e8143027c04487a1078a1a2c13983ef014213a410780c70712033413a8295096a467204fc0890f421264345868d03c216ec2d984d10d0e110c1a783c7013e09cc1f783eb014214fc107833d0712135c13a828f0969027e3d0868b0112126434681e10b6616ec2688687078e110c9ac834f03ae0a7c4e089c3134e271c34c8693136627149f484db09ae267404f8354878f0a7c1e283f3174e033c50489be869f0f148ce41e181121e8424c83c50d1a282416189cf053e26fc4e883c70d0e176c278849d1bfa1b5405083e7173e27641a789af139a26a43ee8613097e15cc33281e10809176e27b8007088d16660678336896b022425a85990d2a1a644ee45998112278434b89f089ab0cac15344d389221a8a25ac0891376190c4db447181e2) (ReplayFast.packedGroup 6 0x465a543c68d13e6178c1de8a79014a03bc7dd8a0b207d29e6052918094af01047614a21a0ca282c7f347a18092010476e45238a5a0b5c45687a1104d0ef651085231e6e295c34689f30bc629e454383bd1e7a507c27d8ef105621ac47168c191e022a2616a87a2950f2a1c0288f391de23cf419d86dd056238b430b8f46877b3a1c79e8045089a0ef4a0f4a879d0e3cf434280450d8e3d0253cc8631de1288651085238d1a148c539c3b3232d148e1d9852294df3f047e581df1f79148e34689f30bc6148c52b8a7105621d846d18da70ff646dc9fe8525061e39643a38617234e1b748e047fb8562140c5378875113e2ca40fe8217042a1fea538c68d1f7d29be46392db07ae0f542718a7109c91fee93482a705a20592291c3b30a45168e0da87fa8a47295c291868d0b4629ba538c6010bb215b425e8c0c8b4701fc43a82b103fa0904197c68523750a4e23e8049085a229c14985a311d20f341974a6f87663b0a4ddc76f208d148e74889bb00fe21d429189bc93771a347df8e3514de01fc43a89bb0d2226f2537c041114e23a45388fbd08fa29ba538c8a711d2095423b8a6f952a26f2530c3b323092976240897294b7218c7e14a11a30e507c27d8a1094af292c5244a5194924604527c8631f71292e1d98f3494931a348c24a438d12474a519c5a9009628be23d89da94273ce47168a131e8d28ae24093609453029491e8001240d27a61fc88a713d2232429293ff103d28863468f3a943f012c5a2463b9c82164473441ed83da13d20dec5510c7606f427a865101965082509c5510f251b9624086e494170ac43b74a078a4a0712502c2b11275257e23e895e9407012c2b442038592080a4fcd1970e223efa4fbc48504be0e624f9c68d13d6187c79d49f19e7627ae02381e093cf149469e93f493cb0fc400e49e38d12467a4f0c24108aa4a2c7df49df8096011c6b7417984be05e24eecbd70fd92766084903e93af4df40438ae68b270f4c1eb83f109f6164a4eac2130dc20b024e8c68b2151273e0208d7c939b1a2c88149cb868239224e4c6852201271e5948fc0806f037401b420588ee096410249c5978247da4e1c00b014a2f624e0ce530432121a4dfc2d7127526ee7e189bb1f8926f63428fc49377086c64a414f8d124722097c14f025d26e602180471d0d26de1598464936b100c48149b3801a00224d8c2410dc6281a494c047125125b602386f08a9b15344b684f08dcf08643738c40935f0c7c46e411f87fa047a0b2c34502c9161e09b858693570b6413749a984be30f24d3c31f112d007e1fc8aad003e232a4d2c44d008a20aa452c52d114926761d68aac933711ec4af499983a62b1a11cc3190471265616c87a28ca7194c32d499397261ec24c8c2d91135183ea0b839485730ae430746cf8a6251421c2c2d910150a561c28c8a844f0a543a682270e421b3a4c6c26726c9262e296878e930b01242c5c58b13b5224615988578846224236ac22d158a105412a86d50cf919d62bc88570cea34ba4bbc44d1e5925be4328c008bc7178c8418967a13625964328f8c92ab11f44aa836692bf2d0c4aad3a513b518662aa8618914b0eb498048a389f6183a338c0490ce1223645288b690cb0ac43d8485f81ce262a42ec0491af9213e3048890909b11ec6f54169845a05a2422d3f90846227a41ec7fd12c520b61ee86c6904f3384456424b84960e52412c04919c51f3e16c893a8f1b42249fc476b867a103435f471f8aa234fa329c2c90f4518b651f865c8bc7017c848448b807e0782239c2d512310eb693e88ac860b097c25a42bb8ffa2cc2145c47b021109be15887a280bf18b4245805f04de0aec32990a10bc60c1414583a1116e1e3494d83ad0f9e0222182c47306090aee13782bb0ca7421486190b10436255215dc62d00be122c13790a110ba42bc2d384730742179495c92d718fa429410d8b0d104a07e4a2885250696086c32e92a5086e22b493886fb016e110413d82c9048a1cfc44687b911460aec4a444738b4e22b42f2927125ae31f42398f99162a3dca239c0a50c9a088423b84cb0cb200fc004871f08e60b2442245e389be2b94329908c84df122c02f84df0c5a42843b58b030bc609bc86345e38bc64322137c26f1f211dae245805f0c5a42843b583052142169c42f476b90ca178e32e88af25b64bdc37e945109f614949698f8f0f0e1ee43b543059076439a100c0490609017e02f909c83830ac4934405f8bc6017c84590d3043642d445a92b916523e5a02fc5e3214208043169083105a070441380f100be04848524827a13e2164413482da142436c85c885b115a433493886c115f240622f1d0a1040218b42f1908b21aa197445a88c7127217b441645e38402178c316482b875a315a2f1d0a12106178c45688b5115e49c494d893911c6429c3b384fb1096213480882d52135209e45788e3116a4a6c42488268d8f229c3634827a77220ac7224201891618b48418201104e428434190a5213e42a40f8c47b03e1209e851855107de0fb41f886831a821d04456891f214a086c33746e78ffa2202100c62d0916420c41e86830bca4aa4851820101e2426c600901105623122100d0a1116a4ae445688490dce426c85582010f051b9e3a68849115a49f4938909f2152209c3739300840349c493e909f2152209c23d82010731)))) (q (q (ReplayFast.packedGroup 6 0x14a418a432f808a3b1a18ac315065e086c528862f1f750c5619786b1062a053c43181510806166c4de432f803e466c19786b1862a294400f814f0d1a465c8dc8ec325123efc72c81838562140c0c14667808a35f218ac3bb06290cbe00f8a5a862b0c54346919714fa0cba307cec7251239722bec00b01ba2a42291c52d0c1d11ce00f9188862b007c34691b88583269c7294151925638d2088cfef00023f92080ccdb1c2e0f743428c84803f1a340a78111003e0b04080861f0bc603cc1dd80ef000a30048cc90451d8a0ac439482d501ba2c741098aff152224640a88353062a3e148e543cd912a098a0b2c04b0fda20c423d882b13b616841e68b10806f00dc54e4101822211cc16080a50ec204046cb81651f7511ce30f801e85830b0400f81110d1a11cc50f8be30bc511ce8c082c10d1a044400f84730bc603cc8fe8685053d11ce3db91830f2e1a148c5446f81e240f2205c04b13b50ed60258bf4858329e4088401f8d1a04441da8a49003e46dc8df80f1208611cc7df41a98d0a04f68cb83dd2375042e5c987a2803f102c1da8a4902221a34237810b1cb23efc6d18da7232e007c197410b822229241da840b08de053c3468523000a001c0ae91b701e2470434286891f7e465c82191bb05620b5458e8213027a316416083f1082e042c0d48ec30762038c2fd446f829e1a3416b857d08de39645978fbe8afb1a34291c5e301e646da237d1b701e211ba285c92d113d11be16b8fbf20860ac4596876f0512084c02189f288170ed45248111029e1a340ff840b01e2469c2be8613238211bc4038e5888df0b5c8d387930a7e149427581e30f3e1caa205ca2924490ed63468529022104f662c813d05810e6e20584ed0a06483a0f1c54b0ed504ee0cc82d527ca1efa088c1110276148c9fe941f0a4a17140ae814f0d1a0e6c1da846f03c60864102866705aa142c5968fba8ccf40fc7bb82b10e8d081602a81cb26fa2b9c19680790176081405e41e383c61d8471a8ca302c911be0a7813b0a461714a0f928927fa1494088868d07360ed40f1815d0ec211bc0228e9119820592237c523133620744f143df956e0f3e0228ad4876b13ec8c083b525121e6472943b589f63af4022882e873713ec8cb8fbf230a0ac43588e59061e3b0c196904305aa0ac43b78cff24d201a4970432d95ce17dc196411188de21ac0a7813b0a4611bc33393fd283e15fc27d85c509be21c41cd86dd07be00549ab854b172625ac00683cf036a185c537904f05aa04421cdc219232a3ef415883b508960e6a438d41f09f6395434287671cbd21ae09d852327fa053c187886b052b095420a829490d7148c3fdcad32329199e26f86851422462a237c52309be1a348cb9185234e11bc5634549808a3a82291c5230a92199c8cc87298d1a396c10c91b71f820ac4594861710ea21c44638925239a1a148e38cd30bda27f2333d1870a93148c09d814f0e521fec72a82191f762cb416482d505ae40fc8d181cb17f204b4292854902b6199c18a92ad23411fee39491808fd3156c5fc47298a4604ec39487fb10c626f442c8e348e532bb4291886b0e52218c71a82190fd23f243428fc51202201c32e892505ae231c4f0472990c63ef2291c13b0a4605743b0856f1f7646046cb81648a4704ec0ae87610ade148c7e08daf230e059615888b50bca1e8c95c92a905a20b2c59481fd054e08540b245238e522bb44358863085a26f453a88b50a464a6c49c89e18bda3f2a435ca4f15d91ca6576814f0e5221ac572472995da053c09d872913c1227676d8ea5113a3b8a4f0c92b10c627824d3d2891d791ca60228729230246547dd82b104aa10543c9876f08ee149481f8a97039608842ca935f134e468a394c045089a1ca47de825508ee2f4a576c13b0ff7057434687610ade465c8c291b71b4e1fec7df4ae5a5123b124f0d2891d7d24ae9448e9090d74664022844d1e5a46a209dc13b0d1a178c34681898c3e465a09dcaed10d61a342f1813b0096266c36389e90312012c40ec14f25122b920c4ce610d06397a09dcaed10d6062434685e3029e0f6440e89e11b9603fc6d38e5915de1a144958fbf003f086400f82b1165a04ec358874705aa11442ef850719352bbe613861693c327a472c481da51202743f6881d0d0a3b0c4f091ba95db1a342f1818915d3187c8db40158d26005435f486b8d1a178c30f886a852b1afc2a885b512a60a5496a4ae58d0a2b543638ec895bf1a1436391ac95ab229c474844d086e50245834ad390923b02435ca4910d61a340c491a7158f39648db83df2086280e16a880690d71a348cb8a49031211be0a7868d03fe46dc8d383df0d0a1e4c944904323761544761825108de0b54179824108aa2e1a0c4c68d0bc6062450181890d1a178c435861123292b0615392a90bc92af66be804325123b0a0c4c1890d1a2af47df87ad1cb12af60a7868d0bc64a24761804303c12aee297906a956f38fc9448ea0956b3eec69b91a083131a342f18fb9149246042d4804b031231f24f9c3f110f63b0a0a7c14f0d1a27cc2f183bd01de03cc55a8f4f1dee3d8c78382b117ce1dba55ac3bd014a053c79b4a87a3723efc43c9042829f1a344f985e3077a2a1c079814f0e3701248db414f97c603cc3fe888115561c6c0a74aab81de37fa543c68d077a02945438aa38092) (q (ReplayFast.packedGroup 6 0x16b42b3917f11ba45e2239c4a718da40cc8ae884521d106f607981bd04f305940e281e38a7e078a0ded35703aa06f480e90f321e20b6448c8fa0837b4d5c0ea903322ba0e148ad4095812a11d42138472812b11d404a81bd04f20ecc7a8427989261544251852504f2409c78e9143228201243944279892e3c2483f90810b1e12046b38278892f125c02487ed11864ae4954866a894745147b6885d2469125e7b582051ed1124e21383ef19ca032c23b842727f6178c0258083228a35f491a4475812a1a0c79f919b104a47421a8c32b131e0e5a0ded155012b1b0404a8f25012a06f48af426b81e6071a0dec1bd012a109c13583510bc60cac277903286a303cc1a8435f85b228121a8c049229a1a0c29c426b812a452a0dec095084e06f42f1804b04d506f621380f3037a0d447938eff1e263ccc16c87a305623bba1a8c04904d743a46be914c812b109c2c880950bc5076e2d68350823b0b6448a40958096164404a855307de11dc08e8077221104762a983ed07e20fbc3c9847519ca03c447e811d04d6128c0ed81ee823b11dc21380cb0cca13ec08e83c5234904761cb88df25360f548c091a311ce467a04ac09521ea38848848f1509de407a04ac59107b2109c26f8095023a1c742a88c6d19ca124c34186a7149a0d7c1648f450e0a3cdc79a8f011de21aec50944938e3e032c2a684ae823b04747a48f471e6e3cd42d683dd06563d0446e86831e85047626f811d0d060d7e1af91a507ba47821afc35f07ba16dc824435f996e2824277411d809616bc2de85250b5a125a04ac04b038e02547a48f471e6e3cd478080eb86561e3204ac1c50a4a071c4e98591084e16bc08e849314d21a0c07584ad0c52254c28b85f10bde1c641af809500b626ca314c04b0c521cac8c9889123d51cae025872b0b6f245c2778797069d16be02585af0b79164607985910d8204745348165027626cc01f85b70eb643dc8828eb319763e8a3adc6290eb62e4c427475b9f72463c65d8ebc8e5740f4448904c8b6f3cdc7a28e8719763bc22c8c0f3038e16dc87a910322123c548838049084e16440e2901f0a4a1ca641e8d3a8b6f16dc374cf350dbb219477845b781e6109c2db81358aa60fbc67281348b6f16dc2de4629a30222448d045bd809235f48d245b781e607142928049038e16be6be91812346467c81f82d90b3e108c4b1458fa0fe24c48404587a3b2474c49891d68a731b1c8ab41bd8e3e06f2017c02f0a7111ce2a98ce526b203c409a43218eb64f0ca15416581e6059218ac2b112ad081616c893082cb16dc4a9414f9db225dc8fd411d823a1b5209dc05101e618fc0d685b7028900a69be855b04420de4014858f048503a634690fa813f007c87b4037800a00da038d0fd003f007c346809f237203a404f8071003e053c09d81650b8a4ff4a0f80f30a4a3f0c18a80450c1e0864596820505aa411a0b2c13b01d2027c00f868d0bc6012c0b283159336290a13fc555109604c427d8ae082cb01c4074809f062a007c13f804b0ffa227c7e18a431bd20b548cd8165054509fe038809f003e0c82074c09f00e2007c0a7813b04fe01542e2941f01e613ec8d58fc3159a0ac482380e905aa01140c9860e84ff04ec04f8071003e053c34685e300961ff43f6887510623f0c15889bf137603c48d58acd0aa6071c2da85bd199613ec9628a8f076904ee04f872a81d3230c41f87ed1062507c27d93fd0a4a0ac44df8105027603cc83886dd2101027e074809f14e103a610d814f0d1a03a4239827f0c3e1daa239c27f01d21a342398acd0b8a14a630f85e288e7027c7de427f813e11cc7bb40e381c602ea074c09f062a3f0204fc72908e601c4346809f04fe14a410d8b2910de49f43e28b2d0592161c29280e90aaa4aac913458789ea04c427d85868a5301c400f868d150d09fe3468315236e027e04f807104362ca443a88370f8a0ac43948473029e1a34314804b008a178c2e293fd283e149427d810503322b9c8278ab70dba16bc82040b785921ba204fc68d029e0c5403884730e5214a42f187c504362ca482281cb10de49c493e8b2d016e0b2412c91cd013e09fc8d4472988e60c546768071062a007c3468729236e03c4543472988e60c5434687291556178a394c0710a53012c314447380e2007c3468107150e11cc0388af910fe4aa4440884111a60b5410d890710f20c540a7868d009601142f18fc10b8a4ff42928117036a4d7c18f93f91d224a2453792851c6911ce0388107003e1a34543807110f2086c483831500963002038c0710d1a14a407985e30583372c0f041f182720062038d18100e2007c3469185231207c4344918c843b3afc9448e5480e314a42398071029e460c39482c11d7a4a1c7dc81d52302087416d91908e5314a4346846fa30a011456a918080e30c54237903d0e5214a4239821b029e1a34038876b8bc617149fe941f0a4a0812038c0712302053c346918500963af494489e91ca501c60a7868d00ba1dac8c0804314921134038476b8bc61d1e2e2832d283d1cae18a801f238911be23791868e5314a48c186c1207914a618a9186876b3a049448ee8862b0ed42948315003e029439488791f7514a653c8314876b14a418a83b50e56086c30f862f15f51cae18a801f0e5302948cd43b5862a14a41da8a168d630ac415d45298d1a) (ReplayFast.packedGroup 6 0x1a3402dc8651f7d00ee01d918d00763cd401d90f50076072403584df00b6044c1e3891d18350f1e12f891d096a086410d937b2026391c42a90b68227460408980f307ba247434390b88227044c1e3937b038e42ea1e3c25f008e24a43fa86e708ee071c90b82551ce1016e02d80f313d6424a02dc9eb26f6424a01dc1c900d600ec02d89cd1e2a442487483c70196247489e43c784be126c19592c905ae071c88341e9808e0cac0f4405b839201ac01d805b0c360f1c7ad83dd0d0e3dba1e3c0f309be198437283c71bc60aec6fc43c781e60f1a372cfb505764262330d17d123a439230dcf4323ce45649bd8539078f27441c8c04706561f6a02dc1c900d600ec02d80f301e20e447a4861b07ba198445b88a1078e1ecc77e86dd856213521e3c3c7126519863438f2e8c373ca478181a91de50e4602d80f101e60724035803b09be0e4430d86610196247480846d785621b461958ac08cc30f74311c68722ad186e30d80cb19b60aec80a461ba12a0aec7d744f386561ac21c8c0f101e613cc1ee839089e745b483684f3219112fe12f8945096a0b5c25f44f385aa25b20e4c06b039243d430d84f31e960f743438f5289e703cc84d804709e5186e004803f09e735f48c041c989e607243608f0089e713cc0e4806b09be186c68283dd0d0e31da30dc4f300d600241de8aa48a731b0482544f38392016c26bc4df10ca33b21dec47f116d0cd6360903e839301ac01d833503923c8c78c83bd07ba1a1c78f43bd838e4dec1de8f2083930cd4083806b0076135c079866109e6154463681c908860b0c27885170bee00ac382898689e700ec035833509ae13cc07985390aa7219477d453985b2219444d832b1dd913ce7af83dd0d0e3dc226bc1c726f63d247a383bd85b20f1c44d433580d600ec02f8335077a43dc26b83dd1999135e0e38009007e2a9419581e9220d1236023832b0ffa32c40f482b120150aee158804706560aea1dec03b00d60cd41de805b07ba12342a88c6d08861a1c0b184f0891b137c4b7840d808e0cac3fe8cb103d228621dec03b00d6041c1de80f30cc210342a88c6d0392110c16184f10a2e17dc84e802b17261d92206ca092346427402381e8877b071c9bd8009141200fc0f491a2866b016c8d283dd06690e4634391e0866b03cc4f5868721c106a616a826e82270b6c4a240cb85aa2512040c7fd113e1f3c9fc82b106563fe2035c08100d603cc2f189df03c1020601d8009007e020402f811307da0fbc67283f1019613cc27d8179232d044e2a990428103017c8c281c7140e1ff44b191bd238634ec8e0406b901a178c02f89f080b7122c004403b8d1a06a4089806b00be071c0e286c10012149401f805b1e0a3d3478d8f6705b2020477a88d911de38bc109803b0419016e004806b00b6507c27d806b00be1a148cb8ec31aca46ea0dbd025003e40da035c68d00d606a602f81a88227017c089406b80be1a340358113a1f60ef48a8406b8d1a017c40681131e76178c0e2854b0a7e149436081c700be06dc8218927091a0b2423b8211284e0fac19a8391081a01aa246c9271ace1fd20dbc52500be191c8218927059202866a880a1041d044e346880d0bc61b0402f90431e76002401f81c50a9614fc292880d036e249c3f882c9264235441088113066a244c09b885f00d70f0c1e0806b0f09020618c808089030ad487843cd9f420acc7db436fa33646844a791a284d70cac44b41df865616b45994179917e0f52054c6832315017e26b805f003e3c5402484d704d6017c00f842702f215440ef86c10bc602a4810902b08fe120412f86f1128e186a054c42703be178c024801f036e235c98280a906de4442054c049090202a21b7c42703be178c00f86e5220505e626b826b00be007c024817906de40bc8a38a5d15990dbe00f90f500920b5c1b7417989ae09ac02f801f009205e416d836f8de2440a0bcd11302f2451a1a1c27d06de0bfe1a182ff079909ae344805e8283414c0a0905a80bf09ac02f41f78aa214e47c7405f94960ecc0fb8f1509ae1b0402f821b116e21dc4018b2915f23baa131c5251261017e26b86c1115a257402f8f0b1e1e3c2478687bb05ae1cb4403862280bf22dc26b81ff084e0b540f087b7100e1e8c022805f056203cc714830f1d0907de1d98f1507661b0434186b909ae22bc4568925264249c478082d5091a081c935889b0f4608541b7826303ee224c56592f919ed19ae159866583f618a695c88b48c4714943c98e2a82830f740a045d58882086c87a45398aa20fbc672853884d7135c0f081ff084e012c135805e8b9b201c87a45bd9cc224c473345b7843e0d1a2d7c04500923a1a2c8c0491e6d163e225837e8acf0f740e28525030a1c04669454d90ca3baa29cc6230dae12ba277c5ad072e0cac47292a912f21b4226bc4a30766135c79a44e9915e30243a187bb11e21f2c4f344d78dba3c52261d161105a1a148b144a387663c9224bc477072d124e3428ce3209111d62a881c719ca058c1f442278d0a089a0e4c68b03910a16148828488e70ec42e6432186421d62205c4d70ba90f46025901a85fb13a41e841bd85fa130a04ad15f012a109c0de85e3009616b4195847308ea31b423b840a88eb11d419585ad0096102c23b83ef03c6145c70f88c288eb0cac2d6847521de237487944758656))) (q (ReplayFast.packedGroup 6 0x1a1400187e7237a42a48cf83b923b505ae1a7816b207906c647e8003093a2a1401d82550a9617f20b5c34f0362075c0b5901104f20dea1cfc2f1039e065a1bdd04f20a2413445b87e510ee084c3c1901e83af0d3c0d8816b000640448279051207e411c02a80f3081e410c2f289710fca22b44b088c70426247c274904d02ca071422d86bf0a4a14fc0eb8b6707e22d7c478836912060f5405f8741039e412427d8267073e0dec38b434f83620d3c21e849304f2154a15cc50d0571154e8c99191231e1f9445b821310ee366487a4493887a06c41a7840f01e6464c8c49181232246142f289710fca22b44b088130426247c274918f02ca07140eb8e531b863ee221ec34f087a23f413c832102d20dbc29c91071cca47a41598bb7106e373c7e5427981e609e4001418585b21e8c155865d118e000c0798165038a1afc29283f1030a37841ea443d887a0f0c883443d83620d3c1b785390bca258416c80f30d72000c0b281c50d7e14940eb83f11a76161c2de85b72211103e079843c86fb075c0e2434f869e05ac34385e2869f05ac0d8837d069e42f485d90b721721f942f2865b04262584164890327aa167a1bec16b000623f436a85e3093a00ec4d185fc869f06c40b58003069e178c02b849d150a0fac29f854b0a8a11b42d98b5f01ba111c012888708921a5c476919a869f437c1a78990836306c40b590110d0a1a34a0f84fb0cba231c821903f19a641220ebc54b0a7e000c0eb86be83c71b6c9af41b18d1a05ac0d8918521364604a0f84fb0d0a163c8c541b18d1a05ac001837d215a468c8e0805501e64ff42e2941f09f6103c342801503c6477c8f485f719a63f2c0ca88c9056a0c7c0d8440fa3ae441c330941f09f64ff42a5853f000605947e586bf067a2a042078e6486fb0b64346816b1136197418f88c70006178c02a80f30b8a507c0ca84fb0bee0dbc60886be82d70df4249816b208640f4827905106561eec2d6894889270df40b59043207e012c249437d82ba000c02b849d150a1a1c2a585450b66111c1be84ac8a9b47ac6fd8fcc8a730b6445b87a311422e4c7d18dfb2209076e8e189771da105ae0b581db220e14868c883c390ca3f2a0edc3c303b6372c6be90f483b71484710910903b643ea290c99110ca1d7225fc44d19f610da245c0b300790f0e0ae8a09234a46040ed919682d705ac342837d86de0f74880918b10ca3f121b7d0f71f760a56432918082d70dbc0b59107238246445c9804b10ad05ae0e2852506de05ac0c486850bca197425f92a9107e0b649348b930d5a28947d1416b800607142929289052a05ac1be91e9220e47047e58a931d9d0df600181c50a4a0a540b586850006071429285e5116a1974954896125360df435f864b0b6a0f0c2fa848b097f46148c58dcb1b41122e16c93f90faa1cb21bec3f1081e0f5427d83c286df000c34986bf038a152c0ae845b0a26122c236416b86de4602047c32b0ec21eec9fc837d011e227c0b58c3e89371eec523437d85b21eec580837d17ed123e96191a2891b0e9c3eb43c780823aba1c8c319261507de0208eba83933efc15a91be80bf108c32e403b891e4efa001c05f0006352402f80030d1600ec79d408194be3efa01dc03b0006017c34581c88077000c345805f0076020487d805f03aa041c34591c105b23efc15888ef0f9e0104761800b02763964534821f23710206001868b00be020487d40cb8d1643ea040c03b00061a2c02f808105aa03cc004803f184e24ea040c03b0006017c345915101e61a2c004803f0ffa21d444f8c27111d00ee02f80030d1643ec001868b0bc600ec1c8801f008e1a2c02f87fd1102227c57c8521249e494c0fb808124a900ee02f80030d16178c02380cb06561ff444f82a9054e0b2401d82b10aa21a9c7d840cb80061a2c02f80cb0d1248a41ee868324a1032e001805f038e00ec50389268077011c3fe88750d160b2416c9173041e084c5948ff68007000c79a803b0196000c002843d026907a627d84f6826b22dc48b909a8197000c02f91848007000c7a180030196017c4e691388197000c29c80030076032c09a800505aa078440380411cc20d0476541358006032c01d8135000a1a340ea926522f6123421e90e2826b00ec00180cb026a07a48ac800510ca10f47ce41358196000c34691e68197000c02f91bc8007000c78a8003007600140658135097e07542a682d709360f1a2a6c6c11e1912fe25f86c11dfd12fe360854c878f1a343608f0e826b017c09a8f048197000c06582d514ce1e8a065c0cb000600ec0ea83c71e6607542a943c785b2126c3468f488197000c01d81d500be3d9c16c87a305623bd2001c03b0006032c360901e8197001406581d5097e441c16c83c6897f1a3488440cb80be43ea001c03b03aa001400180cb0c360754360894505ae197400284bf068201fc755461b80be251409a86128197032c001c0030c361b04819461b80061b04206c8651eed07263609042800700ec0ea800322ba0b643fc87a282271a348af40038076044c0e480030c360754002840d087a42b2330c88d23d110f624c85c3038a13dc2a5843d0f5d000e4f58107000a000c0f080411da242bc2e184991346021c0a241c98076044c0ea805f0392186c4328ff68c370b6424dc005078f281c49841c980be470a089c05f00d7) (q (ReplayFast.packedGroup 6 0x178c02588fd1b6633942f4815909850bce017868504a2000c0098551150a07549ab85e30096071c47e8db319ca17a4015841107d217d42fb800718ce06c411582c506d60c7c0df82c905e631b423b88a70ffa23a444f8475086a0a8c76942f38006154454281d526ae178c02588fd1b6633942f4868518da11dc20488a711d22a5423a42858006004c2a88a8503aa4d5c2f1804b038e00bc47e8db319ca17a401586850f2631b41f48307082217dc27d83c107da0fc4003808d0126031405880df0166093c1ac87650d5a09ac45387ed13ba2324407821307aa006c10681391f5d09ae00180130aa22a140ea93570bc6012c34288fd1b6633942f481c709be0f64080845f05620502017c003002615441f68c8118da00bc1358d410b1a2ec2135c55107da2ec45f8858d0d7a13c2017c013000607549ab8c6d0aa22a141f68c811b66104c24a802f1a821a3c06c80cc83cb3a8c2778eac819b0334246875e81b31d4428b87a709e21c642c282bd198e102c35b402f802600bc001841303aa4d5c2a88ce51b6617a4066878101b2000c00981d526ae071c0038c6d082612542a88ce507d217dc6d983071ac20f442f483c10d0a11dc54285e300561d94204826b003e079413cca950a2210d2135c0030aa2104c6d98ce50bd205648a5402f800631b42098495038e001c0ea93570aa22a141f68ce5190236cc6338d17005e09ac1d782791a821a3c3af87a90a2e13c438c8585198e1ada13cc68507d217a43d285f7060e00ac0668d610f021a62135c2e7044a083a131d1c103af0114767419b808a3aea039ce4f1d7642447d5819b00e507160228ebe80eb010c03a41b184ce0a141064185a32e0476345919e822f08b45628883091503060228976811f22dc40182db280621a441340319d4e3a9474693d91d51005675b80452231004e00980152321004e00a903d002a004c0d88003006215e41f88683230a46042cd918a806300548c6803100260054047919301820b6c08b85cd1ca5045e1318792818300540e2408f86f6452a00ac015209e0054060808e802b004c0d88003002a15e41f881170d06410c1dc903e822f023c00a82ff0005023e0098015006206c432f91510d12025200ac015209e005404780c1802606c416a91c1030a09e41b84015802a023c16b801300620bcc8258317018241443dd811704f2075a08bd051023a404200ac08f002606c401882f3002a09e429c401585ae005406082c30a5246f48e190a10f76045a00ac01f21f61a1416b826b002a197445b87a3118e1edc85385672155005600f8685000600541ee910084d7187c84e408f80624574018808f206505661e682b10901023e16c801300620bcc047832122b50476161811786562fda060cd89080a0fba047d1590182457c13c90910586023c8a640c185b2000c346868522a2455c8a683dd116a1e8c00a929b0ace456a009c11d207a000c08e81590062452c8c882db1902149425385e5116e1a0c41f89611006045c39692fb036a1ee412c80c10dbe004c37c411d8006056464085250062047419a826b069e0b5417f837186fa47a217fc4a70ba60bfc6404335800601542538c810a9614942bc83f10d161a0c0b28513017a02fc0da825906e21e4482183350773166c8244371a2a245342cd9156869f4134827904705ae253208ec03102b21a2408e42ff8a4a1ae404b827c84d7456c8199155129e457208ec003094e174c64085250d72025c08e82ff2022413c135905085ff0b5413e90ad122a47b213ec2d5112e209c220865d0f4622b43f0884124e2045c935837104fa0bfa08ed15f2066424408e915c82b3056481e8159069e46248c882db0ba90dee00f90f4869f05640e2c031229505660e2904f069e07141bd815907710f7e07993fd0b8a1b2ca0f43b985ae075e82689191eed056600180f303ae40fc823904313fe200c0ac83de86f707140189032869f0714827803120660b5c808889b0656414418bc01f203d071601881c522b2474c18b91e316a6440a18bd15905aa0d3c18b837a869f0d3c00f9102838b071401883b922ba475c8f48b53220d0ee60e2853886fb24647e5432192323eaa0ebc16501e6000c2e1849906fa1afc98884f6838b00c40eb800302ca03cc02a8317064207121bdc8ad088249c42148e49275e43fa0e2c003038a1afc292853f0a96116c289842506d202fc0da82590f224574102915e8643000c0b2805527fa507c29f854b08b613ec19e86bf0a4a0fc42898369017e06d412c879102f2453218bc16501e60df20ebc1d70006015c24e8a850a9615142d98517088e17e418b41d7806214a48a891b90c26110410d90fa830b42b474591a282d70b5448a4031800600c4075c6830ce900c60b5918d02d6412c018816b01d6467c47e832102d247948f18e6105b2440c7e38b930d7503ae01881b102d6467c8f28279237a42a4025818501d6479a0c2c0030d0a00541ee91da806305ac00187e7030a015c24e8a850d0e103c1f585250a7e152c2a2846d0b662d7c2238031095a15d42fc820f062e0b240eb83dd2472419c1bd91f483af498c92f894d24c1061600187e7030a05ac8c6418582d606140eb437ba462253c91b418580061f9c8cf91e520960b640c291e312323f1a0ebc0030fce05ac82580030fce05ac0eb834fa152479c08e91e483af) (ReplayFast.packedGroup 6 0x109c2f1809500060054025842722a6396c4db801f0432472c13b91cf0586229c46185ad065625f4954877116924afc26a878704661dd48e64095812a109c2f1800300963f0404fc2b110ad023e001808121f90236657822b000634fc3a692ad0e7213fc15e83611086143c1b185eb03290206001807190ca3f02014c029230a01c404080a500524602040c1010bc60c3c014918101823af2038c003230e00a600a90fb002a00a407d8071022e02048e091b9021a1e4c16a855b2085020610d86cd1f7d01c600a919680530054014919722a243ec017cd4b1f7d00a607d8015805e00540a7802900060004187865d254a218c7e68e910b4e10da017c015000600040a7830f07763b12014c081002a007c00180010202420c038830f03c2011421685031d1d005604f808d010200a401780cd011e1c741ec8015016601147708ee51d2a22743c985a705620b542928d2309cd02ce059879304aa14942ad847715d63fb4505906c816748d451085a701650336047841318320144005830f019a3e9488e90230f26105412a82d50a4a155c1948a9d1a5a039c2578a4d224503361878c19011e104c066919b082a2a742c840cd861e002c0288c19082628843c9841504aa14942ab8329153a11dc07384af15d6293483683150edd023e2098003223648ac7f28793082a0ac42ad90630ede01240228f59037e3b7a017c02f02b10056893801510ce4472017c08d0052000c04f8081183200bc0ff911b1fca0334137402f8bca4aa4017911d24663f9c15893f2805f179496b8793082a2184292923b011e41b2014c09f011a0204017865d02ce07540e486090c9a00a423b8f5f1d12011432c41d5983207264569271039243da017c081011a027c0b388ad0cba49c401781e1002a011410d862f1d2900be32f8c190392408c0178d71224a2afc298860904f9072610d8af90c5e3dea0b3c0032236086c45b8b2b1fc9027e04f8080811b040484e408182ce02040e4808d000600041878ebb1f561134281837e839302040809090837f2a741874167a29a0206040816706dd062628186fc82cf059c08085e30006000418780c11d65059e08085e300060004187818902ce076c0df81c790ca3a420c4c00300020c3c0c48167808a059c2d741bf8b4e113425f93d504a506263428ce312ee3b220b4c793133e1ccc0b44081812a020408081890bc506ee45e895a8313000c000830f10ca030474c4173854e06642ca860c82cf2194495416190ca3eea0acc1c503c1055602a800318860fbc05e81d115ad053e2f181018c3e04048c2414d8a060cac0b941418656252208bc2d7021b35747df4101820206246a380030002187c55e8f3a8203187c87d40fb800646da06fc2b1158103663c9841504aa045c4cf40cda2ee131481c40b383761932058c6832201027600189fd172622aa04ac00321f9023600191528103000c8cc40778096077a039c4270a5100c60e5805526fa0de45fc814d00420bbc1c480ba805f3fb491d92350f8a449a001c6c10005004e22783be8007000c0098551150a00bc8218003002615446d98c8118da00c46a083ed0b1a07549ab8a41150a1a3c06c80cd0f2600bc1f88073230a42848cb8077118e1ff40408dc080ef21d444f915105aa434489d8ff91cfa086459440738026000c6368551190200c46a08db307da16340ea9357038e2904542868f01b203343aa8793063600ac1618353005e42840038c6703b201cc04e8077241244348f88e6b05723f4a03bd1c3065607244a5407388d201ca018c0130aa2000c34281c7150a04f4017c003002615441f68c6d00620fc40ea935708ee2a142f1808d005e079407d903e805f023400180130aa22a140ea93570bc6012c017879318da3204018871f11fa055423b8077012a1edc47487fd072e227c0a782d50a9901de02583ed07e236cc63381d9016201dc0a740b180560b0c27780b11296282407d85dc81630c54884408d8006004c2a88a8503aa4d5c2f1802f0f26071c1f68c6d190200c46a086770eaa1c7c3478db308220fc4003847709be0f642348073011a02c4059905d2042414c68f863b0a1a115c35540b389de4142058d03b09de40d2046c003002631b40ea9357038e001c0178551190200c46a0875507da19dc542868f1b66104423480730bc6012c38f802b0f260b0c1f88477012a1edc47489db0fda0e5c2ca880f09e217dc04680c501621d94356801d0036086409c8fa8812b000c0098551150a07549ab85e30096320401780310e3e1e4c04a916122ca3eb487582b91ca1025601780310cbe0252039cc670362083416280b306c900c600985510006339401788fd07d213ec34283ed07e207549ab8c6d08ee2a142f1804b0062007c03988a711d2232413c83d51d6d01ce01881ff0006004c2a88a8503aa4d5c2f1804b038e00bc47e8db319ca17a4015879318da0fa418384110bee0f043428155000e11dc04680930162037c1278359074a0ebc3b282ed04d604344ed816102ce2c5a018c0030026154454281d526ae178c02581c7005e23f46d98ce50bd200ac342841107d217d42fb84fb0782137c1ec828500e604040a0826b0062227c0ac83730f09056618f870f037d00c641b88c7258a00c2039c2850006004c2a88a8503aa4d5c2f1804b005e1e4c17980730006154454281d526ae))))) (q (q (q (ReplayFast.packedGroup 6 0x63a0d9c1b309a206320f7c63f0c9215740f743c18d720cd21dfc3ef07562b5a1dcc50311e50bb607882ec873f00d418c82c4873b11fc6ee43898456081435182268503072c17585b113020a021bec03106f50cd6018833506f7000c87c437387d6289c5b34371821a3c52047c08f01cd0d662f885c8866b00c487c8fa321fa35b487b403380aa072c19a83690b7200ca1a7c03121f10d1e01581af0a3e294a0eac1d512f50c5e0788dd2854b03cc94485551096072c20d411b8656046a142c535050909ae152826a84eb2b1411689ad285219f211cc7ef2601045616c811483870bac0e18acf1aa208e4402426b947a168c50a40db88f6036a0f1c6150b9219242ae4031806209ac0f190f7220603cc841868d21f6012c3db88e9282a112c4e4426b8062078c88180f321ee4424841826b21f6020e23d808284d703c480f90f501e6420c195811b220e3e8c2138933116e22b444d90e91142247c16482a7041e0ad46668213220a129487f822b252a1d34275873a83c7078c018423781ba0014116822b14a90816115929483c71a7487b411b8a6a126a018c031220502de1fb826a806309d401890f70d1a43ec05b8f150092046c4e440b78d1a43ec23d90f70d0a440418a8ef91c9201149448eb2806300c413a901f221243d40f18f15040a02dc87d420586ce1974292885309f216542e19083065620520f1d0f521ee081487481e321f608dc18b41e3a03e0b54456893326420c7c19590830b86078c27c4205840a43d218bd0f71c920c561fc826a840b43dc102826b07e20fe41fb8e4921fe267c1168c5905923e8c48c910484d722b493e83e3280205e2102d01f220e14d41024237a5122694759403184ea08dc87d80311e2a02de0248954806308dc87d847b21ee09d401882ed0b2a22b4517927d0096011455685e31d663064724403184d643ec23d90f5221243dc88388e70bc602dc94480311d6614940228346816f4df487a910921ee02dc724426b84d6441c172c619060e4df2135d0fb08f6442487a88e70bc643dc9be847b21ea442405b8e4925123acc194804512e502de02a847b07f212cc55680451196233c4688eb3101e30249548c3d04b202da11bd0f7062a3c54242808921fe08dc874825f073222b2111cd5f044609aa11bc3151e2a442487b8485011243fc13a82e502ba011c11b91070f760c5c1a08ac51d6609645c58606862f10cc72442e5862a3c5487b8485011243fc1a783171c92267c56282e50b310c5e2428316869f09d484185c3154a3c5487b8485011243fc0cb8195062e39241a0899f158a29ac27880cf17110c5e4ce90f6862b442487a90f704ea0c5c87481ad21060cac1ac884b09f615a40bc804307f2272c75941ad9ba606b418a431784ea374c88490f5069e420c1958359060f15541758acf062e0c1a1acc27522120d64883436b8a2a1e721acd0f703c2010c75983411c920fe446e93a509750d3e2e18328868f11343be4335a6fa0c24006432d98ea2b9c1ad8337074e0ea417283832656083a194cc7515ce0d6c662833684cb14d413243218c0a111a18dc5c309ee13e42bf85650c3a0e7211bc55503860bb411b85b0862f009c09843158b860c3e19684f68613072c0278c7515ce0d6c03c8337070602ea0d6c5c3035a32b2183c555061106b64eb81ad1906031c2a184d285ff267c188822d0cfd09d687e827521ee218c7d142fd890a2d0a13ac2fd21f60d0475990f71f46140c19c8ccc82970bac0e18acf05fe3544013814b039609d217fc2eb159e009c09642fd9c9243f487b83f91f46140c0bc90f685e7072c9f38bf885df0b2438440b7839602ec41180c5063e006c05b82a880fb4df40e580590d1a1a1c5ad8c4304d201f40708079018e06342e0833707e619141ab87150b121c62176c55509f10af617e85650c42063a15cc0451d650a1616c87d882b7072c0ad81ef050a127c2ae42858396090c1d58f61025909f6296859e84f3050c22342778a0a3d52135c4851351094e242941283bf077c87f41e5890a011c2d041dfa1ee3e8c1fb81db8a0605e20ead4191885072623b83ca837f20e46e641b990ca38d20c1c8ef1f99059e3b188fe829f0b643f94147808a3a4208bcdf70ae21e1200ac117003e019c1ec814f02ce0054431900f085a13f443182190b4e0e84403865d0bca12d440792b905a20b5416592db12f22a3c98b9451055e0a8413d89490fbe182c29e890d26da327c0a381e700310056213801510c638f20b3c2d7100e0b5c0338d5d084e005471a414f822e053c21380151cee08643178fea829f045c213801505ae201c72a411781f6019c08b88631f55045e07d914c821b169c4c240fb812a0dbc0338d4b084e184432e85e30c1203ec32e92db084e00547e68fcb0d9e3f347788f7728a2151c080c525048503ee34280670cba28fc27d87b1055618246a580fb0b360fc41f58b931de21c5c38c87570f3e125207dc0671a963f12073c05518ea0e7a066c04b119902560338095018245348aa81831f55030604a806706de352c04e8fc3043e100c1a340b3808a389a04ac067084e00547278427002a02546a58e34812b109c00a8e54811f17242f8818c80cf000c87e8003012a023c8a98003084e005472d821901662f9c7e082b100ce23bc59291cd05921fa482240b38372119204ac00321fa) (q (ReplayFast.packedGroup 6 0xc413e814b86de464c6268fcc81ef3f348ec83a3234903b62818a00817f283451240879f8a090474840118d16004404391ae80df01bc8c6408780224634018801100df467c6268fc68047052c14040118782004494480230502021c03791a91f7a21948ff8e6920aa2a0c8f7406f8d0e021c0118c6700224a2414083c10d7246a405f806f0b2a17043eb81b3035e03b47e892052402073490140ed917a465447f8a7709c902fe1e0822b02a61ae42488181035e1ec47e88e6920aa47bc1cd8139068d021e34383c100224a2407b8023050222b440880871f8221949058e6d14f6415a043c011251203dc2f292d7083e008c63382810d72015c0768477017e099c37980870b2a17042dc8bbb09ce1f5c292852f08b21cdc3a785d1067a038426e4087916a4a6c456932118ce374c02b84470892021c0ca818f063e0cdc0da81d1075e1044164889b0db241649de905283ab23ac0a141b3840a23ac7c74181840a361494c40f781ee0044944802307821a1c45a929b233201c49068e6d1faa1c4440f920f02b713ec10240f780224a2401182810d7208ac2f292d701da11dc03785951776139c27d852f252a1162076c8ad24fa04244ec8aad1c7d01be63380571ba6111c043846108c603b40c7826703a20fb43eb820b0a6d008e0089289004601bc05c859502b6060407b415b82b60f0205cd28900ae374c4c4864704d20cdc0ca8197010e02e4063406f8046158c0089289078201bc0d980f6830346a40c091b2836746a48d9807d1fa20ee482a41818bca4b5c2608c7d1ef903de8f7921d1fc2488c739905f029e4882037c3c1251222b493e815b0b2a01bc23b818101ee0f9411a8a388303219403888ad24fa04247c48f7b0fa238c20adc8ad24fa0bec03891f31cda484482b83f904ad01be02b940f116a4a6c9448dd3088e11240438195031e0cdc0e883af0ba2054c03791810b2602443ab839a80df22d494d888d10ca3eec2c983d30eae0fe471d402380220f046e983090b820bcc011868700dd01f64328fbc80df374c1848595251201bc23b807d02af46a42f292d71f7a219463e91ee80fb1654456893f123e49f403e8071241647cc9068e6d24220fdc334928480fb22b493e807d282603de7388aad23f101f62f292d7115a49f443284e70a5a38f45568fea80df374c18485c105e60b242ca81cb2512015c621807d00f2063418f80f700de0fbc20588dd1cfe3ffc3da925a8047008c18440f7a3521c345dd406f8bca4b5c273852d02163f740c0921a80471704221897b1886099c10580e1258e19f433d858d0c89004603783c100ae1a1c553801102b6008c45b80f710ee110c0fc83d5042602e410640f78d0e06cc68b91a9154e094445b887703f207f410982ab035e083c17382c70b2a2eec0ab84fb1bee1c5c1a980f683671a1c55381d5081e22dc134887703f207f410982ab035e083c178831106160ebc15b4157916e2eec43b84fb03fa1c640d7401180de1a1c553825107821ae46e9809702b6003c68b843d158a08b44cf82691696008c14e81b305e2055c37a844f0cfa19ec28f81af005600941bb873100222e145228a0f16f62e0c5bf8b790fba182c2bb8533098e178469342fb8cba4b6c1e5429d958a09a44cf822d08320bfc33f875305e106ce328841701ca250c01e406f83660f04343815b00de0a7432e88c700e2482c8f9920d176a3b52163cdd300ae0f7434383d5088e0d7405782c708110ade15b8716853b0f040d9829d08ee0424212429d82b61a1c1e081b300de22dc43b829d18ce1ae402b840d12d2083c20882fb042617041c381fa881b197496d84130b2a139c297903f081a31f47bc44138d0e197496d88c71a2e0b9c6e9805707ba082c16483d5088e0d740578449058e1024209810b207e27147e744098e260d4c3a781a700790f766338af304221b14564429d8d0e0f040378d1700ae075432e88b7081e4b6c43b8269053a25a410782c5042607ec1c385950797519427383dd15750e1e15583c1088e0d7422482c70e3227ec4fa89b108110a76207826900ae0b2417883af178e0cdc1e5829d036a16545d383e91776179c22c406f8d0e0f0435c8057158a08b44cf8269059210f4178844f070e01bc22180b907a90e1e1f7810b241e102c1cd920d1daa1e241c3444f845a316420b869480df0f0434386b9115a197493e88c725b601bc22784470b2a2eec27384fb09da14bc102904c889f11245e2867d07e229641e9903e80df197496d810b081a01bc102443d933e08b456282ff0622105c94944359f8221948c34425881a40f205fcc6715e608445648adb053602fa0eac05708860f540e780b9134106ce01183c082b700346e9402380ae072c1ea85b90b82165435c8dd30d0e110c4c0897b188609a413384d902b603940118021258e0cf433e814b041e0de40d9857f0b0622b432e82c90a4a1c5c4ae92db09ce0fbc205859f24b23b9c53e925682b70a040ea865102b5104e6288afd07ad10463eb873916821cfc3a7855e881f384c354440ba426400448c925c87df3f948f9891924590fb6963833d0ea619ea1f4c52f0c710f7632e92db1776140c273852f1f110d761ae86ea81db02fc076820c87ab065c1adc18f06b60f364bf8336867f065c19f818e87970cdc250424383c617243208242863b072c02a8c75063a) (ReplayFast.packedGroup 6 0x46946338db303fe465c2d380950b162634657822b038a0b140d5868f000a001c23382490125053e01480a5031e46040ff80fb029e467a0c7c1ff245203ec8fd4115802203dc07580a5093a2a141f5852507e204cc08a8fba82670f0489040f78266004405280f7232a00440529197230246940c785e30363282402586b11f75063e05280ef1f7640fc29792b728a2467c47f8b5711420b240e0418183ea460a07bd0f9002204cc1a78b57059244240c090f501ee1ffc331418196ae0b242f180ef21f6407c2d383e9036a18c451e4133826600440529181014a05820aac405281e1f4a099c68b069d039e8c38067236d0366018912a815f02bc0e5802c815f08444d0838b00590236112839e80f7084458485a501cd00b602a86a90176299410640258a5a11ec0eb84388047012c4a8401180463f0400880eb004600948e483c12146473c36b9186804b008c7e0801100aa0024075802321fa461c8e48067056246dc343802d238e36cc32980d92389008e0578011004a008c2f1807b0c223efa03dc5e300f6178c6a582b1232e18dc8d2407b8c224612011c0231f72008c008805501d604cc6338db30fae009405781ff1f7e02547dd808d0139008e012807b002200940148055001203ac09980230ce6319c6d987d7015e07fc6a582b1232e40fc72a813901820234015c02b0a3e27f45294133804a02bc00881331f7e050600a8fb882670094057886500f746148c98189230100960088dd300ae127454283eb0b0205541618a27028204cc6d98c670a1e06c423681d9080e009426c8b5b088e0dcc03c807b049a17bc11582050e92171a0a0c01102aa03ac0c08fcb1f1a3f1c7dc8fcd0f7616ac0a04181893a0fac1f88a850a4a2bdc1b74155802212741f583f1150a14943438dd3015e03ac0168db301b204547e38fc51f763f0c53e8903043e054208acaf70529036624e83eb150a160401d80d90c8a003206dc21f136902be008803381d60cd2016ca85093a0fac2c080571ba60554a078025005a0efc4d0856100f202bc2e0818e805b12741f58033150900460168011235103360668fbc802300b400891a71f7a46d4066c189232900b6008802d0bc6033487e91b71f82473c8c3804b0a161b72066c02d0022036c2f180f704a203344b840f78062442487a8b5719d60b24352901e81b700b400880db15d2178a06dc02d0022036c2f180f7030209b456281cd022a14820e6d1c11f7e46e429683a3232d06060b391c10dee470a07bc011005a178c06d80f70096059c5ab82c9022a3f2c3fe889f038246420b3c1151466479208ac5a90096172a07bd1c12386428472c852d186623dc93e87d1232d036e01680312106441c8848b570a5a0b2433190f4805b03dc21a8011005a036c07b811516ae34bc1648213048610bc0abcfbf11de461208ac02d0022059a06dcceb0399023e8e08fbf099e465a016c08f01ee00440168181022a46dc8e691c9239e461c06d9044822b082c2978115046a169c95b826702ae0b648f2418183de16540f18bf90592055c7e0826f230d055e0ab8180805b09b4562802c82af055c7e38fcd251e3f2a0abc15704ce070444f92db28a231f429691a284cf4634947919082af47b48c98157234906068e08fbf230a465c0abc52d0f81023e07b8011030209b45ab8d2f0592084c0478ceb02ae3f04477918682af0154121852f04ce055c7dc8fcd0b4e0fa463281b5063e1aa40cb818d09520d620abc52f04d6169ca28815711fe394c45081c084d723bc8c942679f7e39643e49184848740f44778f76811f023c0c0c0f7086a00440c08167839a03dc121852f04a208d495b94511f8e059c8c642519f7e21948c24243a0863ddc431903e846b3f3443191a4830301540088181046a47348e48fc1239e461c72d8285208908d6105852f022a08d42d392b71cc23f1c8f2918d05b2055a11ad1e723da464c23d826a822b46f48e091c31f7e04548c2420ba086413c828928f2095023e1368b0916ae01540088181011d07be0e5805506b631d20efc8651fc50736633805503960a041758acf004616c411286af0ab202f42558a9b099217241b2831c81c7099c07141818396015400881ef048631d418e818f03560f3201ac0dd001600d20a7cfe320c2489c0a78e7481ef43f40188011221243ec0ef85a71f462d5c164826d158a39240ab901f19d603da0abc52f0ddd03de883894108ee25ec207402d84da2c246978b5700aa01bc68b802d011f103c17885a509520e2c047402d80aa072c19f80bb03c600b41bc406f9a5e09b402a8adb0c8e0a6c70a40118d1600441a78fbd10ca460a008c68b006210d4345803100de00440a585e512ce4b5c2d58c330a4a03b47dc8c7d230103b62f292a906560aa435a894880df004403791a90d1646bc8da909f23661eec2d58299129101be34580ed23921a2c076803100de47148cc83f7180a29f44818ec5043e4a2472d40ed8d1600c403780ed0a5a00440ab86f701ed055e29690a51f1a0e8c84e40ed9f96475c07691a280df0044345806f069e46a484f815700fa16ac902414d8c5622b2037c0110d1600c421a868b0062053403741539f9a31348d2414d8d1600c40a692890a4222b493e87eb06de140c3e88e34829b374c345800d02a642b48c88fcb23da468c0a68ece82a722b44ae899f0592))) (q (ReplayFast.packedGroup 6 0x2bc085402d80560044001807d00ea00ac32e88d310ca3f1c23d8fbb0b762ab40a8402b805a1a0c015402d80ea109c0088003005a03cc07883c10bc603a41368b5713420b241c5852b08ee3884154889f254a0e5c8a4913302fe40c2074c031225d00b603a84270022000c016834f16ae0b24074806f9a5e09b4008805526ae01bc08a8bf2805b01d4213801100060d3c5ab82c901d200440018075069e2d5c164826d27362b144c6805526ae0454061802d067e208c23b8595063e263c2189101089643da074c5e31c42226a057c075084e0044347826d27362b145ab898d00aa4d5c057811510460cfc1f983810b4a03ec162407580ea1a1c8c280750d0603a207dc0112512013c0e5832d035602e40f68357146d03a6008800300ea1a1c02d80e88173072c0c6407580ea02e48c280fb1a5e084c5ab82c900ea23ec03a80b921f503ee00880750172000c07489f9237502e6346868b002203ec05c918b000622bc97b865d01e6464c8c19191231a426c3c487bb125a4a040b7876c8173000c1a780f3056622dc45080b881f703ec8c580110d1603ec457865d115a4bdc469895d232646448c687890f764a043b68595063e046c84d816f03c1046e02b919123261a2c8c687bb0006460c0aa81ad032a4d7c81e834d03a214d412b8c7928c61c9c1f8856523121d0432885fe81f71a2c0088003111a0d3a05cc8651f9a13547c6407580ea46fc008868b000602e48c788651f9102e6018913080eb01d434680b9230a004403a868d0d1203c4008800301d247047df89ab208503a60189128817302e403a868d232e004400191a700220c5445b88770cba231c4578925237639649448ec308aa2ed41208c9507a61a7c8dc80c184260fc4370867c817303a403a4087862a396203ac0750d16461404380750d16016a043c0cb00e901ee36e832b27f233b203ac68f00ea00ac1b780110006021c078807b230646448c4870b2079021e0088003010e462c8c1918914fa0c5475e83411ca5021e1e180110172000c4b38087062a46bc8d580db2359021e45b88a110ee21940a5832b05520b241078211042609640fc80c10682021a060ce5d1cbe08a473040b98022000c0d685c301720c6a03ac68f002200ac1b7800300ea03c403d9183232240f421d83f107f23464729407b878603cc00184df12ce21940a58ced1f7a046c7e34075800601ec060918b2306426c1ca83151042394c1a08fb900ea3af2060c9670006219404983151f79024e432814b1c6a2b0c48a407b80ae000c0d685c300f613dc27c82690a2a136c0e8856480570df4008402583fe0302008c0110d0a0094008868d0056039a019d22500ce47ca015c02b033a00ac008868d0066462c0b391ba80674674015c011004a03ec706814f014a1a34019813d18ce07fc01491811caa02544c6822b195e0b141c880a5207e46047dd80f50562027c09c81c5035600ac657822b000a001c10282270a3617cc6638092829f053c00880250d1a03ec0198029031e112c7068167207a3ee47298d77150604e44649189153220e41c4918e82cf03ec01980251c1a004434681ff012a352c04e8f7702ce00e42f1418f8d1a00bc8c2414f829e03ec01280110d1a00cc0ff9181012a08ac633898d058a3eec158809f117a00fc02581c511fe178c0d5833302ce06542ca8ab4829f0044346919681f703ec00880250d1a039a07dc18f004a00cc0ff814f01f6462a0c7c033004a07fc0a780fb230222247dc414f80660044346918500d6004206cc3c1222100ce0198025829e461c0088689029e009406c80110d1a46dc4328c01009635f48cc414f83b200940529181069e00940c7807d014a00448cf8685014a465c23d814f115e03bc4718c210bc5051e0a38fbe804b075c012818f235246dc136919903de471c22581210cba47144638ac51642396a0ebc025230e075c012c1ef0049038e0228ebc804b00443448025031e461407185e31b96460c2d481c1945e4632071c02523060094008818f230a46348c5847b072a042446992a5207a2a5475e80e3038246020d9c1f521f1059e6338055131a08ac3a682c506661c841b081950efe06ca012c02500fa43e2012c0110d0a0092047c33106660b9c4b4402580221a240f1818f0022009404785e300b616a40258a2f23b631c48cf408f80b6197496d808f041a053e32e92a5051611ec81f90490f861e3c2708766811f0bac0e585b11aa21494966814e804b063c01285e302ce023a012c18f0022082c047802501c60774106c42f20950776145847b13b2262c82740e39a2e01540e582e1051a0772012c65d25b64a94217802507763b2a012c05508f6009411285950396038c0a7420b82ba15bc0c781e300221d84106820a829f072c0a78c74846b479473087d1233d08968248a951d41009601284e6841b21947e388a51f95082e6d38e59238214b429187eb0cba28c4469857307f60f9430185d6822f01540ca811726bd07be3428010822b09b408a41e380620766344801083af01c406c41cd9f8a29f47e141c1955a394a0c7c68d0021053e4c08332822b072c70940f7878244ba075c4fb103d01de19582a900ee227c0da92a5092e14aa008c0eb002210d2075d0fd0023004405280f701d604542f18611232d03ae07b80eb0022029408a83352302029407780eb029e) (q (ReplayFast.packedGroup 6 0xb240418d4b1f9a3f0c6a580030ade22b432e88b70f62226c408891f118e21dc15682af064e38d4201821f00f62db46b9801d0cde19b406882870fc22482041d19b1caa087c4778fba80f7087c201865d116e22d446388771236298a03ac68b01b101ce0508210806f00dc8c180370d1a46148c08003149e461a01bc03700df3c5403783b321f501be1e089cc806f1a3401b8f391f7a18d48d340378006039c01b8ef11f7621747df40379a963cdc31a9196805b010460f40238022008c016868d0d1246348c2803701e61a142f1918b00961edc474918108965052016c0230026319c0088037000e03cc0788073005a109c2f1804b00ea09b46978ad1207a3ee475e8213018a12c43f8806f1ca501d60168011006e03cc21385e3004601ea016c0231a92008c8c280110026008c01b80731d7a03c481e802d000a001c63380030d0e383c7dc91810e22463c0469181231a394c03a8213043e462434a8651083901d61fc8fb915ea121c4088813231e230449b881f094a13ec102918880e700b4008803701e6008c0398d2f0d06426c109918b126a1ef2039c011006e03cc0118073084e01ec2f14073805a004c01191851c1e3ee403a8082806f008c0088013018600dc5ab8d2f0d1640f41648213230a01cc75e92891ca63ee48c083f906022bd429288110d0613d446093d1231501ce00880230d1611ba01bc011004600dc75e91812512023a01bc037008a00440118072806f00dc0118011230a3af48c08341011f0c5472940838482464c8c08e5308aa0fe456c890f0e960bd48c489d5231d00de02e80230106462c01b8009005a004c7dc80750019020e343918480eb0904348918d230211545a7918f089e462437183f70e8901ce4cd918c806f015c8c2402da1ea008e009801100461a343448031005a03cc34285e300ea012c26b87b711aa23a4464893d006e3f1c8cf91db27b2112c8f193bd0bda290a01bc7ed01e211ec98085a113b614941f8859509e213ec0b18cd300e62a5401b8ebe805b008c34480310d1a00b42f1807500960044344892d10ea227c4cd81a51f8d01d6011868d0d12016c018402d8026008c3448031002200b4944807480ef4c041f18e6107f2467a039c8312536334c7dd8e5505623732016c01126ae01542e2941f27fa003468b808f032a0f7c2fb8df7166e1e14397871480470044016807701e6020c5ab8d2f0d160b2410985e3004601cc0ab40238bc63f348e182b10045020e03b802d012602bc00880f30bc621947e380831f7d02be008807701e6024c2f1801301e200b48f38fcd238641448d287b7009623a4a0a80e9089a3b42049c013002201dc016868701ee02bc0b081151f8e3f1448a8395132622b416488c7123e083c10984a51f8603ec049411590ca00b207dc15b103d03de0a9802c811b0d5468b823701ba02341b2843f0d02069a074c2b1125a254444f8213041e0b2417182a30afa28d411d8dc4815f03cc4b34077815e34bc1098b5705921a2c1368011005a01dc9448ac511de03dc748868301d103de8cb80b7237103a602287fd127621d41588c951f8902be03b802d01d2016c008928902b202bc2dd81c681d301dc944802d00261a1c06fc86513263eec748844f0399030e183831705c902be1e78eca815b467c18a8e6080f33f8c18a8e3880ef00b4008807590ca3eec18a8e34805b0044018868b005600b407985e3221201ce5ab82c900ed01be40881f0805b00ac008802d25120ae47598ad521ed00b6018802d21ee02c4018802b1a5e084c2258e4907f22c8459a8fa2805b004c675901e8057032c018401380ea004c008842701e614a2009c0110006004c0169182802700440098d2f04262d5c164802d000606ca009c02d002201d4001801325121fec0374013805a00440098075084e000c01585e300962b7c8ca402b80e6004400193fd283e17149ab802b18ea0c7c06f8fbc80e70044037c00301ed00b60098689002601d4008802d00e64a2400193fd283e171402a93570e8e045c2bf8565057a0cc431f8656805b004c03a84270a52004400193fd283e17149ab852500561d1c57380790392310a015c57f00aa159415e86210c3a02f403c83aa802700440158003230601d42138011002603cc50f85e2802700ac0088003230601d42138013005a01bc294407b8cba4a948c980ad231900b60158075005a4a240718b44805b004c0158075231a394c08f9188802700ac0088003230601d4213802b002200b41368b570d0601ec2f1804b232616b4009804f13b611dc061838b025626644d040138b5a462c0098ebc80f700b41368683158a01ec6978213005602bc8c791811ca6121c7dc407b805643d2016c075084e14a4016802b00ea01ec8c8918d207a11ec29a82651ace08e203dc02d0056263403a9381051a0ca4162859500f601540229191231a3af40d589af017101ee19485950056070403a402da32600ae0158075084e004400184df005a03cc07885e300f646cc7de89ab208101ee03d826d16ae34bc4d082c904260e2c295847706a2060a03dc04b01f603a444f807b0dba3f2a07dd1e723da213482840e9809624b2016c02d1a5e084c5ab82c9005601d421380e900de178c47780fa81d300b4697821316ae0b240158075084e23bc07485e301f724547e640e9805a00ac5ab82c90d06) (ReplayFast.packedGroup 6 0x1c6c8de8ec3090a002c03a83f107ee46e4116899f158a21f433e80cf06321952035ca7300b71a1c00ec05b003a01ac00b4081a30207ac8c2406b80d62f2c09a4079808e012402085e317963b0a039c0470f4201c65e585e280b7007400b81e1008e016c5e5896480b701040e3402585623eea00ec01d002e29848c39181014a0d048c58ebd004a359200ec01d03c2012402d402da37e023c8e0401d8d16005c00a801d00e20784020802d233e270c765402d83c2010424288ad021249f4129802d06823064052903e805b037c767401d802e005400e81e1008e00b486090d7090a1ddc04483f104ea434a00ec1e1008e00744e1909c80d707840208ebc806f26e4788401d93720f1a00bc0171e6a00dc00a801d08fa012400b8080806f005c8c0401d802e46143458017002a394c00e84852319007632e88d3155a460200bc01d002e0054716865d118e234c0f08f3707f22ab421583d2803b007401b8017002a03cc79b83151c59007600b801d1e761a2c7a1401d802e00dc0ae801507b203fc79e8e2d19d23cec79b83a107f219740f0929b07a60f1434388d30bbe13f47a08aad02be114424188010c79005e01b8015003a005c07980678092257a00bc01d006e005400b806680bf1d3438983631a19005e0798017090a017a00bc0f303fe005c02fc05f01e61a2c056401781e60d9c2f288b50cba149441a92a92572234c27c84f507c2170c27d8079056232646378b2903fa49a4081836d06460a0c17c80171cea32ac044888480cf019c039848500d6470a039c067238603cc2e184f7234a2a2c733406b8d16479a033c0f30d1a017e0439196803b0054125806b00b6017c01b80150d16078400e91c91cb6121432e88d3155a466200ec0590372019c00e865d11a6231c0398477090a467c1fc8b2107c61124292827880e71d3434383e507c214941f881431a820c8200ec65d11a6204c00e91d300e6466a033c65d11a6019c129823480cf019c8f2401d843e0ff400e809b07c101d667c879a80bf017c4468f4480bf0054125805f002a01d472c91970f6a3efa046c2bf157101d68df805f806e005402f80751c5a3cdc0468093918e0e52046c5c301e607a440f40838d0e397a03ac88d23420234731405f802a017c0ff8f3d1c5a3d1404a8f3680bf024c346801503fe01d402e805f0106396c1fc809881070f64280809501fe399c65188b7056621dc45081fd03f62b749588283068a0c9c17c88b311161cd4122405fa3321a3404991a500be1a1c8ce405f80be3eea03ac1ff00ea020c1fc809501331a2c3bb91c8812b0fe415984450da61404558834917da087c46488c50a4e22844978add09724ac2041ce27008202d203ac0750d0e020a03ac2b300ea3afa049ce63002a4684046c3f90eee1a2c8f140839d92010444840758082256201bc037213600dc79a8037002a01d4023918508fa4604040c4331ca501d600a80371ca646041fc81e50d16463201bc0371e2200dc00a80751e7638b447c87ed25363cdc25983f91e86260c3418f4080eb00dc346803d9e9222dc45086dd1de100ee3438f40806f005403a85e3007611fc46488e9007a020c04680371cce0fe404089830ef5023623f80830119023e7fe91b88107232447488d50106023c04983f90d12260c3ca40938d123982047c0731456112c3428e5e810739640398e24807b11fc4748047011e465c4f184df08fe23a402382fd048e266c72a8fbb0a4a165465b82b1114613c201dc03d002a01d42f1804711862144587889f08fe23a447f8083012600ec01b8293239d00ee8db91c30072029401d90428127178c041847f1192235404982931cb60fe44c18cf28127178c72c91b700e61f4401c80a5237a470482187cd05d649d40e1408f811a00dc04f8fcc811b470c15d8fbe810711fc474919708fa30848cc403d802a01d401e85e280eb01d400a909d0d163914854807b875a01ca03ac01500ea01ec346868b010311fc46a807323ce0aec7e3407b8d1a3eec15d91a480eb1a3471a82bb1ccd01ce2428aac80cf12141298aad234500f6587889f10ea2e4c447403788fa0e5a00ac01521f20054001803d221e00dc88a8067221a169c4c28f1680cf005403a803d802a00f40338371006e0054884403d802a032c19a4015802a00f48c140638a82107202fc2b1037609da01ec01500f900be08880a51fc1005600a8003230e00543b99180804b140c7dc4015802a3cdc0018f3d1a963bc200cc4031026231c00e806316d9005601b8019004a00f40178067002a012441d8423114e21d444f8a3b111e13ec1558ffd021a47aa017c003005e039a01dc32b0b5630cc01d82a8807b00640018037006646940869196804b006400180e7003200f46a580251f7d00f60ff809503bd0066039803d0032020201ec00302d21e4c116899f082a22640948123007a19f41a08832803301cc3458037003201ec08e401982c20064041403b840605d200cc0030ade352c01d868b013a38d402f8e9100323f2c69f82050d0e143c0ea92a708c6031a00cc7bb0cba1f9445781e10f62204c420821318120ab4157801908ee026c4f283ea80331b2436180a301320984557863300320074423857a80bf010402f4073800601c401b8073000605846a5800106823a444e781608107352c7e6407b9a963f1a039c68b00e6)))) (q (q (ReplayFast.packedGroup 6 0x401780390136007c01980a501de06c204dc07121f500e605290f70d1a00cc0528fbb23021b5c8d24033814a32f2017d2e5014a001c00080f123de00bc8b380390dae445a003c00101e20042002c65d021e1ff2000d03d000e04e40029061000241ba002c139000e026c025800520be189c0194005800a04e681f81390276008c81e8007014a04f483981b720ee323407982b10da2178a09ec1390096026a09dc007227a012c8124139804615a481940c785ae1e8a003c00701373ac40634007827240fc002c0a5000e001409d809b208104ee82b800320a904e681e8ffb0d1a22dc450905100b61b7467641358006460a097c0232305038e0719184825701145a240d5a29e452c819915d1c9e03548a640599f5645648a98003229e0e5446988b7114221dc3488d7f1af60ac459487a3054e07f417c828306da2dac11f800b22ba26546f3914d062a01644429289184a3c92094cb6b0c521fe40fe41278d121a1400541258096454208cc8b711421a348af86dd21d10426280837e820b140c08240f58006453a06ec50d14020acc55c88c9118a20e4450892f1b9a040c15392690e0e04fc16f409d813a078206dc383099a0cda01ecf3500de034c01e40bf8a6a0b6405f40d3802a0784068868d24323caa068c01f00dd006e00d914e817b42bc0238f48815b137c008409f862e0052047c0f10a8604ba00ec01f0d1a007487d408b81e20daa038c01d221201c487e85a70bca4b5c87b8c7d1f4501c604581e1084e012c03882b8811743dc72483f9143a1c92030c8ad24e2226c3d1834324d50076030801f0039018600f806f0ec2006c03083c1220632042929101084e02b487b844b1a123e8a030c01f0d060cd2028c323055e0a9a01cd117003e488a00dd0f9003e46d2005c00b0036393c001915322ae45648a680010072014406d915500c208847d58ddd07e204a415888391142329c0b9810480c3002c00d8e4f206645648ab800322a6453406d91551afe35ec7d581290562064c6e682cd05a620d44188873118a23d40fe8ab307ae1394271823d047e0ffc20084530c0222ea01cd14d0006454c84880390ab6388c8a88a851e4a0e747d5401b8052023c8a6400b8016018400d40738dba457a030d14f020e1c748ac8d7b1c9e35fc8ab914d072a0fe44ce88d3078a1c941f184790906114c2b584b70f16329c7d5401b8016453c8ac8e4f206635fc8a68fab02720fe41ca88b7056226740f08777078a204c43b81fd08f2120c283850900c2006a02cce4f062a4532005c03500163c948a78c19013d014e0249150801700d4792808b00a603cc005914f00ce4542029c09f229d002e029800b01a6170c09d80f30d1a1a040398a6d00b20cf40d583a9049e034204fc395161e4242045d153229e45642428109206500e684890330072453201ac04f01ba00d4045809f1c2a02ec95081d3153612ac26488e0813f022c06e804f001604ac04f80bd0396310c617887b06d22a6c235408b81ba013c005808b254202ec31284ab0ca2132c192408b827a022a05ec2910115027e147808b81ba013c13883a5071e093c05e8c2f153628b201ac0dd009e002c6e9808b183204ac05d92a1024e04640928035030e03d404f86770d1a0e4c39e40f587620a5c2fd409f84620ebc54f408b8016374c09a80dd009e03d40a1814b254202ec24f849102ee022c04f93e90289052e0a1800b01ba013c09e8271074a0e9c0e7824f0afa02f461780d11872127c0a2c6430ba1050e0058dd301ba013c0a280bb02ee022c0a183b7052e15f20a1c24f075e050a0a2c13d04e20e9c0a1c2310af904f61db82910af904d606e804f00164d5c94480f102562a84258412b88e609c41d28a9e8253000c27d8ae31ffa4a543a68313076e0682087c08908563142051c199063e028a06cc21907f227b2031c06301b10396456844124fa49c4109926b10f609641f8817a812b059402a809481c34a240278165039607b42a78543067a03840874095812a072c2df836b067a039408741239096155417684710836072ca1640aba4fa02ac1778d80823f1fdca04837e81cf03c407340f9856a03e2069c0f30b86034c9ab813b144503e628688b5123203e40bc87b510620fdc0de8102823b372c84d408b809e022a08dd0ad00863b3a08bc07f1de104566038ebe818f031c81f41118aaa07b2086c2ed1e8d03ee7688043215d03de2a4904281d307148cb40e78aaa036206fcfc103163dda06cc14309f102ae93e927101562ab206ac3f905110346029846113dd016602c85c309b605f406a40cf889a176a065c21d1e6d00a61a0802881933afc0208f36818f029482240c5809643ea061c0430ad102e6765825f1d0d02c606483d1214102be2d78a571e7502b600180e68067000c019409581de0c3a01bc095006d028e07780b8814303c4183409f809e358204ec19b22a1026e0018488813303bc0d64095808e0f1a047c003053d021e00890ec8047008c00a401380260052000c00300010046008801480f303c413f407586060f9a030c1e700c101ce536814480d7000c8ca401797ce1ff200ac0171e2a005c035801521ee43ec02488a7006223a40f580b080d7005400b805b8d1600c200ec6890061005e374801d00b6005400b80791afa01cc5a2401d803a1a0c035805b002e00546be80490082) (q (ReplayFast.packedGroup 6 0x197441b801d1f1a00cc158813f059201e408d405b806a00c40178569007e00740238009115a036473080ef1d96030c33390a9013246f2023c035006200bc2b4801d00b63d0c023804121523b2c0038c191cc1016e02d8025003a041c26f806300cf097c242865d116e22bc10484b5029a234c4508c0905ae0b4416582150fc637241f08d8307ea182c29d890d11b6327c4cb805101ad018e00e8f3b000e38b408980371de2170c09f810c80b70074213847b1afa012405788f9183226747164035805e008c8ac8031006a45442518059806a01648a8847b01de26747274059a2a2199c75d4035803a00d47928099212204647d5403580f6393c08981f71af900be011914d005e00c472a8219006a19ac8d04035803e086400e80e71012468a017c023229a00bc00e80310046007c1678059006a2824247855501ce03c202cc02f003a30640648568805f00bc077801d0ad203a404c8114803b0074011803880871a2c002403986f600e400ec01d00b20b54021837b0006018a021c0590ad20164021801d00ce0b5402d807184de3eea033c0590086007403385c3007e0b5449985e5063e20fc03e86db011d019e02c8043003a01dc34682d500ce027403880fa813b1a3403380ef0139019e0339108813b1a3416a826f1f9a05ac0038e4480ef0164021868d003a0b5403780bd00e305ac019406782d6420a02cc04309be43a434391570d160162021c0430006453c00190f9003a0b54031c26f1f79010e021807100c6393c0778f2500ce4542038c09d0087018c00e814f0086026c16a826f00ce38d40778ef08087053c021809a80c700740a8809f000a003c03182d500e2086459682071102234c46380770a4a02b40758fba80c7003c001914d22b20fe423d8aad11963eac407929b017e2bd44c1915d0426455c342806300622aa48aa409f803a01cc04f915b070a3eac06e914c813f0b54403809a803b027c00e8e3f000e40fa00ec01d0152410c345904a803b000c820802320660074828800f115e302406a81271e021084111894506ce360c82782c90a4a1aca06ac00320821ae401880a920863ddc1588687183a21b2054d03f013e008c819842700e6199c1d98f01024e1eb47bb409f8006410204ac09f0c310186018800d00dd017e04580030aaa1d3420e873b061a08bc1d8819f01fe1c52006d37d01c20254006400582a601cc002914d230240fc0d48fba800b05440a980730086000c0548005229e41047de82b10ede2c940248f3901de395a002c0a90d7201847d582b10d1240cc001800522aa1a0c8ab844b024a48640778e4f01aa2c8402f88c909f606fa030c05d00c20b547bb87ad00ce049c7804061804a09bc689844100ce0182054d03d1f72452c05481558006460c22581911e6a03bc53f8e52808705540ab80431d79055e0ab80431d75055e0218e9103523a820aac003229a4654074856882a7000c00a8b571a5e008c1648213030243e20a8d185029f43ec8218003234e008c8a882d504de3efa0a5c569000e02c402580ef1cb101ce001807321d1051600191ad0ad2455a0a1c2b3173904fe16b826e827b286c45a413b97160e5209cc3f1115a49c42f28961115e30243dd82d7071a24c437083db0d8504ce45a92b90482115419c81fd0e06242a03ac2d700e9000600093548263000419d40b7800202da070c00101c1018e0008062812b000404a411f8002047a065c0010195044600081108053000401440678002019a02fc00100bd04be00083b4825b0004307412780022ada092c0010d8d044e0008340821f000442440ff80023432079c0011ba503c6000890481df000494440e5800204c2056c00109e9029600084f6811f000427c4087800204b2004c001001101f60008196808700041e740358c82023a012c0ff000615ba003c3150003001c01a8da90002361c0034001804a000416a826f1b16001a01ac0ad000d009653c800780860094079909b058200940018007008643d47dc9181230603cc84d81ff0002247406188b51e6a3af450d8e5301ca1a2c16d8687006a4642021c0250006010c1a7868b0086001c012800300e7026c87c4043800e000416a826f000e007c000804302d63f32021c00700020b5401280f300670f243d14007804a001c1bd802321d2001e0038033004a008c01cc00300f900ce0128003025d001e8a5802501e6424400380250066049408986d71f5500ce7d58003229e0004019892d22ba227c0938072800f0094001800722a2453c7d58ebb008624b444f86dd022500ce1af8faa800f0094001914f1f56001c158804b12223aec5b5844d0f6e23a40259415006500968c38fc10002009416a826f21f900960438011004a3eca003c025000e4602019c68322b1001e0019195000e00be011914c804b461c003801122a5001e1588a890003009400080ef01e2428c012800101e23f04012800101e2461c012800101e243f400385e52552009400080f1003e1b748e74007800203c4012800722a5009601780a5000203bc0199181004a178c01c804b232d00e607780a50bc600e43139118807303bc05285e301e2007c5818038804b0004052868b01de1a345048133116e228401282a6807302942c5801f1fc613cc914402f805e00ce0038da8805f02948c0802f0072026c00f8033021e3efc36b91c2821f) (ReplayFast.packedGroup 6 0x15a445680e900c202ac7618ecd1c4e112c090872300663a6a006c0310046007400980050002003401c8047213900e600480010062008c00e800d000a018a011c005004500c6001919500060014760801308aa00bc03c811f234d004e00280151d9201dc01791bb008a0512004c077000a03d403b8038800b00240178077000a4544077801522ae393c42c914c801301dc07a8005805e004c0778003000a1bec0188009035e031c8d9400981de004c01780050df600c403b800900e62e4c8d186171ca9002600280ef005e00c4456801d009e002407c807700e6036471a4031802a461409a918b1ca621648c04005800a010c0189180808700bc002809b00d500c6002803105ae01c2018c01323450016077802f000a004c0008015000600c409a8043001a178c02c9129018a049489640598006007c6a188972365010e7f89131249601b473c400580020074002918e806300bc00980ef009e00040048031001a052c2f140318062026c456810b01b20b5c7414013802600be3458000802700bc0094031826a43d48c78fb913824602017c001002a0a94021868901de01dc017915b22be03d487491571f56393c046914c805f007400a903d21ea46148c0918b02aa3ee2009c00101de004c34481228027007408e805b230100060008013005e460401880071ca500c60008013005e00c48c080590226461202cc001002600bc018918d002a462c225819108f63cd45d180ef1ca5011e0308eae807300548ab914d00c23aea018c001002600bc011c015231646040308ebc802700e4001914f0026015409a4013826a000c87c801b002a46b400e884b0026117427d91b1125e050a009c2ed0aaa00043d580e6800300040118134800300740188001002500c60118003229e00c400f837c806300c4011804700ab000c8d9807521f1011e45b88a10006015414c82a702da0d3a018c0230062011c0698015000646b48ca86710dd9011e0118003235d00c60118003235e008c00a80030cba22bc45b8c09100646d454691ab1e7200c48a788a9188100c60018f39002a46b400e800123661eec11486c3014e1ff2011c03100f60164011914d008e460203dd19b00b3000c03d807d016e022c8e9802322aa00c404791b900b209cc79f825f0126044c72e4093801e08641fc841f04662cf202cc0b7006201648c4408f889611ec0c88ba3025a3cfa045c0b700f63b1a03ec0150062008c03e9157002a011c8c5407d802a474203dc07b00c200548c5407b80f6018400a839519ba1a2c8dd407b803a018409d8015005e19744698cdd214e47448ed91bb184a02647a0406180c204ac099802a80c3018427d833880c31154030809307a5018622a808f0f0e018403d86a104824412030c08f0f0e0fdc1f88455014a02b430a807b0d42090403e84270bde00543bc868f0b9e0184002407d88aa1e1c03d869b0dc21a8412080ad014a04ec03e82dd027601f430a80030cf2160c2b280310d720184045408f80f604ec1ca92a5011e42ac05285950b8610dc8df408f87ee0fc422a813b0006029405685950c2a10dc03e82dd0e261c642c182ab0aca023c04588b718260182047c71905561ae445b887703e600c2045d0a90d16178a03ed1b90b86429203dc925115d016e00a918b024a461200ac01500b604d400e86910006453c87c801b232a197403a91b305da15542ca8b0b01da043c304909f1d820a9479c4075800604fc7de406782da199202dc0150073000c0098001007100d607481e0802b008c01a40018002005201ac067006a01cc037868b00b5019e87a80358d2200d403391810d06463403a9189115a27dc79a80071c1e394c8c280ef0b763af203ac067016e4602033c683006a008c0338047808e009410d881b096a22dc45a82d1059e21dc48d83f71402342c58681f90cde15ac13d807480cf00bc023801d020e137c8e980252336019c79f40358046452c8a6865d11a61a0c02d803522b23c94612915480f3000c4ba4077800600540098001004600e601c918280b7016c01840598046011c02c915880b7008c023915900b24532023c02f008e0074018801f00b6026403b82d703c2202c40d809923a646e48ea91d9065e08e404580ef020101de8eb91c110b6468a02dc02f0062011c02d807700ba22dc45a887700f2086c05b8b291f7501e68029233143604ba03bc2d7103604fc7e1405b83c2045408d813f016e3f0a023c02f008e016c018801f00aa007442584fb00ee0bb42ca806300ba03bc0888429036a007c32e88af096a1104332885325ee097412d82cb05620a840b889230ee23f32031c01f00c603ec0f04055803a00042aa82a526ae01540e58bf906f2044417480210176036c13883b1186101de8528a012139016e02d802f003a000442584fb00ee455202dc01d00024532023c04700b501de1fb817880b700748ac80018142000404a4047805e00c48e9821b116e21dc5948fc6805f00d4018802f008e016c2b4803f003a002400f865d116e22b446988a101b200cc73380771cb2026472286dd1c6901de00e847b009602cc1f08e4502720a9473240338ad200740778033028e01dc07c813f008a3b343278ece80670074077801f013200cc03180fa80ef15a400e8fbf01f204fc8df864f04c500ce00e80ef013200ca031c8b71142030c36e8e908067))) (q (ReplayFast.packedGroup 6 0x44005800907f222b401084bb01561a1c297800c802f00040088012802b0004008800b0d16109c0018007002a025c00b8d7d116e01044018e270172334200bc001012e000c0038011001639540c280c90dcd0056000801100260004008800b0012000c00380151c5a3a1c3e3803a802b179496b8057093a20a41f8872508920214542400383c200040018011001e004c001800f0012001c75e8fb90a060ce4707400f800e038a001c009000e078400180e9116e20e40a3886305623b0c43680650209000e00081e100120044005800f000a005407980171f76037c0108003115a11dc93e808907ca0f847e185250a5a0fc45fc83791f960b240138c590215005e01f800105620024008800b116e004c00b88391142008400e810501460a9a00ac00103c200fc00480110016001c00a400f8002078401f80090022002c003800f002b032432e80230a0600ba007c00100120044005849d04aa22dc0098803004235b406f897b0dfe3f0a006c001000e00440058e3f20921f1c75040098002461c45b8877000e3b140048fc1056207cc60240098002466400680078036001c00080110016003c45b8839116a006c00a80090a06076c97883f10a4a00741108005085a286c012826f05620b24081813701c900968c281131ca5007600080110016179496b8c7d0a0602442ec81db097a4bc4300856d116e20e40128d35207a22e431782b1108e1eb410b81490205006e7dd8001002a003c02e80110016007c01288b710ee200c4508fcd1a263ddc7dc80510036109c0898d7d003a38d410c8807262e334416582d104f6205c40c83052051006e00080110016007c7e685e525ae19747df860928a23bc429280ef1c6a02d4403804b05922fe42f140158036005401480010022002c08380011f7e037c7dc4029800200540078011001610bc00280291c6a280c7dc401b9f76005600d800780020044005801303c200548cb80070b21006e0078503250618b4002400f8002006c8db800f0062396a00dc001001e044c72d4017800200440d4800a801f000445b88770022002c10c89c7230d00260008011001600248e688b71006005c089800f1cb5005e0008009239a19748db801b1cb603bc00b4031800203bc5f381e080370004008800b116e200c007c219280a461a004c0010022002c00f8009234a47b400080110016197400f80311f990026007801b00123f2c000801b0022002c0898e651ada04f4002400980123ee432e80318a06133c51f800480130004008800b027e0b5c403800880370004008800b003647048c2813f1f7d006e00d81891f95006e28e818902820012007c001002201742f292d70036003c0658013232e2a8c10094510cb2355c002401b8002004400d800a805f024422485e525ae19744568c7d0d0e1a2c2ca862d088e001423b8a01005e02e476383991d9500be03f83391e81008e08b8e90804300840118eaf1f1a140c3438339214d008e00f865d0042008c2f292d7116e2f7c2d58c7d1d21008e07d88cc8043197400f802317d600847a4802f20a2062c8c9402f803e03bc73388ad01e63f3406c8d6d0009008e02e88b7100621dc01284271a9e044c7229317100e3344547827b06960dd417b88b1004601346be4023843231044e840218226007600085e525ae2ff4619856b0b5631f432e8beb116e200c43b88ad004a3bc46898e3504324c5c4038cd1151e3ee413d834b06ea0bdc0c594050542037c9e0894901e6242430580d90a79006e72a80151f75004e0058fbb002600540898e54802b1eb48c040139f7622dc43b8ebf0d0e467412081fd05624602005c01b22a2004c0059157229a1a1400a8faa8037002c31140158a061bf48af40138002454a005d14d0002002c8a8915311123eaa005c00122a6002c8ae8013000a133c7d540138002454c6b68faa8017004c75d86910d16002c8a5401380ba1a44094914a800b000400280112352033400d4005800200448a790f9000a395c10c80672305001600291a7235643e432e80131e7203bc8ca8ec114fa2c2a009c11300fe3b02002c00500de004c32f800f003646547de80012352179496b8d9f004a140c0ed8c7d01224bc42cb859d161611442b68e06800b000407791a91d8200148ca401380020042006cec50cce46da003c0ef1ca900167de850306722c2a001c1cb12f6310c12c802104120b24043400180021a2c0118003000e22bc4718005010100260898e34800b0014000801d0012004c60c800d0d1602ba009c005001a00fc0988036801b00342b480028013002400e800d000a034403b8015005e38d4158813f04de199473282c90852155442581a3002603c2017c023001a002400081e100921eb495a4023801200340028015007a3cd4788801d0046146460c8ef10f5a38b2011c009000e00340018005116e21dc79a801d007a3c4498b8e2d18323a1c0308f36800704d40019195003a008c42584fb0002000c00380090d161d9c8d3402380aa0032003c015000646b400280151e8200548c58015233a00741de81e1000e429c0208e5f18323b22009c64f00bd0036000868b00ee45340028f250006453c00a915722a2014c07e400980de0016017800500123acc1dd90fa80130024006856900610036006800500021a2c058400d8062008c002802f001a00240188013003a) (q (ReplayFast.packedGroup 3 0x6000800321f9001e87b80038006001c0068034800700040068009000e0044005801f0006003c75e8ed11d8635f42d783d10bca201c96b82c905aa514438480f6801f0004008800b00060864004800d1afa22dc45a865d0cca21dc401929b00320aac98b806907ae0eec007810909f650140164003800200240068003000e0044005801f1c4e39640678e66801b000400180110016001c00a8005001a004c7138e2d008215a2009c017001a00540028009000e0fe40ed80230cb9003600080110026000c00680830012000c1d0893925364ae40038e2714fa11541208769192a1a7c0608e5c801b000400a80050006) (ReplayFast.packedGroup 0 0x30782440c341800300023e8c0038503220218b4444802b0009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40918 : (runProg 6 (evenMask 217) (s40918,get4 s40918 0) p40918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h74 h82 h85 h89 h98 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have good : Claims4 f s40918 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3327,(R Z7277 u74 74),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z941,Z4763,(R Z7700 u89 89),Z941⟩,⟨Z1833,Z5702,Z1833,Z1833⟩,⟨(R u48 Z2402 48),Z6610,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z288,Z3505,Z7386,Z288⟩,⟨(R u32 Z1210 32),Z5072,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1993,Z5868,Z1993,Z1993⟩,⟨(R Z2679 u115 115),Z6872,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3708,(R (R (R Z7507 u21 21) u82 82) u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5247,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2144,(R Z6174 u74 74),Z2144,Z2144⟩,⟨Z2962,(R (R Z7056 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z652,Z3874,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z652⟩,⟨(R u96 Z1599 96),Z5440,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2273 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u117 Z3146 117),(R Z7181 u74 74),(R u117 Z3146 117),(R u117 Z3146 117)⟩⟩⟩,⟨⟨⟨Z178,Z3378,(R (R Z7309 u82 82) u89 89),Z178⟩,⟨Z1014,Z4825,(R Z7739 u98 98),Z1014⟩,⟨(R Z1868 u98 98),Z5739,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u112 Z2434 112),Z6704,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z310,Z3561,(R (R Z7426 u21 21) u85 85),Z310⟩,⟨Z1255,Z5116,Z1255,Z1255⟩,⟨Z2019,Z5966,Z2019,Z2019⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6920 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z545,Z3762,(R (R Z7527 u82 82) u98 98),Z545⟩,⟨Z1472,Z5283,Z1472,Z1472⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6212 u74 74),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3006,(R Z7093 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z680,Z4147,(R (R (R Z7649 u21 21) u85 85) u98 98),Z680⟩,⟨(R u32 Z1640 32),Z5476,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2309,(R (R Z6460 u21 21) u85 85),Z2309,Z2309⟩,⟨Z3191,(R (R Z7202 u74 74) u82 82),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3428,(R (R Z7334 u21 21) u85 85),(R u1 Z195 1)⟩,⟨Z1114,Z4926,Z7773,Z1114⟩,⟨(R u117 Z1907 117),Z5767,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u112 Z2473 112),(R Z6768 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3633,(R Z7446 u98 98),(R Z351 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5147,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2045 48),(R (R Z6055 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2807,(R (R Z6973 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z581,Z3821,(R Z7553 u82 82),Z581⟩,⟨Z1519,Z5359,Z1519,Z1519⟩,⟨Z2218,Z6278,Z2218,Z2218⟩,⟨Z3052,(R (R Z7113 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z740,Z4387,(R (R Z7665 u21 21) u85 85),Z740⟩,⟨(R u96 Z1657 96),Z5537,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2336,(R (R Z6484 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3225,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z250,Z3460,(R Z7354 u98 98),Z250⟩,⟨Z1168,Z5056,Z7843,Z1168⟩,⟨Z1954,Z5814,Z1954,Z1954⟩,⟨Z2645,(R (R Z6825 u21 21) u85 85),Z2645,Z2645⟩⟩,⟨⟨Z383,Z3663,Z7482,Z383⟩,⟨Z1394,Z5192,Z1394,Z1394⟩,⟨Z2084,Z6112,Z2084,Z2084⟩,⟨Z2840,(R Z6995 u98 98),Z2840,Z2840⟩⟩,⟨⟨Z622,Z3855,(R (R Z7578 u89 89) u98 98),Z622⟩,⟨(R u96 Z1557 96),Z5416,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2238,Z6328,Z2238,Z2238⟩,⟨Z3105,Z7142,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4615,(R (R Z7681 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5603,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2360 48),(R Z6552 u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7248 u74 74) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3337,(R Z7284 u74 74),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R Z962 u3 3) u51 51),Z4775,(R Z7709 u89 89),(R (R Z962 u3 3) u51 51)⟩,⟨Z1843,Z5713,Z1843,Z1843⟩,⟨(R u48 Z2406 48),Z6620,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z293,Z3515,(R Z7403 u82 82),Z293⟩,⟨(R u32 Z1218 32),Z5089,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1998,Z5872,Z1998,Z1998⟩,⟨(R u117 (R u113 Z2718 113) 117),(R Z6891 u98 98),(R u117 (R u113 Z2718 113) 117),(R u117 (R u113 Z2718 113) 117)⟩⟩,⟨⟨Z518,Z3719,(R (R (R Z7511 u21 21) u82 82) u85 85),Z518⟩,⟨(R u32 Z1432 32),Z5260,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2154,(R (R Z6180 u74 74) u82 82),Z2154,Z2154⟩,⟨(R (R Z2971 u50 50) u57 57),Z7062,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z657,Z3878,(R (R (R Z7637 u21 21) u85 85) u89 89),Z657⟩,⟨(R u96 Z1603 96),Z5450,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2280 112),Z6444,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3163,(R Z7186 u74 74),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z182,Z3394,(R Z7315 u82 82),Z182⟩,⟨Z1023,Z4899,(R Z7747 u98 98),Z1023⟩,⟨Z1873,Z5744,Z1873,Z1873⟩,⟨(R u48 Z2456 48),(R Z6731 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z326 u3 3),Z3589,(R (R Z7430 u21 21) u85 85),(R Z326 u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5127,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2023,Z5996,Z2023,Z2023⟩,⟨(R u117 Z2768 117),Z6929,(R u117 Z2768 117),(R u117 Z2768 117)⟩⟩,⟨⟨Z554,Z3767,(R Z7531 u82 82),Z554⟩,⟨Z1482,Z5293,Z1482,Z1482⟩,⟨Z2192,(R Z6232 u74 74),Z2192,Z2192⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7097 u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z697,Z4211,(R (R Z7653 u21 21) u85 85),Z697⟩,⟨(R u96 Z1645 96),Z5483,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2313,(R (R Z6464 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3202,(R (R Z7214 u74 74) u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3436,(R (R Z7338 u21 21) u85 85),(R u1 Z207 1)⟩,⟨Z1137,Z4959,Z7785,Z1137⟩,⟨Z1924,Z5787,Z1924,Z1924⟩,⟨(R u112 Z2477 112),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z356,Z3641,(R Z7452 u98 98),Z356⟩,⟨Z1360,Z5163,Z1360,Z1360⟩,⟨(R u112 Z2058 112),(R Z6063 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6977 u21 21) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z590,Z3826,(R Z7566 u82 82),Z590⟩,⟨(R u32 Z1523 32),Z5368,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2225,Z6290,Z2225,Z2225⟩,⟨Z3077,(R (R Z7117 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z749,Z4419,(R (R Z7669 u21 21) u85 85),Z749⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5547,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2342,(R (R Z6491 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3235,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z257,Z3465,(R Z7359 u98 98),Z257⟩,⟨Z1191,Z5060,Z1191,Z1191⟩,⟨Z1970,Z5831,Z1970,Z1970⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6830 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z403,Z3670,(R (R (R Z7489 u21 21) u82 82) u85 85),Z403⟩,⟨Z1405,Z5209,Z1405,Z1405⟩,⟨Z2110,(R (R Z6123 u21 21) u85 85),Z2110,Z2110⟩,⟨Z2865,Z7025,Z2865,Z2865⟩⟩,⟨⟨Z632,Z3860,(R Z7590 u98 98),Z632⟩,⟨(R u96 Z1561 96),Z5423,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2242,(R (R (R Z6353 u21 21) u82 82) u85 85),Z2242,Z2242⟩,⟨Z3121,Z7159,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4703,(R (R Z7685 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5624,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2364 48),(R Z6568 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7253 u74 74) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3352,(R (R Z7295 u21 21) u85 85),Z158⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4802,(R Z7716 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1852,Z5723,Z1852,Z1852⟩,⟨(R u48 Z2410 48),Z6648,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z297,Z3533,(R (R Z7411 u21 21) u85 85),Z297⟩,⟨(R u96 Z1232 96),Z5097,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,(R Z5887 u74 74),Z2007,Z2007⟩,⟨Z2734,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2734,Z2734⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3735,(R (R Z7518 u82 82) u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5264,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2159,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2159,Z2159⟩,⟨Z2991,(R (R Z7070 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z667,Z3882,(R (R (R Z7641 u21 21) u85 85) u89 89),Z667⟩,⟨(R u96 Z1607 96),Z5460,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3175,(R (R Z7192 u74 74) u98 98),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z186,Z3412,(R Z7319 u82 82),Z186⟩,⟨(R Z1037 u82 82),Z4906,(R Z7755 u98 98),(R Z1037 u82 82)⟩,⟨(R Z1892 u53 53),Z5748,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u48 Z2461 48),(R Z6748 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z335,Z3614,(R (R Z7434 u89 89) u98 98),Z335⟩,⟨Z1315,Z5139,Z1315,Z1315⟩,⟨Z2028,Z6018,Z2028,Z2028⟩,⟨Z2775,Z6939,Z2775,Z2775⟩⟩,⟨⟨(R Z562 u67 67),Z3774,(R Z7536 u82 82),(R Z562 u67 67)⟩,⟨Z1502,Z5305,Z1502,Z1502⟩,⟨Z2205,(R (R Z6245 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3032,Z7104,Z3032,Z3032⟩⟩,⟨⟨Z721,Z4309,(R (R Z7657 u21 21) u85 85),Z721⟩,⟨(R u96 Z1649 96),Z5501,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2319,(R (R Z6468 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3206,(R Z7219 u74 74),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3446,(R (R Z7342 u21 21) u85 85),(R u65 Z225 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4980,Z7811,(R (R Z1144 u82 82) u85 85)⟩,⟨Z1936,Z5796,Z1936,Z1936⟩,⟨(R u112 Z2481 112),(R Z6807 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z372,Z3647,Z7463,Z372⟩,⟨Z1371,Z5177,Z1371,Z1371⟩,⟨(R u112 Z2067 112),Z6070,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2821,(R (R Z6981 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z611,Z3831,(R (R Z7570 u21 21) u85 85),Z611⟩,⟨(R u32 Z1533 32),Z5372,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2229,(R (R Z6304 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3082,(R Z7122 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z765,Z4527,(R (R Z7673 u21 21) u85 85),Z765⟩,⟨(R Z1734 u2 2),Z5569,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2346,(R Z6524 u89 89),Z2346,Z2346⟩,⟨Z3258,(R (R Z7239 u74 74) u89 89),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z267,Z3491,Z7364,Z267⟩,⟨(R Z1196 u85 85),Z5064,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1974,Z5852,Z1974,Z1974⟩,⟨Z2671,(R Z6837 u89 89),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z447 65),Z3680,(R Z7498 u82 82),(R u65 Z447 65)⟩,⟨(R Z1409 u89 89),Z5217,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6134,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2887,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2887,Z2887⟩⟩,⟨⟨(R Z641 u9 9),Z3864,Z7609,(R Z641 u9 9)⟩,⟨(R u32 Z1575 32),Z5432,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2249 48),(R (R Z6361 u82 82) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7166,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4715,(R (R Z7689 u89 89) u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,Z5649,Z1818,Z1818⟩,⟨(R u112 Z2378 112),Z6580,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3319,(R Z7262 u74 74),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3366,Z7302,(R (R Z162 u2 2) u3 3)⟩,⟨Z992,Z4808,(R Z7724 u89 89),Z992⟩,⟨Z1864,Z5731,Z1864,Z1864⟩,⟨(R u112 Z2430 112),Z6680,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z303,Z3553,Z7419,Z303⟩,⟨(R u96 Z1242 96),Z5103,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2014,Z5943,Z2014,Z2014⟩,⟨Z2754,(R Z6910 u74 74),Z2754,Z2754⟩⟩,⟨⟨Z539,Z3758,(R (R Z7523 u82 82) u98 98),Z539⟩,⟨(R u96 Z1456 96),Z5272,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2183 u98 98),(R (R Z6196 u74 74) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7085 u82 82) u98 98),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z671,Z3886,(R (R (R Z7645 u21 21) u85 85) u98 98),Z671⟩,⟨(R u32 Z1631 32),Z5469,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2305,(R (R (R Z6456 u21 21) u85 85) u98 98),Z2305,Z2305⟩,⟨Z3181,(R Z7196 u74 74),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3420,Z7325,(R Z190 u67 67)⟩,⟨(R Z1041 u82 82),Z4915,(R Z7764 u98 98),(R Z1041 u82 82)⟩,⟨(R Z1897 u53 53),Z5757,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u48 Z2466 48),(R Z6756 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z346,Z3618,(R Z7439 u89 89),Z346⟩,⟨Z1327,Z5143,Z1327,Z1327⟩,⟨(R u48 Z2038 48),(R Z6035 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2787,(R Z6956 u82 82),Z2787,Z2787⟩⟩,⟨⟨Z567,Z3810,(R Z7542 u82 82),Z567⟩,⟨(R Z1515 u89 89),Z5314,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2211,(R Z6252 u89 89),Z2211,Z2211⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7109 u21 21) u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z736,Z4355,(R (R Z7661 u21 21) u85 85),Z736⟩,⟨(R u96 Z1653 96),Z5506,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2330,(R (R Z6476 u21 21) u85 85),Z2330,Z2330⟩,⟨Z3211,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3454,(R Z7347 u89 89),(R u65 Z238 65)⟩,⟨Z1148,Z5007,Z7825,Z1148⟩,⟨Z1946,Z5807,Z1946,Z1946⟩,⟨(R u112 Z2485 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z378,Z3656,Z7471,Z378⟩,⟨Z1376,Z5184,Z1376,Z1376⟩,⟨(R u112 Z2074 112),Z6096,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u117 Z2828 117),(R Z6991 u89 89),(R u117 Z2828 117),(R u117 Z2828 117)⟩⟩,⟨⟨Z616,Z3848,(R (R Z7574 u21 21) u85 85),Z616⟩,⟨(R u96 Z1547 96),Z5410,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2234,Z6315,Z2234,Z2234⟩,⟨Z3099,(R Z7130 u98 98),Z3099,Z3099⟩⟩,⟨⟨Z773,Z4551,(R (R Z7677 u21 21) u85 85),Z773⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R u48 Z2350 48),(R Z6538 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3262,(R (R Z7243 u74 74) u89 89),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z284,Z3498,Z7379,Z284⟩,⟨(R Z1200 u85 85),Z5068,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1983,Z5862,Z1983,Z1983⟩,⟨(R (R Z2675 u114 114) u115 115),Z6853,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z472,Z3701,(R (R (R Z7503 u21 21) u82 82) u85 85),Z472⟩,⟨(R u32 Z1418 32),Z5235,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6156,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z2892,(R Z7050 u74 74),Z2892,Z2892⟩⟩,⟨⟨Z647,Z3870,Z7627,Z647⟩,⟨(R u32 Z1579 32),Z5436,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2259 48),(R Z6400 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u117 Z3139 117),(R (R Z7177 u74 74) u89 89),(R u117 Z3139 117),(R u117 Z3139 117)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4731,(R (R Z7695 u89 89) u98 98),(R (R Z906 u2 2) u50 50)⟩,⟨Z1822,Z5668,Z1822,Z1822⟩,⟨(R u112 Z2388 112),Z6602,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3323,(R Z7271 u74 74),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R Z7280 u74 74),(R u65 Z20 65)⟩,⟨(R Z958 u51 51),Z4767,(R Z7702 u89 89),(R Z958 u51 51)⟩,⟨Z1834,Z5706,Z1834,Z1834⟩,⟨(R u48 Z2403 48),Z6612,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z289,Z3506,(R (R (R Z7399 u21 21) u82 82) u85 85),Z289⟩,⟨(R u32 Z1212 32),Z5077,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1994,Z5869,Z1994,Z1994⟩,⟨(R u117 (R u113 Z2708 113) 117),Z6881,(R u117 (R u113 Z2708 113) 117),(R u117 (R u113 Z2708 113) 117)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3710,(R (R (R Z7508 u21 21) u82 82) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5253,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2145,(R Z6175 u74 74),Z2145,Z2145⟩,⟨Z2965,(R Z7058 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z653,Z3875,(R (R (R Z7634 u21 21) u85 85) u89 89),Z653⟩,⟨(R u96 Z1600 96),Z5441,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2274 112),(R Z6408 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u117 Z3151 117),(R Z7183 u74 74),(R u117 Z3151 117),(R u117 Z3151 117)⟩⟩⟩,⟨⟨⟨Z179,Z3385,(R (R Z7310 u82 82) u98 98),Z179⟩,⟨Z1015,Z4854,(R Z7740 u98 98),Z1015⟩,⟨Z1869,Z5741,Z1869,Z1869⟩,⟨(R u112 Z2435 112),Z6708,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z314,Z3566,(R (R Z7427 u21 21) u85 85),Z314⟩,⟨(R Z1275 u9 9),Z5118,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2020,(R (R Z5983 u21 21) u85 85),Z2020,Z2020⟩,⟨(R u117 Z2762 117),(R Z6921 u89 89),(R u117 Z2762 117),(R u117 Z2762 117)⟩⟩,⟨⟨Z548,Z3763,(R (R Z7528 u82 82) u98 98),Z548⟩,⟨Z1473,Z5287,Z1473,Z1473⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6216 u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3009,(R Z7094 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z692,Z4171,(R (R (R Z7650 u21 21) u85 85) u98 98),Z692⟩,⟨(R u32 Z1642 32),Z5477,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2310,(R (R Z6461 u21 21) u85 85),Z2310,Z2310⟩,⟨Z3193,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3430,(R (R Z7335 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1115,Z4932,Z7774,Z1115⟩,⟨(R u117 Z1911 117),Z5771,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u112 Z2474 112),Z6777,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3635,(R Z7447 u98 98),(R Z352 u67 67)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5152,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2047 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z6974 u21 21) u85 85),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z586,Z3823,(R Z7555 u82 82),Z586⟩,⟨(R u32 Z1520 32),Z5360,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2219,Z6282,Z2219,Z2219⟩,⟨Z3054,(R (R Z7114 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z742,Z4391,(R (R Z7666 u21 21) u85 85),Z742⟩,⟨(R u96 Z1658 96),Z5540,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2339,(R (R Z6488 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3228,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z251,Z3462,(R Z7355 u98 98),Z251⟩,⟨(R Z1172 u21 21),Z5057,Z7844,(R Z1172 u21 21)⟩,⟨Z1959,Z5815,Z1959,Z1959⟩,⟨Z2646,(R (R Z6826 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z385,Z3665,Z7484,Z385⟩,⟨Z1395,Z5197,Z1395,Z1395⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6114 u82 82),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2841,(R Z6999 u98 98),Z2841,Z2841⟩⟩,⟨⟨Z626,Z3856,(R Z7583 u89 89),Z626⟩,⟨(R u96 Z1558 96),Z5417,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2239,Z6340,Z2239,Z2239⟩,⟨Z3108,Z7145,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4635,(R (R Z7682 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5618,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2361 48),(R Z6560 u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7249 u74 74) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3339,(R Z7288 u74 74),(R u65 Z62 65)⟩,⟨Z967,Z4779,(R Z7712 u89 89),Z967⟩,⟨Z1844,Z5720,Z1844,Z1844⟩,⟨(R u48 Z2407 48),Z6624,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z294,Z3528,(R Z7404 u82 82),Z294⟩,⟨(R u32 Z1219 32),Z5091,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1999,Z5875,Z1999,Z1999⟩,⟨(R u117 (R u113 Z2719 113) 117),Z6893,(R u117 (R u113 Z2719 113) 117),(R u117 (R u113 Z2719 113) 117)⟩⟩,⟨⟨Z519,Z3722,(R (R Z7513 u82 82) u89 89),Z519⟩,⟨(R u96 Z1440 96),Z5261,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2155,(R Z6182 u74 74),Z2155,Z2155⟩,⟨Z2984,Z7064,Z2984,Z2984⟩⟩,⟨⟨Z660,Z3879,(R (R (R Z7638 u21 21) u85 85) u89 89),Z660⟩,⟨(R u96 Z1604 96),Z5454,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2281 112),Z6446,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3165,(R (R Z7188 u74 74) u82 82),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z183,Z3395,(R Z7316 u82 82),Z183⟩,⟨Z1024,Z4902,(R Z7748 u98 98),Z1024⟩,⟨Z1875,Z5745,Z1875,Z1875⟩,⟨(R u48 Z2457 48),Z6732,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z329,Z3595,(R (R Z7431 u21 21) u85 85),Z329⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨Z2024,Z5999,Z2024,Z2024⟩,⟨(R u117 Z2769 117),Z6930,(R u117 Z2769 117),(R u117 Z2769 117)⟩⟩,⟨⟨Z557,Z3769,(R Z7532 u82 82),Z557⟩,⟨Z1485,Z5298,Z1485,Z1485⟩,⟨Z2199,Z6236,Z2199,Z2199⟩,⟨(R (R Z3023 u51 51) u57 57),Z7099,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z705,Z4223,(R (R Z7654 u21 21) u85 85),Z705⟩,⟨(R u96 Z1646 96),Z5490,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2314,(R (R Z6465 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3203,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3437,(R (R Z7339 u21 21) u85 85),(R u1 Z212 1)⟩,⟨Z1141,Z4962,Z7794,Z1141⟩,⟨Z1930,Z5788,Z1930,Z1930⟩,⟨(R u112 Z2478 112),(R (R Z6795 u82 82) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z357,Z3642,Z7455,Z357⟩,⟨Z1362,Z5167,Z1362,Z1362⟩,⟨(R u112 Z2061 112),(R Z6064 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u117 Z2815 117),(R (R Z6978 u21 21) u85 85),(R u117 Z2815 117),(R u117 Z2815 117)⟩⟩,⟨⟨Z591,Z3827,(R (R (R Z7567 u21 21) u85 85) u89 89),Z591⟩,⟨(R u32 Z1530 32),Z5369,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2226,(R Z6296 u82 82),Z2226,Z2226⟩,⟨Z3078,(R (R Z7118 u89 89) u98 98),Z3078,Z3078⟩⟩,⟨⟨Z761,Z4471,(R (R Z7670 u21 21) u85 85),Z761⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5550,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2343,(R (R Z6492 u21 21) u85 85),Z2343,Z2343⟩,⟨Z3236,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z261,Z3467,(R Z7360 u98 98),Z261⟩,⟨Z1192,Z5061,Z1192,Z1192⟩,⟨(R Z1971 u98 98),Z5833,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6831 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z404,Z3672,(R (R Z7490 u82 82) u89 89),Z404⟩,⟨Z1406,Z5211,Z1406,Z1406⟩,⟨Z2113,(R (R Z6124 u21 21) u85 85),Z2113,Z2113⟩,⟨Z2866,(R Z7037 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z633,Z3861,(R Z7594 u98 98),Z633⟩,⟨Z1570,Z5427,Z1570,Z1570⟩,⟨(R u48 Z2243 48),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7161,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4707,(R (R Z7686 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5625,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2375 112),Z6570,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7255 u74 74) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3357,(R Z7296 u89 89),Z159⟩,⟨Z989,Z4803,(R Z7717 u89 89),Z989⟩,⟨Z1853,Z5727,Z1853,Z1853⟩,⟨(R u48 Z2411 48),Z6652,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z298,Z3536,(R Z7412 u89 89),Z298⟩,⟨(R u96 Z1235 96),Z5098,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2009,(R (R Z5907 u21 21) u85 85),Z2009,Z2009⟩,⟨Z2748,(R (R Z6906 u74 74) u89 89),Z2748,Z2748⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3739,(R (R Z7520 u82 82) u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5265,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2162,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2162,Z2162⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7082 u82 82),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z668,Z3883,(R (R (R Z7642 u21 21) u85 85) u89 89),Z668⟩,⟨(R u96 Z1608 96),Z5464,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2292,(R (R (R Z6453 u21 21) u85 85) u98 98),Z2292,Z2292⟩,⟨Z3176,(R Z7193 u74 74),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z187,Z3413,(R (R Z7320 u21 21) u85 85),Z187⟩,⟨(R Z1038 u82 82),Z4909,(R Z7757 u98 98),(R Z1038 u82 82)⟩,⟨Z1893,Z5750,Z1893,Z1893⟩,⟨(R u48 Z2462 48),(R (R Z6750 u74 74) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z336,Z3615,(R Z7435 u89 89),Z336⟩,⟨Z1316,Z5140,Z1316,Z1316⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨Z2776,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2776,Z2776⟩⟩,⟨⟨(R Z563 u67 67),Z3793,(R Z7538 u82 82),(R Z563 u67 67)⟩,⟨Z1508,Z5306,Z1508,Z1508⟩,⟨Z2206,(R (R Z6246 u21 21) u85 85),Z2206,Z2206⟩,⟨Z3035,Z7105,Z3035,Z3035⟩⟩,⟨⟨(R Z723 u74 74),Z4315,(R (R Z7658 u21 21) u85 85),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),Z5503,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2326,(R (R Z6470 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3207,(R Z7220 u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3447,(R (R Z7343 u89 89) u98 98),(R u65 Z227 65)⟩,⟨(R Z1145 u85 85),Z4984,Z7816,(R Z1145 u85 85)⟩,⟨Z1941,Z5799,Z1941,Z1941⟩,⟨(R u112 Z2482 112),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z374,Z3649,Z7468,Z374⟩,⟨Z1372,Z5178,Z1372,Z1372⟩,⟨(R u112 Z2070 112),Z6076,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2822,(R (R Z6982 u89 89) u98 98),Z2822,Z2822⟩⟩,⟨⟨(R Z612 u74 74),Z3832,(R (R Z7571 u21 21) u85 85),(R Z612 u74 74)⟩,⟨(R u32 Z1534 32),Z5381,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2230,(R Z6308 u89 89),Z2230,Z2230⟩,⟨Z3086,(R Z7123 u89 89),Z3086,Z3086⟩⟩,⟨⟨Z768,Z4535,(R (R Z7674 u21 21) u85 85),Z768⟩,⟨(R (R Z1735 u2 2) u50 50),Z5579,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2347,(R Z6528 u89 89),Z2347,Z2347⟩,⟨Z3259,(R (R Z7240 u74 74) u89 89),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3493,Z7370,(R Z269 u2 2)⟩,⟨(R Z1197 u85 85),Z5065,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z1975 u98 98),Z5853,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2672,(R Z6839 u98 98),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z450 65),Z3684,(R Z7499 u82 82),(R u65 Z450 65)⟩,⟨(R Z1410 u89 89),Z5224,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2131 u97 97),Z6136,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2888,(R (R Z7043 u74 74) u98 98),Z2888,Z2888⟩⟩,⟨⟨(R Z643 u9 9),Z3866,Z7610,(R Z643 u9 9)⟩,⟨(R u32 Z1576 32),Z5433,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2253 48),(R Z6380 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7173 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4719,(R (R Z7690 u89 89) u98 98),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,Z5652,Z1819,Z1819⟩,⟨(R u112 Z2385 112),Z6582,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3320,(R Z7265 u74 74),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3370,Z7303,(R (R Z163 u2 2) u3 3)⟩,⟨Z993,Z4809,(R Z7730 u89 89),Z993⟩,⟨(R Z1865 u98 98),Z5733,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2431 112),Z6686,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z304,Z3555,(R (R (R Z7423 u21 21) u85 85) u89 89),Z304⟩,⟨(R u96 Z1244 96),Z5104,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2015,Z5951,Z2015,Z2015⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6911 u74 74),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z541,Z3759,(R (R Z7524 u82 82) u98 98),Z541⟩,⟨(R u96 Z1457 96),Z5278,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6202 u74 74),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z2998 u114 114),(R Z7087 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z676,Z3983,(R (R (R Z7646 u21 21) u85 85) u98 98),Z676⟩,⟨(R u32 Z1633 32),Z5470,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2306,(R (R Z6457 u21 21) u85 85),Z2306,Z2306⟩,⟨Z3182,(R Z7197 u74 74),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3422,Z7331,(R Z191 u67 67)⟩,⟨Z1095,Z4916,(R Z7768 u98 98),Z1095⟩,⟨Z1899,Z5759,Z1899,Z1899⟩,⟨(R u48 Z2467 48),(R Z6761 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3619,(R Z7442 u89 89),(R Z347 u67 67)⟩,⟨Z1330,Z5144,Z1330,Z1330⟩,⟨(R u48 Z2039 48),Z6044,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2795,(R (R Z6959 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z568,Z3813,(R Z7545 u82 82),Z568⟩,⟨(R Z1516 u85 85),Z5323,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2212,Z6270,Z2212,Z2212⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7110 u21 21) u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z737,Z4363,(R (R Z7662 u21 21) u85 85),Z737⟩,⟨(R u96 Z1654 96),Z5508,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2332,(R (R Z6478 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3222,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3455,(R Z7348 u89 89),(R Z244 u85 85)⟩,⟨Z1155,Z5011,Z7830,Z1155⟩,⟨Z1948,Z5809,Z1948,Z1948⟩,⟨(R u112 Z2487 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z379,Z3658,Z7474,Z379⟩,⟨Z1380,Z5185,Z1380,Z1380⟩,⟨(R u112 Z2076 112),Z6098,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 Z2829 117),(R Z6992 u98 98),(R u117 Z2829 117),(R u117 Z2829 117)⟩⟩,⟨⟨(R Z617 u74 74),Z3849,(R (R Z7575 u21 21) u85 85),(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z5411,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2235,Z6319,Z2235,Z2235⟩,⟨Z3101,(R Z7133 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z774,Z4605,(R (R Z7678 u21 21) u85 85),Z774⟩,⟨Z1770,Z5592,Z1770,Z1770⟩,⟨(R u48 Z2351 48),(R Z6540 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,(R (R Z7245 u74 74) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z285,Z3500,Z7380,Z285⟩,⟨(R u32 Z1203 32),Z5069,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1989,Z5864,Z1989,Z1989⟩,⟨(R (R Z2676 u114 114) u115 115),Z6860,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z475,Z3703,(R (R (R Z7504 u21 21) u82 82) u85 85),Z475⟩,⟨(R u32 Z1419 32),Z5236,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z6160,Z2136,Z2136⟩,⟨Z2946,(R Z7051 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z648,Z3871,Z7628,Z648⟩,⟨(R u32 Z1580 32),Z5437,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2260 48),(R (R Z6401 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u117 Z3140 117),(R (R Z7178 u74 74) u98 98),(R u117 Z3140 117),(R u117 Z3140 117)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4742,(R (R Z7696 u89 89) u98 98),(R (R Z907 u2 2) u50 50)⟩,⟨Z1825,Z5669,Z1825,Z1825⟩,⟨(R u112 Z2389 112),Z6604,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,(R Z7273 u74 74),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R Z7281 u74 74),(R u65 Z21 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4769,(R Z7704 u89 89),(R (R Z959 u3 3) u51 51)⟩,⟨Z1839,Z5707,Z1839,Z1839⟩,⟨(R u48 Z2404 48),Z6614,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z290,Z3510,(R (R Z7401 u82 82) u98 98),Z290⟩,⟨(R u32 Z1215 32),Z5083,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1996,Z5870,Z1996,Z1996⟩,⟨(R u117 (R u113 Z2712 113) 117),(R Z6884 u74 74),(R u117 (R u113 Z2712 113) 117),(R u117 (R u113 Z2712 113) 117)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3715,(R (R (R Z7509 u21 21) u82 82) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1430 32),Z5258,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2146,(R Z6176 u74 74),Z2146,Z2146⟩,⟨(R (R Z2968 u50 50) u57 57),Z7060,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z654,Z3876,(R (R (R Z7635 u21 21) u85 85) u89 89),Z654⟩,⟨(R u96 Z1601 96),Z5442,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2275 112),Z6428,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3154 u121 121),(R Z7184 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z180,Z3392,(R Z7312 u82 82),Z180⟩,⟨Z1021,Z4858,(R Z7741 u98 98),Z1021⟩,⟨(R Z1870 u98 98),Z5742,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u112 Z2436 112),Z6710,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z315,Z3572,(R (R Z7428 u21 21) u85 85),Z315⟩,⟨(R (R Z1278 u9 9) u57 57),Z5122,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2021,(R (R Z5984 u21 21) u85 85),Z2021,Z2021⟩,⟨(R u117 Z2763 117),(R Z6922 u98 98),(R u117 Z2763 117),(R u117 Z2763 117)⟩⟩,⟨⟨Z550,Z3764,(R (R Z7529 u82 82) u98 98),Z550⟩,⟨Z1476,Z5288,Z1476,Z1476⟩,⟨Z2189,(R Z6224 u74 74),Z2189,Z2189⟩,⟨Z3018,(R (R Z7095 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z694,Z4187,(R (R (R Z7651 u21 21) u85 85) u98 98),Z694⟩,⟨(R u96 Z1643 96),Z5478,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2311,(R (R Z6462 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3194,(R (R (R Z7205 u74 74) u82 82) u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3433,(R (R Z7336 u21 21) u85 85),(R u1 Z201 1)⟩,⟨(R Z1119 u21 21),Z4953,Z7779,(R Z1119 u21 21)⟩,⟨Z1912,Z5784,Z1912,Z1912⟩,⟨(R u112 Z2475 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z353,Z3637,(R Z7449 u98 98),Z353⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5160,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2048 48),(R Z6060 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6975 u21 21) u85 85),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z587,Z3824,(R Z7556 u82 82),Z587⟩,⟨(R u32 Z1521 32),Z5363,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2223,Z6284,Z2223,Z2223⟩,⟨Z3073,(R (R Z7115 u21 21) u85 85),Z3073,Z3073⟩⟩,⟨⟨Z747,Z4407,(R (R Z7667 u21 21) u85 85),Z747⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5541,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2340,(R (R Z6489 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3233,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z255,Z3463,(R Z7356 u98 98),Z255⟩,⟨Z1173,Z5058,Z7851,Z1173⟩,⟨Z1960,Z5816,Z1960,Z1960⟩,⟨Z2647,(R (R Z6827 u21 21) u85 85),Z2647,Z2647⟩⟩,⟨⟨Z386,Z3666,Z7485,Z386⟩,⟨Z1403,Z5203,Z1403,Z1403⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6116 u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2861,(R Z7000 u98 98),Z2861,Z2861⟩⟩,⟨⟨Z627,Z3858,(R Z7585 u89 89),Z627⟩,⟨(R u96 Z1559 96),Z5418,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2240,Z6344,Z2240,Z2240⟩,⟨Z3109,Z7149,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4647,(R (R Z7683 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5621,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2362 48),(R Z6564 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7250 u74 74) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3341,(R Z7291 u74 74),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4798,(R Z7713 u89 89),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1850,Z5721,Z1850,Z1850⟩,⟨(R u48 Z2408 48),Z6628,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z295,Z3530,(R Z7408 u82 82),Z295⟩,⟨(R u32 Z1221 32),Z5093,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2002,Z5879,Z2002,Z2002⟩,⟨(R u117 (R u113 Z2724 113) 117),(R Z6901 u74 74),(R u117 (R u113 Z2724 113) 117),(R u117 (R u113 Z2724 113) 117)⟩⟩,⟨⟨Z522,Z3724,(R (R Z7514 u82 82) u89 89),Z522⟩,⟨(R u96 Z1444 96),Z5262,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2156,(R Z6184 u74 74),Z2156,Z2156⟩,⟨Z2985,Z7066,Z2985,Z2985⟩⟩,⟨⟨Z665,Z3880,(R (R (R Z7639 u21 21) u85 85) u89 89),Z665⟩,⟨(R u96 Z1605 96),Z5455,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3166,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z184,Z3397,(R Z7317 u82 82),Z184⟩,⟨Z1025,Z4903,(R Z7751 u98 98),Z1025⟩,⟨Z1880,Z5746,Z1880,Z1880⟩,⟨(R u48 Z2458 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z330,Z3596,(R (R Z7432 u21 21) u85 85),Z330⟩,⟨Z1309,Z5133,Z1309,Z1309⟩,⟨Z2025,Z6008,Z2025,Z2025⟩,⟨(R u117 Z2770 117),Z6931,(R u117 Z2770 117),(R u117 Z2770 117)⟩⟩,⟨⟨(R Z559 u67 67),Z3771,(R Z7534 u82 82),(R Z559 u67 67)⟩,⟨Z1489,Z5303,Z1489,Z1489⟩,⟨Z2203,(R Z6240 u82 82),Z2203,Z2203⟩,⟨(R (R Z3025 u51 51) u57 57),Z7100,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z706,Z4235,(R (R Z7655 u21 21) u85 85),Z706⟩,⟨(R u96 Z1647 96),Z5493,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2315,(R (R Z6466 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3204,(R (R Z7216 u74 74) u89 89),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3439,(R (R Z7340 u21 21) u85 85),(R Z218 u21 21)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4964,Z7795,(R (R Z1142 u82 82) u85 85)⟩,⟨Z1931,Z5792,Z1931,Z1931⟩,⟨(R u112 Z2479 112),(R Z6803 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z365,Z3644,Z7456,Z365⟩,⟨Z1363,Z5171,Z1363,Z1363⟩,⟨(R u112 Z2064 112),Z6067,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u117 Z2816 117),(R (R Z6979 u21 21) u85 85),(R u117 Z2816 117),(R u117 Z2816 117)⟩⟩,⟨⟨Z599,Z3829,(R (R (R Z7568 u21 21) u85 85) u98 98),Z599⟩,⟨(R u32 Z1531 32),Z5370,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2227,(R (R Z6302 u21 21) u85 85),Z2227,Z2227⟩,⟨Z3080,(R Z7120 u89 89),Z3080,Z3080⟩⟩,⟨⟨Z763,Z4515,(R (R Z7671 u21 21) u85 85),Z763⟩,⟨Z1723,Z5557,Z1723,Z1723⟩,⟨Z2344,(R (R Z6496 u89 89) u98 98),Z2344,Z2344⟩,⟨Z3248,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z262,Z3488,(R Z7361 u98 98),Z262⟩,⟨Z1193,Z5062,Z1193,Z1193⟩,⟨(R Z1972 u98 98),Z5837,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6832 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z405,Z3675,(R Z7494 u82 82),Z405⟩,⟨(R Z1407 u89 89),Z5213,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2116,(R Z6130 u98 98),Z2116,Z2116⟩,⟨Z2867,(R Z7038 u74 74),Z2867,Z2867⟩⟩,⟨⟨Z634,Z3862,(R Z7596 u98 98),Z634⟩,⟨(R u32 Z1573 32),Z5429,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2247 48),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7162,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4709,(R (R Z7687 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5634,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2376 112),Z6572,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,(R (R Z7256 u74 74) u98 98),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3359,(R Z7297 u98 98),Z160⟩,⟨Z990,Z4804,(R Z7720 u89 89),Z990⟩,⟨Z1854,Z5729,Z1854,Z1854⟩,⟨(R u112 Z2428 112),Z6664,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z299,Z3540,(R Z7413 u98 98),Z299⟩,⟨(R u96 Z1236 96),Z5100,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,(R Z5914 u98 98),Z2010,Z2010⟩,⟨Z2749,(R (R Z6907 u74 74) u98 98),Z2749,Z2749⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3741,(R (R Z7521 u82 82) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5266,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2165,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2165,Z2165⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R (R Z7083 u21 21) u82 82) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z669,Z3884,(R (R (R Z7643 u21 21) u85 85) u98 98),Z669⟩,⟨(R u32 Z1628 32),Z5467,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2295,(R (R (R Z6454 u21 21) u85 85) u98 98),Z2295,Z2295⟩,⟨Z3179,(R Z7194 u74 74),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3417,(R Z7321 u89 89),(R Z188 u67 67)⟩,⟨(R Z1039 u82 82),Z4910,(R Z7758 u98 98),(R Z1039 u82 82)⟩,⟨(R Z1894 u53 53),Z5751,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u48 Z2463 48),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z341,Z3616,(R Z7437 u89 89),Z341⟩,⟨Z1317,Z5141,Z1317,Z1317⟩,⟨(R u48 Z2032 48),Z6022,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2780,(R (R Z6948 u82 82) u89 89),Z2780,Z2780⟩⟩,⟨⟨(R Z564 u67 67),Z3794,(R Z7539 u82 82),(R Z564 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5308,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2209,(R (R Z6247 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3044,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z724,Z4319,(R (R Z7659 u21 21) u85 85),Z724⟩,⟨(R u96 Z1651 96),Z5504,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2327,(R (R Z6472 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3208,(R Z7223 u74 74),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3451,(R Z7344 u89 89),(R u65 Z231 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4985,Z7817,(R (R Z1146 u82 82) u85 85)⟩,⟨Z1943,Z5800,Z1943,Z1943⟩,⟨(R u112 Z2483 112),(R (R (R Z6819 u21 21) u85 85) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z375,Z3651,Z7469,Z375⟩,⟨Z1374,Z5179,Z1374,Z1374⟩,⟨(R u112 Z2071 112),Z6080,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2823,(R Z6985 u89 89),Z2823,Z2823⟩⟩,⟨⟨(R Z613 u74 74),Z3842,(R (R Z7572 u21 21) u85 85),(R Z613 u74 74)⟩,⟨(R u32 Z1535 32),Z5386,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2231,(R Z6311 u98 98),Z2231,Z2231⟩,⟨Z3087,(R Z7125 u89 89),Z3087,Z3087⟩⟩,⟨⟨Z771,Z4539,(R (R Z7675 u21 21) u85 85),Z771⟩,⟨(R (R Z1736 u2 2) u50 50),Z5580,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2348,(R Z6532 u89 89),Z2348,Z2348⟩,⟨Z3260,(R (R Z7241 u74 74) u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3495,Z7375,(R Z272 u2 2)⟩,⟨(R Z1198 u85 85),Z5066,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z1976 u98 98),Z5855,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2673,(R Z6840 u98 98),Z2673,Z2673⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3697,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1412 u89 89),Z5227,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6148,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z2890,(R Z7045 u74 74),Z2890,Z2890⟩⟩,⟨⟨(R Z644 u9 9),Z3868,Z7615,(R Z644 u9 9)⟩,⟨(R u32 Z1577 32),Z5434,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2254 48),(R Z6382 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u117 Z3133 117),(R (R Z7174 u74 74) u82 82),(R u117 Z3133 117),(R u117 Z3133 117)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4721,(R (R Z7693 u89 89) u98 98),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1820,Z5658,Z1820,Z1820⟩,⟨(R u112 Z2386 112),Z6586,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3321,(R Z7269 u74 74),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3372,(R Z7307 u82 82),(R (R Z164 u2 2) u3 3)⟩,⟨Z999,Z4810,(R Z7734 u98 98),Z999⟩,⟨(R Z1866 u98 98),Z5734,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2432 112),Z6688,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z308,Z3559,(R (R (R Z7424 u21 21) u85 85) u98 98),Z308⟩,⟨(R u96 Z1245 96),Z5110,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,(R Z5963 u74 74),Z2016,Z2016⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6914 u74 74),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z542,Z3760,(R (R Z7525 u82 82) u98 98),Z542⟩,⟨(R u96 Z1458 96),Z5280,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2185 u74 74),(R Z6207 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2999,(R Z7089 u82 82),Z2999,Z2999⟩⟩,⟨⟨Z678,Z3995,(R (R (R Z7647 u21 21) u85 85) u98 98),Z678⟩,⟨(R u32 Z1636 32),Z5473,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2307,(R (R Z6458 u21 21) u85 85),Z2307,Z2307⟩,⟨Z3184,(R Z7198 u74 74),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3424,(R (R (R Z7332 u21 21) u85 85) u89 89),(R Z192 u67 67)⟩,⟨Z1108,Z4919,Z7769,Z1108⟩,⟨(R u117 Z1900 117),Z5764,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u48 Z2471 48),(R Z6762 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3620,(R Z7443 u89 89),(R Z348 u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5145,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2041 48),Z6052,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2796,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2796,Z2796⟩⟩,⟨⟨Z569,Z3817,(R Z7547 u82 82),Z569⟩,⟨(R (R Z1517 u85 85) u89 89),Z5330,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2214,Z6272,Z2214,Z2214⟩,⟨(R Z3050 u115 115),(R (R Z7111 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z738,Z4367,(R (R Z7663 u21 21) u85 85),Z738⟩,⟨(R u96 Z1655 96),Z5514,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2333,(R (R Z6480 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3223,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z247,Z3456,(R Z7350 u89 89),Z247⟩,⟨Z1166,Z5027,Z7831,Z1166⟩,⟨Z1950,Z5811,Z1950,Z1950⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6823 u21 21) u85 85),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z380,Z3660,Z7476,Z380⟩,⟨Z1383,Z5186,Z1383,Z1383⟩,⟨Z2079,(R Z6102 u74 74),Z2079,Z2079⟩,⟨Z2833,(R Z6993 u98 98),Z2833,Z2833⟩⟩,⟨⟨Z618,Z3852,(R (R Z7576 u21 21) u85 85),Z618⟩,⟨(R u96 Z1549 96),Z5413,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2236,Z6320,Z2236,Z2236⟩,⟨Z3103,(R Z7135 u98 98),Z3103,Z3103⟩⟩,⟨⟨Z775,Z4607,(R (R Z7679 u21 21) u85 85),Z775⟩,⟨(R Z1786 u51 51),Z5597,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2352 48),(R Z6544 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7246 u74 74) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z286,Z3501,Z7381,Z286⟩,⟨(R u32 Z1206 32),Z5070,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,Z5866,Z1990,Z1990⟩,⟨(R (R Z2677 u114 114) u115 115),Z6862,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z478,Z3704,(R (R (R Z7505 u21 21) u82 82) u85 85),Z478⟩,⟨(R u32 Z1420 32),Z5241,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2138,Z6164,Z2138,Z2138⟩,⟨Z2958,Z7053,Z2958,Z2958⟩⟩,⟨⟨Z650,Z3872,Z7629,Z650⟩,⟨(R u32 Z1581 32),Z5438,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2261 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,(R Z7179 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4751,(R Z7698 u89 89),(R (R Z908 u2 2) u50 50)⟩,⟨Z1828,Z5673,Z1828,Z1828⟩,⟨(R u112 Z2390 112),Z6606,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3325,(R Z7274 u74 74),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3335,(R Z7282 u74 74),(R u65 Z28 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4773,(R Z7705 u89 89),(R (R Z960 u3 3) u51 51)⟩,⟨Z1840,Z5712,Z1840,Z1840⟩,⟨(R u48 Z2405 48),Z6616,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z291,Z3514,(R Z7402 u82 82),Z291⟩,⟨(R u32 Z1216 32),Z5087,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1997,Z5871,Z1997,Z1997⟩,⟨(R u117 (R u113 Z2713 113) 117),(R (R Z6889 u21 21) u85 85),(R u117 (R u113 Z2713 113) 117),(R u117 (R u113 Z2713 113) 117)⟩⟩,⟨⟨Z512,Z3716,(R (R (R Z7510 u21 21) u82 82) u85 85),Z512⟩,⟨(R u32 Z1431 32),Z5259,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2151,(R (R Z6178 u74 74) u82 82),Z2151,Z2151⟩,⟨(R (R Z2970 u50 50) u57 57),Z7061,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z656,Z3877,(R (R (R Z7636 u21 21) u85 85) u89 89),Z656⟩,⟨(R u96 Z1602 96),Z5445,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2279 112),Z6440,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,(R Z7185 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z181,Z3393,(R Z7314 u82 82),Z181⟩,⟨Z1022,Z4863,(R Z7746 u98 98),Z1022⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,⟨(R u112 Z2437 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z316,Z3579,(R (R Z7429 u21 21) u85 85),Z316⟩,⟨(R (R Z1279 u9 9) u57 57),Z5123,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2022,(R Z5992 u98 98),Z2022,Z2022⟩,⟨(R u117 Z2764 117),Z6927,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z551,Z3765,(R (R Z7530 u82 82) u98 98),Z551⟩,⟨Z1479,Z5291,Z1479,Z1479⟩,⟨Z2191,(R Z6230 u74 74),Z2191,Z2191⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7096 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z695,Z4199,(R (R Z7652 u21 21) u85 85),Z695⟩,⟨(R u96 Z1644 96),Z5479,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2312,(R (R Z6463 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3201,(R (R Z7206 u74 74) u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3434,(R (R Z7337 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z1121,Z4957,Z7784,Z1121⟩,⟨(R Z1919 u97 97),Z5785,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u112 Z2476 112),(R Z6782 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z354,Z3639,(R Z7450 u98 98),Z354⟩,⟨(R (R Z1359 u74 74) u82 82),Z5161,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2050 48),(R Z6062 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6976 u21 21) u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z588,Z3825,(R Z7562 u82 82),Z588⟩,⟨(R u32 Z1522 32),Z5365,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2224,Z6288,Z2224,Z2224⟩,⟨Z3075,(R (R Z7116 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z748,Z4415,(R (R Z7668 u21 21) u85 85),Z748⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5543,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2341,(R (R Z6490 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3234,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z256,Z3464,(R Z7358 u98 98),Z256⟩,⟨Z1180,Z5059,Z1180,Z1180⟩,⟨Z1966,Z5830,Z1966,Z1966⟩,⟨Z2648,(R (R Z6828 u21 21) u85 85),Z2648,Z2648⟩⟩,⟨⟨Z392,Z3668,Z7487,Z392⟩,⟨Z1404,Z5208,Z1404,Z1404⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6122 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2864,Z7020,Z2864,Z2864⟩⟩,⟨⟨Z628,Z3859,(R Z7588 u98 98),Z628⟩,⟨(R u96 Z1560 96),Z5422,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2241,Z6348,Z2241,Z2241⟩,⟨Z3115,Z7150,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4701,(R (R Z7684 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z5623,Z1796,Z1796⟩,⟨(R u48 Z2363 48),(R Z6566 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7251 u74 74) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3351,(R Z7292 u74 74),Z141⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4800,(R Z7715 u89 89),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1851,Z5722,Z1851,Z1851⟩,⟨(R u48 Z2409 48),Z6636,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z296,Z3531,(R Z7410 u82 82),Z296⟩,⟨(R u96 Z1229 96),Z5095,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2004,Z5883,Z2004,Z2004⟩,⟨(R u117 (R Z2731 u85 85) 117),(R (R Z6903 u74 74) u82 82),(R u117 (R Z2731 u85 85) 117),(R u117 (R Z2731 u85 85) 117)⟩⟩,⟨⟨Z531,Z3733,(R (R Z7515 u82 82) u89 89),Z531⟩,⟨(R u96 Z1445 96),Z5263,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2158,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2158,Z2158⟩,⟨Z2988,Z7067,Z2988,Z2988⟩⟩,⟨⟨Z666,Z3881,(R (R (R Z7640 u21 21) u85 85) u89 89),Z666⟩,⟨(R u96 Z1606 96),Z5459,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3167,(R (R Z7191 u74 74) u89 89),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z185,Z3399,(R Z7318 u82 82),Z185⟩,⟨(R Z1036 u82 82),Z4904,(R Z7753 u98 98),(R Z1036 u82 82)⟩,⟨Z1886,Z5747,Z1886,Z1886⟩,⟨(R u48 Z2459 48),Z6740,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z334,Z3613,(R (R Z7433 u21 21) u85 85),Z334⟩,⟨Z1312,Z5138,Z1312,Z1312⟩,⟨Z2027,Z6014,Z2027,Z2027⟩,⟨Z2774,(R (R Z6934 u21 21) u85 85),Z2774,Z2774⟩⟩,⟨⟨(R Z560 u67 67),Z3773,(R Z7535 u82 82),(R Z560 u67 67)⟩,⟨(R Z1490 u21 21),Z5304,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2204,Z6244,Z2204,Z2204⟩,⟨Z3031,Z7102,Z3031,Z3031⟩⟩,⟨⟨(R Z720 u74 74),Z4271,(R (R Z7656 u21 21) u85 85),(R Z720 u74 74)⟩,⟨(R u96 Z1648 96),Z5499,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2318,(R (R Z6467 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3205,(R (R Z7217 u74 74) u98 98),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3445,(R (R Z7341 u21 21) u85 85),(R u65 Z221 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4979,Z7807,(R (R Z1143 u82 82) u85 85)⟩,⟨Z1934,Z5794,Z1934,Z1934⟩,⟨(R u112 Z2480 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z366,Z3645,Z7458,Z366⟩,⟨Z1370,Z5173,Z1370,Z1370⟩,⟨(R u112 Z2065 112),Z6068,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2817 117),(R (R Z6980 u21 21) u85 85),(R u117 Z2817 117),(R u117 Z2817 117)⟩⟩,⟨⟨Z600,Z3830,(R (R Z7569 u21 21) u85 85),Z600⟩,⟨(R u32 Z1532 32),Z5371,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2228,(R (R Z6303 u21 21) u85 85),Z2228,Z2228⟩,⟨Z3081,(R Z7121 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z764,Z4519,(R (R Z7672 u21 21) u85 85),Z764⟩,⟨(R Z1733 u50 50),Z5564,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2345,(R Z6512 u89 89),Z2345,Z2345⟩,⟨Z3250,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z263,Z3489,Z7362,Z263⟩,⟨(R Z1195 u85 85),Z5063,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1973 u98 98),Z5848,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6836 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u65 Z443 65),Z3677,(R Z7497 u82 82),(R u65 Z443 65)⟩,⟨(R Z1408 u89 89),Z5214,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2122,(R Z6132 u98 98),Z2122,Z2122⟩,⟨Z2885,(R Z7040 u74 74),Z2885,Z2885⟩⟩,⟨⟨Z638,Z3863,Z7602,Z638⟩,⟨(R u32 Z1574 32),Z5431,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2248 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3128 u57 57),Z7163,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4713,(R (R Z7688 u89 89) u98 98),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5636,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2377 112),Z6574,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,(R Z7258 u74 74),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3361,Z7298,Z161⟩,⟨Z991,Z4807,(R Z7721 u89 89),Z991⟩,⟨Z1863,Z5730,Z1863,Z1863⟩,⟨(R u112 Z2429 112),Z6670,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z300,Z3542,Z7414,Z300⟩,⟨(R u96 Z1238 96),Z5101,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2013,Z5922,Z2013,Z2013⟩,⟨Z2750,(R Z6909 u74 74),Z2750,Z2750⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3756,(R (R Z7522 u82 82) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5267,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2168,(R (R Z6192 u74 74) u89 89),Z2168,Z2168⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7084 u82 82) u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z670,Z3885,(R (R (R Z7644 u21 21) u85 85) u98 98),Z670⟩,⟨(R u32 Z1629 32),Z5468,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2301,(R (R (R Z6455 u21 21) u85 85) u98 98),Z2301,Z2301⟩,⟨Z3180,(R Z7195 u74 74),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3418,Z7324,(R Z189 u67 67)⟩,⟨Z1040,Z4912,(R Z7763 u98 98),Z1040⟩,⟨(R Z1896 u53 53),Z5752,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u48 Z2465 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z342,Z3617,(R Z7438 u89 89),Z342⟩,⟨Z1324,Z5142,Z1324,Z1324⟩,⟨(R u48 Z2035 48),Z6026,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2786 u114 114),(R (R Z6949 u82 82) u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z565,Z3799,(R Z7541 u82 82),Z565⟩,⟨(R (R Z1514 u85 85) u89 89),Z5312,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2210,(R (R Z6248 u21 21) u85 85),Z2210,Z2210⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7108 u21 21) u85 85) u98 98),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z735,Z4335,(R (R Z7660 u21 21) u85 85),Z735⟩,⟨(R u96 Z1652 96),Z5505,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2328,(R (R Z6474 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3210,(R Z7224 u74 74),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3452,(R Z7346 u89 89),(R u65 Z233 65)⟩,⟨(R Z1147 u82 82),Z4996,Z7821,(R Z1147 u82 82)⟩,⟨Z1945,Z5803,Z1945,Z1945⟩,⟨(R u112 Z2484 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z377,Z3654,Z7470,Z377⟩,⟨Z1375,Z5183,Z1375,Z1375⟩,⟨(R u112 Z2073 112),Z6084,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z2827 117),(R Z6989 u89 89),(R u117 Z2827 117),(R u117 Z2827 117)⟩⟩,⟨⟨(R Z614 u74 74),Z3847,(R (R Z7573 u21 21) u85 85),(R Z614 u74 74)⟩,⟨(R u96 Z1546 96),Z5395,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2232,(R Z6312 u98 98),Z2232,Z2232⟩,⟨Z3092,(R Z7128 u98 98),Z3092,Z3092⟩⟩,⟨⟨Z772,Z4547,(R (R Z7676 u21 21) u85 85),Z772⟩,⟨(R (R Z1737 u2 2) u50 50),Z5582,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2349 48),(R Z6536 u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3261,(R (R Z7242 u74 74) u89 89),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z277,Z3496,Z7376,Z277⟩,⟨Z1199,Z5067,Z1199,Z1199⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨Z2674,(R Z6846 u98 98),Z2674,Z2674⟩⟩,⟨⟨Z471,Z3699,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z471⟩,⟨(R u32 Z1414 32),Z5230,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6151,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z2891,(R Z7046 u74 74),Z2891,Z2891⟩⟩,⟨⟨Z645,Z3869,Z7616,Z645⟩,⟨(R u32 Z1578 32),Z5435,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2255 48),(R Z6392 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3134,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z894,Z4725,(R (R Z7694 u89 89) u98 98),Z894⟩,⟨Z1821,Z5662,Z1821,Z1821⟩,⟨(R u112 Z2387 112),Z6588,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3322,(R Z7270 u74 74),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3375,(R (R (R Z7308 u21 21) u82 82) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨Z1005,Z4812,(R Z7738 u98 98),Z1005⟩,⟨(R Z1867 u98 98),Z5738,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u112 Z2433 112),Z6698,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z309,Z3560,(R (R Z7425 u21 21) u85 85),Z309⟩,⟨(R u96 Z1247 96),Z5114,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,(R Z5964 u74 74),Z2018,Z2018⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6916 u74 74),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z544,Z3761,(R (R Z7526 u82 82) u98 98),Z544⟩,⟨Z1466,Z5281,Z1466,Z1466⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6208 u74 74),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3005,(R Z7090 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z679,Z4123,(R (R (R Z7648 u21 21) u85 85) u98 98),Z679⟩,⟨(R u32 Z1638 32),Z5475,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2308,(R (R Z6459 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3190,(R Z7201 u74 74),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z194,Z3427,(R (R (R Z7333 u21 21) u85 85) u98 98),Z194⟩,⟨Z1113,Z4924,Z7771,Z1113⟩,⟨(R u117 Z1905 117),Z5766,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u112 Z2472 112),(R (R Z6767 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3632,(R Z7445 u98 98),(R Z349 u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5146,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2044 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2797,(R (R (R Z6972 u21 21) u85 85) u98 98),Z2797,Z2797⟩⟩,⟨⟨Z580,Z3820,(R Z7551 u82 82),Z580⟩,⟨(R (R Z1518 u85 85) u89 89),Z5353,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2217,Z6274,Z2217,Z2217⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7112 u21 21) u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z739,Z4379,(R (R Z7664 u21 21) u85 85),Z739⟩,⟨(R u96 Z1656 96),Z5518,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2334,(R (R Z6482 u21 21) u85 85),Z2334,Z2334⟩,⟨Z3224,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z249,Z3458,(R Z7353 u98 98),Z249⟩,⟨Z1167,Z5052,Z7833,Z1167⟩,⟨Z1953,Z5812,Z1953,Z1953⟩,⟨Z2628,(R (R Z6824 u21 21) u85 85),Z2628,Z2628⟩⟩,⟨⟨Z382,Z3661,Z7481,Z382⟩,⟨Z1385,Z5191,Z1385,Z1385⟩,⟨Z2083,(R Z6104 u74 74),Z2083,Z2083⟩,⟨(R Z2838 u115 115),(R Z6994 u98 98),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z621,Z3854,(R (R Z7577 u21 21) u85 85),Z621⟩,⟨(R u96 Z1556 96),Z5414,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2237,Z6324,Z2237,Z2237⟩,⟨Z3104,(R Z7136 u98 98),Z3104,Z3104⟩⟩,⟨⟨Z777,Z4613,(R (R Z7680 u21 21) u85 85),Z777⟩,⟨(R Z1787 u3 3),Z5602,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2359 48),(R Z6548 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7247 u74 74) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z287,Z3503,Z7384,Z287⟩,⟨(R u32 Z1209 32),Z5071,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,Z5867,Z1992,Z1992⟩,⟨(R (R Z2678 u114 114) u115 115),Z6867,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3706,(R (R (R Z7506 u21 21) u82 82) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5242,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,(R Z6172 u74 74),Z2141,Z2141⟩,⟨Z2959,Z7055,Z2959,Z2959⟩⟩,⟨⟨Z651,Z3873,Z7630,Z651⟩,⟨(R u32 Z1582 32),Z5439,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2269 112),(R (R Z6403 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u117 Z3145 117),(R Z7180 u74 74),(R u117 Z3145 117),(R u117 Z3145 117)⟩⟩,⟨⟨Z936,Z4757,(R Z7699 u89 89),Z936⟩,⟨Z1831,Z5674,Z1831,Z1831⟩,⟨Z2401,Z6608,Z2401,Z2401⟩,⟨Z3326,(R Z7276 u74 74),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40918 ok40918)
