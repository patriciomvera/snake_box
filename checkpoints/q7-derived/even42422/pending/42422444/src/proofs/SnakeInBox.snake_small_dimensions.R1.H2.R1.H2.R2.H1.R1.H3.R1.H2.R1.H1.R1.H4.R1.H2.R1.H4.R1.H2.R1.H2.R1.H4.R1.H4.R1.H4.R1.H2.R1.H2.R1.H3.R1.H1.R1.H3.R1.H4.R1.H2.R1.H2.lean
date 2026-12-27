import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s25291 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7895891089861657165840) (lf 1106053) (lf 1106053)) (node (lf 855780697969049742) (lf 9372063014101892137072) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448521) (lf 1098987168514752524) (lf 14027448521) (lf 14027448521)) (lf 69827109511255)) (node (node (lf 113811198697607) (lf 9371900831738748370960) (lf 113811198697607) (lf 113811198697607)) (node (lf 16711622839) (lf 1107963582316724238) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 882795691481792532) (lf 5973385289) (lf 5973385289)) (lf 3252619)) (node (node (lf 102815008776331) (lf 6420241643651337650206) (lf 102815008776331) (lf 102815008776331)) (node (lf 9445588753034933305504) (lf 1157560355305472038) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 9076707896060143026202) (lf 17114587351) (lf 17114587351)) (lf 3506491)) (node (node (lf 96218610196615) (lf 7822203208151649861676) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560226109437932765320) (lf 8560027915313891016712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 9002956974950468698186) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375473))) (node (node (node (lf 13355835527) (lf 7822131135164449013776) (lf 13355835527) (lf 13355835527)) (node (lf 11879653521) (lf 909815644542287880) (lf 11879653521) (lf 11879653521)) (node (lf 12470512453668972429395) (lf 1107963581577723918) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 1144050110474928310)) (node (node (lf 82209907429036952849055752) (lf 6862963498122637312024) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 1157516374034399258) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 945863679390810132) (lf 51133398278219) (lf 51133398278219)) (lf 3293455)) (node (node (lf 120957017759898) (lf 7600977379558972555294) (lf 120957017759898) (lf 120957017759898)) (node (lf 117111747289221) (lf 1157560357452955718) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777873) (lf 8560172045895129923620) (lf 1777873) (lf 1777873)) (lf 3211591)) (node (node (lf 89464347826477860678565896) (lf 9150503889449974857772) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 981897982089117834) (lf 693632409685573644) (lf 981897982089117834) (lf 981897982089117834)) (lf 16174932143) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 7527046280379342618640) (lf 110511187435657) (lf 110511187435657)) (node (lf 16443187381) (lf 107762944606220) (lf 16443187381) (lf 16443187381)) (node (lf 121510330785989) (lf 7305658328797149446158) (lf 121510330785989) (lf 121510330785989)) (lf 17114833115)) (node (node (lf 46731190542357) (lf 7379409283991684235292) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341807) (lf 1107970179386490906) (lf 4228341807) (lf 4228341807)) (node (lf 14698569883) (lf 1099005860212703252) (lf 14698569883) (lf 14698569883)) (lf 3359007)) (node (node (lf 270365) (lf 7379481348182792060968) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 891787497707765768) (lf 113812943986823) (lf 113812943986823)) (node (lf 15369543845) (lf 7748515307749944885286) (lf 15369543845) (lf 15369543845)) (lf 3293523)) (node (node (lf 8560118009301034123400) (lf 9371909855430677545006) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120960239378628) (lf 127550328307724) (lf 120960239378628) (lf 120960239378628)) (lf 1153054011328954544) (lf 918841536031588368))) (node (node (node (lf 1206988891270283277) (lf 7822230214356251344912) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16577454263) (lf 693632410155433998) (lf 16577454263) (lf 16577454263)) (node (lf 14564384979) (lf 9076707889463073259534) (lf 14564384979) (lf 14564384979)) (lf 14093889002893308837950)) (node (node (lf 84628054252200188107194376) (lf 7379481341585722294300) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325151) (lf 1044925280483049505) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 9002758790178584969242) (lf 16980353229) (lf 16980353229)) (lf 3424553)) (node (node (lf 125905424130181) (lf 7822320299542938452008) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614661) (lf 1044909887320129544) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 9076897053841562697766) (lf 66527500509225) (lf 66527500509225)) (lf 3162467)) (node (node (lf 103365905588388) (lf 9150566947541339553850) (lf 103365905588388) (lf 103365905588388)) (node (lf 14966972619) (lf 1044925280483049484) (lf 14966972619) (lf 14966972619)) (lf 139104933028053) (lf 918841537910636588)))) (node (node (node (node (lf 1597575) (lf 6420169578360718196752) (lf 1597575) (lf 1597575)) (node (lf 7583703087) (lf 141296371073032) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 1108000964973576204) (lf 14027432081) (lf 14027432081)) (lf 65428660084791)) (node (node (lf 7600842263877932630150) (lf 7379400274593406222360) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622825) (lf 108862456250388) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 1044925280483049492) (lf 5973286937) (lf 5973286937)) (lf 3482023)) (node (node (lf 981871590655615114) (lf 7379481342685233922078) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1728707) (lf 909834887673495620) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 9003056027753991962650) (lf 778329) (lf 778329)) (lf 3408193)) (node (node (lf 1035927981128999046) (lf 7822230229749414133804) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663051) (lf 7748380183268449107976) (lf 1663051) (lf 1663051)) (node (lf 8389533773) (lf 9076897078030818508882) (lf 8389533773) (lf 8389533773)) (lf 3539313))) (node (node (node (lf 1122313) (lf 9297870661063897497616) (lf 1122313) (lf 1122313)) (node (lf 12550856885) (lf 1098966828892192776) (lf 12550856885) (lf 12550856885)) (node (lf 119861130453186) (lf 7305604285601620901902) (lf 119861130453186) (lf 119861130453186)) (lf 66528440295513)) (node (node (lf 936836693155233928) (lf 7895981166252251250712) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4094009373) (lf 891797397272313882) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955625001034) (lf 909835981346619412) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3522833)) (node (node (lf 52228882915343) (lf 9371927861033094037534) (lf 52228882915343) (lf 52228882915343)) (node (lf 8412634141899923931268) (lf 1157552661139882058) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1712289) (lf 7748524313849688014884) (lf 1712289) (lf 1712289)) (lf 3342663)) (node (node (lf 128104447402149) (lf 8043708252224643252268) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 891790796242665484) (lf 42336231399437) (lf 42336231399437)) (lf 17114456239) (lf 3441021))) (node (node (node (lf 7379454313395251101828) (lf 8043555114444149587984) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 134702591025317) (lf 141300800765964) (lf 134702591025317) (lf 134702591025317)) (node (lf 990910679573217476) (lf 9076545759876487626766) (lf 990910679573217476) (lf 990910679573217476)) (lf 17047716058)) (node (node (lf 14429708441) (lf 9297870667660967264284) (lf 14429708441) (lf 14429708441)) (node (lf 4228309023) (lf 882795697723179044) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 7231862351899992031258) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 1319069) (lf 7379508369780556333096) (lf 1319069) (lf 1319069)) (node (lf 8486466154191170060422) (lf 6051171642093026263048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 7453376409769309945894) (lf 15638257863) (lf 15638257863)) (lf 3359067)) (node (node (lf 163831125229612) (lf 7822320306140008218676) (lf 163831125229612) (lf 163831125229612)) (node (lf 52232104534087) (lf 747682203089190924) (lf 52232104534087) (lf 52232104534087)) (lf 2007157) (lf 954870333587488792))) (node (node (node (lf 25840603766799) (lf 7822257235954015617040) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 738678859104550926) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 9076842997451894620174) (lf 135804653068499) (lf 135804653068499)) (lf 2089151)) (node (node (lf 1269787) (lf 7379508363183486566428) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 882796797234806822) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 7748515301152875118618) (lf 6376087631) (lf 6376087631)) (lf 3244331)) (node (node (lf 1026919682631073957) (lf 7896125290236420390952) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107132035271) (lf 6125012661583527231496) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361843598065704) (lf 9076689904751377694788) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309923)) (node (node (lf 103365905588388) (lf 7822338331533634011208) (lf 103365905588388) (lf 103365905588388)) (node (lf 14966972559) (lf 945847186716147724) (lf 14966972559) (lf 14966972559)) (lf 136905641074869) (lf 954870335466537012)))) (node (node (node (node (lf 13221568645) (lf 7822122127965194256400) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 693629111620550664) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 738668406630416398) (lf 1728595) (lf 1728595)) (lf 13798705064518622036022)) (node (node (lf 1187857) (lf 6420223625954293252120) (lf 1187857) (lf 1187857)) (node (lf 1414164371881811994) (lf 141301337702420) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16711885015) (lf 891803990382395412) (lf 16711885015) (lf 16711885015)) (lf 3293449)) (node (node (lf 15944730714125) (lf 9297942726354516951070) (lf 15944730714125) (lf 15944730714125)) (node (lf 178125984563269) (lf 1098986072023400516) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827033) (lf 7305658340891777351716) (lf 1827033) (lf 1827033)) (lf 3522881)) (node (node (lf 31338833174565) (lf 7527109346167288709164) (lf 31338833174565) (lf 31338833174565)) (node (lf 181425459019851) (lf 9002893888271801679880) (lf 181425459019851) (lf 181425459019851)) (lf 200119438671948) (lf 3162487))) (node (node (node (lf 40134926082057) (lf 7379454313390888255504) (lf 40134926082057) (lf 40134926082057)) (node (lf 1523894) (lf 141296773742604) (lf 1523894) (lf 1523894)) (node (lf 64327135158293) (lf 9076491716680959082510) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955257345633878072)) (node (node (lf 679957) (lf 8043618169236979400728) (lf 679957) (lf 679957)) (node (lf 12685107357) (lf 945844442769276954) (lf 12685107357) (lf 12685107357)) (node (lf 14832853203) (lf 1107994367903711252) (lf 14832853203) (lf 14832853203)) (lf 3424537)) (node (node (lf 10551960982613844549658) (lf 6862963506918730334248) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 47834058006599) (lf 1157552661676752978) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 7748542328248197529636) (lf 1876163) (lf 1876163)) (lf 3195211)) (node (node (lf 101716168319113) (lf 7379517380278345973806) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167947789) (lf 1107963581577674764) (lf 5167947789) (lf 5167947789)) (lf 139654084542638) (lf 3408255))) (node (node (node (lf 10403045515) (lf 7379481334988652527632) (lf 10403045515) (lf 10403045515)) (node (lf 65425170161703) (lf 141301337702412) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854716100) (lf 8560172033800502018062) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2072701)) (node (node (lf 100066162573446) (lf 7895963154052764991516) (lf 100066162573446) (lf 100066162573446)) (node (lf 8523341855) (lf 891802894830452772) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 8560027925209495666714) (lf 8389369885) (lf 8389369885)) (lf 3309861)) (node (node (lf 29140078370853) (lf 9371756729744811786280) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 8559928836122088685576) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892519) (lf 9076689888258703278118) (lf 1892519) (lf 1892519)) (lf 3318163)) (node (node (lf 1417261) (lf 9150485880549023481910) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720590862) (lf 945840589646282764) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 68727597867093) (lf 878297595452440606))) (node (node (node (lf 1215997190170869775) (lf 7822320286348798918672) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825639449) (lf 891801246435426318) (lf 3825639449) (lf 3825639449)) (node (lf 16577650899) (lf 882790193923571732) (lf 16577650899) (lf 16577650899)) (lf 1056889)) (node (node (lf 3959660571) (lf 7822320292945868685340) (lf 3959660571) (lf 3959660571)) (node (lf 1548449) (lf 1157536166049300518) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 7453376403172240179226) (lf 6376054815) (lf 6376054815)) (lf 3457327)) (node (node (lf 1368103) (lf 9371900844932887904296) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 7748326140072920563720) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 9076743947946906239044) (lf 132506789388457) (lf 132506789388457)) (lf 3309929)) (node (node (lf 3154436111) (lf 9372062992111659581512) (lf 3154436111) (lf 3154436111)) (node (lf 5436465225) (lf 891820483057057804) (lf 5436465225) (lf 5436465225)) (lf 1135043461982748884) (lf 954875284275494988)))) (node (node (node (node (lf 1122439) (lf 6420178585559972954128) (lf 1122439) (lf 1122439)) (node (lf 16174686383) (lf 738678858701897736) (lf 16174686383) (lf 16174686383)) (node (lf 7718215763) (lf 909805195020632078) (lf 7718215763) (lf 7718215763)) (lf 1144050661371723990)) (node (node (lf 26939175854089) (lf 7895963151853741735960) (lf 26939175854089) (lf 26939175854089)) (node (lf 1532059) (lf 738678859909857306) (lf 1532059) (lf 1532059)) (node (lf 14564368537) (lf 1098969576328445972) (lf 14564368537) (lf 14564368537)) (lf 3293453)) (node (node (lf 85837127663781805736280084) (lf 8043618172535514284062) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840344261) (lf 945864784204152902) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810649) (lf 9002758795676143108132) (lf 1810649) (lf 1810649)) (lf 3227973)) (node (node (lf 57727112241161) (lf 8043681230626878980140) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416439435) (lf 8560235080896750436360) (lf 120410416439435) (lf 120410416439435)) (lf 17114734823) (lf 3408249))) (node (node (node (lf 110510650499205) (lf 6420241635954756255760) (lf 110510650499205) (lf 110510650499205)) (node (lf 11363716799950966136868) (lf 90170758299660) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 102762974726248130400632852) (lf 7748371179367729233934) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854497302812360888)) (node (node (lf 3556974613) (lf 6346391615862070296604) (lf 3556974613) (lf 3556974613)) (node (lf 16980091061) (lf 1157552657918656538) (lf 16980091061) (lf 16980091061)) (node (lf 14967070931) (lf 1107996566926999572) (lf 14967070931) (lf 14967070931)) (lf 3391773)) (node (node (lf 12819095695) (lf 7895981175048344272936) (lf 12819095695) (lf 12819095695)) (node (lf 179226167279687) (lf 693629111150673928) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638241477) (lf 9002956954059747770404) (lf 15638241477) (lf 15638241477)) (lf 3359055)) (node (node (lf 6789194545579406164104) (lf 7600959373956556062766) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 990906280989769924) (lf 107756703088652) (lf 990906280989769924) (lf 990906280989769924)) (lf 16175145169) (lf 878285499884830736))) (node (node (node (lf 24740957921293) (lf 7895990169053459496976) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577405111) (lf 134151224066060) (lf 16577405111) (lf 16577405111)) (node (lf 65427317907539) (lf 8560181040999756775438) (lf 65427317907539) (lf 65427317907539)) (lf 16980549853)) (node (node (lf 117659959279750) (lf 7527046286976412385308) (lf 117659959279750) (lf 117659959279750)) (node (lf 12819292335) (lf 945846087204503585) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 7305658335394219212826) (lf 14832853149) (lf 14832853149)) (lf 3227943)) (node (node (lf 160532187643941) (lf 7379535391378320605224) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259986953) (lf 882780298318872584) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8560235097389424853030) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 499757) (lf 8043681238323460374586) (lf 499757) (lf 499757)) (node (lf 14027448463) (lf 747687700647411724) (lf 14027448463) (lf 14027448463)) (lf 13724936103172250681396) (lf 900827139132686376))) (node (node (node (lf 96216999387275) (lf 7896125277042280857616) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639513) (lf 945844441963970574) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 1044919782924828692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105593)) (node (node (lf 6107160603) (lf 6346436652957855711262) (lf 6107160603) (lf 6107160603)) (node (lf 2105529) (lf 1157552658723962918) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 9076689881661633511450) (lf 14967070935) (lf 14967070935)) (lf 3506487)) (node (node (lf 161631296618535) (lf 9372062974519473537064) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502109321) (lf 6125057697579801018376) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803241) (lf 9002920943954426413126) (lf 136905372803241) (lf 136905372803241)) (lf 3244397)) (node (node (lf 11879702671) (lf 9372026969911710318676) (lf 11879702671) (lf 11879702671)) (node (lf 7583965257) (lf 1107993268392067084) (lf 7583965257) (lf 7583965257)) (lf 1135041811574325428) (lf 6420151563962208682000))))) (node (node (node (node (node (lf 1138821) (lf 9371630615761105649680) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 9372081028500401651824) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 945866977925742604) (lf 16174948559) (lf 16174948559)) (lf 69827109511223)) (node (node (lf 113811198828687) (lf 9372026932528314974224) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622761) (lf 88521021014036) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 891802890870751252) (lf 8120901717) (lf 8120901717)) (lf 3318163)) (node (node (lf 120407194820747) (lf 7527046288075924013086) (lf 120407194820747) (lf 120407194820747)) (node (lf 1614019) (lf 891820483057057825) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 8560235090792355086362) (lf 14967038111) (lf 14967038111)) (lf 3522875)) (node (node (lf 819750800968704134) (lf 7895990184446622285868) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8560262138234951729288) (lf 7231871349203642138632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 9076743951245441122378) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457393))) (node (node (node (lf 1368199) (lf 7895918111459421437968) (lf 1368199) (lf 1368199)) (node (lf 16174686377) (lf 945844441561317384) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 6051225688587089690638) (lf 120410953392339) (lf 120410953392339)) (lf 2039929)) (node (node (lf 97316511015049) (lf 7379472332187444281368) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094074925) (lf 882794047985975322) (lf 4094074925) (lf 4094074925)) (node (lf 51133398212635) (lf 1044942872669356052) (lf 51133398212635) (lf 51133398212635)) (lf 3408145)) (node (node (lf 990895282853224602) (lf 8043708244528061857822) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 125908377182341) (lf 945866983227408458) (lf 125908377182341) (lf 125908377182341)) (node (lf 2105561) (lf 9002893903664964468772) (lf 2105561) (lf 2105561)) (lf 3227975)) (node (node (lf 97318121824421) (lf 9298077842039919706156) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 738668406630367244) (lf 1679437) (lf 1679437)) (lf 17114652879) (lf 3375485))) (node (node (node (lf 110512261243017) (lf 7600833256674315042832) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685058213) (lf 141300398063628) (lf 12685058213) (lf 12685058213)) (node (lf 134705007206611) (lf 7748380186566983991310) (lf 134705007206611) (lf 134705007206611)) (lf 17114833083)) (node (node (lf 46732801155093) (lf 7600770212876601507868) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341791) (lf 1157560354500165658) (lf 4228341791) (lf 4228341791)) (node (lf 14698504347) (lf 1108013059601661972) (lf 14698504347) (lf 14698504347)) (lf 3408159)) (node (node (lf 270361) (lf 7600842277067709333544) (lf 270361) (lf 270361)) (node (lf 8486466157489772093634) (lf 945830694041518088) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1099005867796758692) (lf 8560172046994641551398) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3391829)) (node (node (lf 8560118009301034107016) (lf 9372026949020989390894) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695823) (lf 134148203380748) (lf 1695823) (lf 1695823)) (lf 7986913395) (lf 954870333050617872))) (node (node (node (lf 1207006484530069517) (lf 7896017190651223769104) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1499303) (lf 725164211931660302) (lf 1499303) (lf 1499303)) (node (lf 135804250415303) (lf 8560235084195285319694) (lf 135804250415303) (lf 135804250415303)) (lf 1720445434923302974)) (node (node (lf 12416393353) (lf 7527055294175667142684) (lf 12416393353) (lf 12416393353)) (node (lf 516145) (lf 1044925284308811812) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 9076545766473557393434) (lf 14832738461) (lf 14832738461)) (lf 3522857)) (node (node (lf 125906229502117) (lf 7896107275837910876200) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 1098953083653881864) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098120) (lf 7453376426261984362564) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3195235)) (node (node (lf 11812577444) (lf 9298140900131284402234) (lf 11812577444) (lf 11812577444)) (node (lf 13893197967) (lf 1098968476816801804) (lf 13893197967) (lf 13893197967)) (lf 139104933028021) (lf 954870334929666092)))) (node (node (node (node (lf 1597579) (lf 6641530507245635469328) (lf 1597579) (lf 1597579)) (node (lf 3288702993) (lf 725157614459142152) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 1099005860212703244) (lf 16174948553) (lf 16174948553)) (lf 69826975031351)) (node (node (lf 7600842271574581174410) (lf 7379409281792660979736) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622809) (lf 111061479538708) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 1098968476816801812) (lf 8120901657) (lf 8120901657)) (lf 3514795)) (node (node (lf 981886983952629915) (lf 7895990176750040891422) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1613893) (lf 1157536168062566468) (lf 1613893) (lf 1613893)) (node (lf 778273) (lf 9076843004048964386842) (lf 778273) (lf 778273)) (lf 3440961)) (node (node (lf 1035927981531652230) (lf 7527091331768779194412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033081294923) (lf 7305793433487435923464) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389533741) (lf 9076897090125446414440) (lf 8389533741) (lf 8389533741)) (lf 3178869))) (node (node (node (lf 22541666230281) (lf 6346436645261274316816) (lf 22541666230281) (lf 22541666230281)) (node (lf 12483739828) (lf 1157559253780561928) (lf 12483739828) (lf 12483739828)) (node (lf 1744981) (lf 7748326143371455447054) (lf 1744981) (lf 1744981)) (lf 66528440295481)) (node (node (lf 936845490254913678) (lf 8043555118842196099096) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8389107741) (lf 909815645750247450) (lf 8389107741) (lf 8389107741)) (node (lf 12765570287955625000986) (lf 945864778902454292) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3391763)) (node (node (lf 52231030431771) (lf 9298239963929923944478) (lf 52231030431771) (lf 52231030431771)) (node (lf 8412670170696942895236) (lf 1157559258209747018) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445732885817342951584) (lf 8560181053094384680996) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408201)) (node (node (lf 128104447402121) (lf 8855392013067104190508) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241755211) (lf 945833992576417804) (lf 6241755211) (lf 6241755211)) (lf 139654084739278) (lf 3506557))) (node (node (node (lf 7379454317793297612932) (lf 9371720687753653223440) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1098981675520925860) (lf 115454224113676) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716114) (lf 7305793436785970806798) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 17047716026)) (node (node (lf 14429905049) (lf 9371657643955939688476) (lf 14429905049) (lf 14429905049)) (node (lf 8523341879) (lf 1157532867380150308) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 7305649328194964455450) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 1319065) (lf 7600869298665473605672) (lf 1319065) (lf 1319065)) (node (lf 8486466157489704943750) (lf 6124958618387998687240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 7748524314949199642662) (lf 15638257831) (lf 15638257831)) (lf 3391835)) (node (node (lf 19998818348) (lf 9372026952319524274228) (lf 19998818348) (lf 19998818348)) (node (lf 43435743043599) (lf 882790193923571724) (lf 43435743043599) (lf 43435743043599)) (lf 68727597867123) (lf 878288799225069596))) (node (node (node (lf 43432789811215) (lf 8043618164838932889616) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 747686058359308302) (lf 3825655833) (lf 3825655833)) (node (lf 14967038163) (lf 9076897040647423164430) (lf 14967038163) (lf 14967038163)) (lf 2105473)) (node (node (lf 2080612379) (lf 8043618171436002656284) (lf 2080612379) (lf 2080612379)) (node (lf 2105535) (lf 891803996489564198) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 8560172040397571784730) (lf 6376087583) (lf 6376087583)) (lf 3309867)) (node (node (lf 1026915284316102788) (lf 9298086847040151207976) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912455614601) (lf 7231817306008113594376) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 7748542345840383574084) (lf 128108608430249) (lf 128108608430249)) (lf 3342691)) (node (node (lf 1433647) (lf 8855401035659521736776) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 1044926379994693644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664461525) (lf 981891933633462330)))) (node (node (node (node (lf 13221798021) (lf 7895909104260166680592) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 725164211529007112) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 747675606019375118) (lf 50033618231379) (lf 50033618231379)) (lf 13798732086116386258998)) (node (node (lf 9346855575561) (lf 7379454317788934766616) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107355) (lf 141302814277652) (lf 12685107355) (lf 12685107355)) (node (lf 14564384921) (lf 909818389160312852) (lf 14564384921) (lf 14564384921)) (lf 3326217)) (node (node (lf 33537051025429) (lf 7379508364282998194206) (lf 33537051025429) (lf 33537051025429)) (node (lf 178126521434181) (lf 1157559257807093828) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827025) (lf 7453232293481722200100) (lf 1827025) (lf 1827025)) (lf 3547567)) (node (node (lf 22542605918217) (lf 7600896322462261133356) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 7453376393276635529224) (lf 120410416455883) (lf 120410416455883)) (lf 200119438671916) (lf 3211639))) (node (node (node (lf 1188989885655154697) (lf 7600815242275805528080) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1482805) (lf 10804690956) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 6125057700878335901710) (lf 64327403610181) (lf 64327403610181)) (lf 136905775554793)) (node (node (lf 679963) (lf 7822320290746845429784) (lf 679963) (lf 679963)) (node (lf 16980091067) (lf 945840592800858138) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 945866977925742612) (lf 121510733439131) (lf 121510733439131)) (lf 3490073)) (node (node (lf 86441664369572614550798350) (lf 7379472340983537303592) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 1157559260223012968) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892547) (lf 9002920925262728740900) (lf 1892547) (lf 1892547)) (lf 3244363)) (node (node (lf 128105521160357) (lf 7896026214343152943150) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082885) (lf 84664140333068) (lf 114912724082885) (lf 114912724082885)) (lf 139653413453998) (lf 3473791))) (node (node (node (lf 13624270987) (lf 7527055287578597376016) (lf 13624270987) (lf 13624270987)) (node (lf 1396180759832100919) (lf 127550328414220) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 1761367) (lf 9002893891570336563214) (lf 1761367) (lf 1761367)) (lf 8389566557)) (node (node (lf 117658348617862) (lf 6420241642551826022428) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819325111) (lf 1157533966891794468) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 9002749782979330211866) (lf 14832853205) (lf 14832853205)) (lf 3326245)) (node (node (lf 1315079681447624741) (lf 7379517376979811090472) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 693629111150739464) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 7748542329347709157414) (lf 16577781959) (lf 16577781959)) (lf 3375457)) (node (node (lf 401453) (lf 9150666024534118629430) (lf 401453) (lf 401453)) (node (lf 114912858300615) (lf 1044919782924828684) (lf 114912858300615) (lf 114912858300615)) (lf 68727597867061) (lf 927848736225869854))) (node (node (node (lf 1216014783430656015) (lf 9150485859658302554128) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639541) (lf 1157533965415399438) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 891797393312530452) (lf 135804653068487) (lf 135804653068487)) (lf 1056881)) (node (node (lf 6107144219) (lf 9298140883638609985564) (lf 6107144219) (lf 6107144219)) (node (lf 2105533) (lf 945847192018108454) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 7748524308352129875994) (lf 8523604047) (lf 8523604047)) (lf 3391797)) (node (node (lf 30239724216359) (lf 8855401018067335692328) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 8559982879317617229832) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 9076897070334237114436) (lf 136904835899593) (lf 136904835899593)) (lf 3342697)) (node (node (lf 11142112670088899641358) (lf 9372026965513663807564) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965263) (lf 945863679390810124) (lf 7583965263) (lf 7583965263)) (lf 1135043461982748852) (lf 1144046259834699888)))) (node (node (node (node (lf 11208302727) (lf 7379409277394614468624) (lf 11208302727) (lf 11208302727)) (node (lf 11879686313) (lf 747686057956655112) (lf 11879686313) (lf 11879686313)) (node (lf 63228026216531) (lf 945833992576466958) (lf 63228026216531) (lf 63228026216531)) (lf 1144050661371723958)) (node (node (lf 82209907356971112272592904) (lf 9371702677753190219800) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094124085) (lf 1157515274522755098) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1107976775717404692) (lf 16711885001) (lf 16711885001)) (lf 3326221)) (node (node (lf 85837127663781805736280076) (lf 9371783745845017919518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342661) (lf 1044943976006484038) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810641) (lf 9076545771971115532324) (lf 1810641) (lf 1810641)) (lf 3293509)) (node (node (lf 57727649128485) (lf 9371846803936382615596) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982156300482) (lf 9002956938666584981512) (lf 981897982156300482) (lf 981897982156300482)) (lf 16175128783) (lf 3449251))) (node (node (node (lf 92919001325701) (lf 6641602564839673528336) (lf 92919001325701) (lf 92919001325701)) (node (lf 11363716799950966136852) (lf 141298250317836) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400518164) (lf 8560027918612425900046) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445854497302812229816)) (node (node (lf 5704491029) (lf 6420178592157042720796) (lf 5704491029) (lf 5704491029)) (node (lf 16980091053) (lf 1157559254988521498) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 1044950569250865172) (lf 122610245066907) (lf 122610245066907)) (lf 3440925)) (node (node (lf 8191210140627843104910) (lf 8043555127638289121320) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167328839) (lf 738665108095467528) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638241445) (lf 9076743930354720194596) (lf 15638241445) (lf 15638241445)) (lf 3457359)) (node (node (lf 8560118009301034123428) (lf 9150485876150976970798) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114362968260804) (lf 108856348934156) (lf 114362968260804) (lf 114362968260804)) (lf 16175145137) (lf 878288798419763216))) (node (node (node (lf 42333143965709) (lf 8043564121643404345360) (lf 42333143965709) (lf 42333143965709)) (node (lf 16577405111) (lf 141303619682316) (lf 16577405111) (lf 16577405111)) (node (lf 65426781003847) (lf 7748542316153569624078) (lf 65426781003847) (lf 65426781003847)) (lf 16980549821)) (node (node (lf 48932092846101) (lf 7822194192156302082076) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819292319) (lf 945846092506480676) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 7453232287984164061210) (lf 14832804045) (lf 14832804045)) (lf 3260711)) (node (node (lf 160532187676709) (lf 8043618178033072422952) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259970569) (lf 891787497707831304) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 9002956955159259398182) (lf 66528037642313) (lf 66528037642313)) (lf 3490145)) (node (node (lf 368653) (lf 8043708259921224646714) (lf 368653) (lf 368653)) (node (lf 122609439695047) (lf 882795691481792524) (lf 122609439695047) (lf 122609439695047)) (lf 13724918087124272185396) (lf 918841537642201128))) (node (node (node (lf 96217938911371) (lf 7896134284241535614992) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 1044923633766301710) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1098962979258581012) (lf 1777753) (lf 1777753)) (lf 2105585)) (node (node (lf 50031738740763) (lf 7379454321087469649950) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 1098969579348983846) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 7748542322750639390746) (lf 14967070927) (lf 14967070927)) (lf 3359035)) (node (node (lf 161631833489447) (lf 6862972516317008347180) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595131529) (lf 7231862342004387381256) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 8560235114981610897478) (lf 136904835670185) (lf 136904835670185)) (lf 3309933)) (node (node (lf 12819226791) (lf 9150666042126304673878) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 909835981346619404) (lf 5436416017) (lf 5436416017)) (lf 2023543) (lf 6641512492847125954576))))) (node (node (node (node (node (lf 1597573) (lf 5829873768000938803216) (lf 1597573) (lf 1597573)) (node (lf 3288719401) (lf 88521021857818) (lf 3288719401) (lf 3288719401)) (node (lf 14027432137) (lf 1044950569250865164) (lf 14027432137) (lf 14027432137)) (lf 66528440148023)) (node (node (lf 6420178585566483398790) (lf 5829873772398985314328) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622745) (lf 90170758299668) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 909817289648668692) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 120409073901723) (lf 7822194193255813709854) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630403) (lf 891820489163980868) (lf 1630403) (lf 1630403)) (node (lf 17114587343) (lf 9002956948562189631514) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 1035927981531660455) (lf 8043564137036567134252) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262142083443769480) (lf 7305658325498614562824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579047833768) (lf 9003056058540317540434) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3482023))) (node (node (node (lf 1630343) (lf 8043492064049366286352) (lf 1630343) (lf 1630343)) (node (lf 16174686353) (lf 1044923633363648520) (lf 16174686353) (lf 16174686353)) (node (lf 117661972979906) (lf 6125012664882062114830) (lf 117661972979906) (lf 117661972979906)) (lf 66528440393833)) (node (node (lf 114908697059465) (lf 7527046284777389129752) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094074909) (lf 891797393312587802) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 1098986069003108372) (lf 52232909905995) (lf 52232909905995)) (lf 3440913)) (node (node (lf 120958896832669) (lf 8855364983772758523934) (lf 120958896832669) (lf 120958896832669)) (node (lf 8412670172896167502018) (lf 1157540566511796298) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1777825) (lf 9076680879959936892964) (lf 1777825) (lf 1777825)) (lf 3260743)) (node (node (lf 101716168335525) (lf 9371864818334892130348) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448843) (lf 747675606019325964) (lf 5436448843) (lf 5436448843)) (lf 17114652847) (lf 3391869))) (node (node (node (lf 6198790635083801870468) (lf 7822194185559232315408) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16443220149) (lf 108862456250380) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319301) (lf 8560036925811680657422) (lf 134704470319301) (lf 134704470319301)) (lf 16980336827)) (node (node (lf 46732801187861) (lf 7822131141761518780444) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 747687700647411745) (lf 8523341883) (lf 8523341883)) (node (lf 8191345281055680184474) (lf 1108019656671526932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490079)) (node (node (lf 270353) (lf 7822203205952626606120) (lf 270353) (lf 270353)) (node (lf 7896134315035445444742) (lf 1098953083653816328) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908967) (lf 9002893904764476096550) (lf 1908967) (lf 1908967)) (lf 3424597)) (node (node (lf 3959808045) (lf 9372062977818008420398) (lf 3959808045) (lf 3959808045)) (node (lf 44535523139655) (lf 135247849226252) (lf 44535523139655) (lf 44535523139655)) (lf 7852679251) (lf 878294296514854936))) (node (node (node (lf 1207006484530167821) (lf 9371756716550672252944) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16577388711) (lf 693632416597884942) (lf 16577388711) (lf 16577388711)) (node (lf 14564384967) (lf 9002956941965119864846) (lf 14564384967) (lf 14564384967)) (lf 2089207)) (node (node (lf 14563877001) (lf 7600842270470639566876) (lf 14563877001) (lf 14563877001)) (node (lf 96718788214909369626001440) (lf 1157552658589745188) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 7305793443383040573466) (lf 16980353181) (lf 16980353181)) (lf 3162411)) (node (node (lf 125906229436549) (lf 8043681228427855724584) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147973) (lf 1107960283042840584) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361844068098088) (lf 7748524331441874059332) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3228003)) (node (node (lf 12617908397) (lf 9371927876426256826426) (lf 12617908397) (lf 12617908397)) (node (lf 14966972615) (lf 882796790993436684) (lf 14966972615) (lf 14966972615)) (lf 136905641205973) (lf 900827139937992756)))) (node (node (node (node (lf 106661890015364) (lf 7379400270195359711248) (lf 106661890015364) (lf 106661890015364)) (node (lf 3288670225) (lf 88519813005320) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 1108019656671526924) (lf 14027399313) (lf 14027399313)) (lf 13798732086666477846614)) (node (node (lf 7600842271574581174406) (lf 8855148807692109463576) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1531963) (lf 115454224113684) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 1107975676205760532) (lf 14564384981) (lf 14564384981)) (lf 3547567)) (node (node (lf 981886983818403978) (lf 8043564129339985739806) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 46734412161093) (lf 1044942876494856260) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 9076897047244492931098) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473729)) (node (node (lf 1384489) (lf 9371765739143089799212) (lf 1384489) (lf 1384489)) (node (lf 181424653697099) (lf 7748515291257270468616) (lf 181424653697099) (lf 181424653697099)) (lf 7583932461) (lf 3277173))) (node (node (node (lf 40133852274697) (lf 6420223621556246741008) (lf 40133852274697) (lf 40133852274697)) (node (lf 1491124) (lf 1107974028146950152) (lf 1491124) (lf 1491124)) (node (lf 64327135158341) (lf 8559982882616152113166) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950812216)) (node (node (lf 936845490254913672) (lf 7600842268271616311320) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685107381) (lf 1157536165243994138) (lf 12685107381) (lf 12685107381)) (node (lf 12765570287955624935450) (lf 1044943972181000212) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3375385)) (node (node (lf 10551816850933027127310) (lf 9372026940224896368670) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8412670172895966150788) (lf 1157560357721391178) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2900082) (lf 9002902910864219226148) (lf 2900082) (lf 2900082)) (lf 3457353)) (node (node (lf 97318121808009) (lf 9372026947921477763116) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167996941) (lf 1044913185854963724) (lf 5167996941) (lf 5167996941)) (lf 139654084739246) (lf 3359103))) (node (node (node (lf 7379454317793767399558) (lf 6641611572038928285712) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1499191) (lf 115459526115340) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109380) (lf 7453367389375915655182) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16913219770)) (node (node (lf 14429905055) (lf 6346436651858344083484) (lf 14429905055) (lf 14429905055)) (node (lf 4228243487) (lf 891802890870751265) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 7453223280784909303834) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 1319057) (lf 7822230227550390878248) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 7231763262812585050120) (lf 1646665) (lf 1646665)) (node (lf 2023655) (lf 8560181054193896308774) (lf 2023655) (lf 2023655)) (lf 3473755)) (node (node (lf 19998916652) (lf 8043618185729653817398) (lf 19998916652) (lf 19998916652)) (node (lf 52232104534031) (lf 891797393312530444) (lf 52232104534031) (lf 52232104534031)) (lf 68727329415253) (lf 878294296783290396))) (node (node (node (lf 43433863553039) (lf 7527172381168909221904) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639543) (lf 1157516373229092878) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 738675003700232212) (lf 135804116164807) (lf 135804116164807)) (lf 1056895)) (node (node (lf 32437673631771) (lf 9371783744745506291740) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 1157533967026012198) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 9002893898167406329882) (lf 6376054863) (lf 6376054863)) (lf 3326251)) (node (node (lf 1026919682362613892) (lf 9371873823335123632168) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107668906183) (lf 7305604282303086018568) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803301) (lf 8560235113882099269700) (lf 136905372803301) (lf 136905372803301)) (lf 3178857)) (node (node (lf 3288719399) (lf 9150548940839411433544) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1098969576328445964) (lf 1712209) (lf 1712209)) (lf 139104664461493) (lf 918844288233209928)))) (node (node (node (node (lf 107763146489989) (lf 9150287701274697891856) (lf 107763146489989) (lf 107763146489989)) (node (lf 11879702697) (lf 1157509775756574728) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 882783596853755918) (lf 5839167571) (lf 5839167571)) (lf 140204444672183)) (node (node (lf 26939175854093) (lf 7600815246673852039192) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548475) (lf 141303619682324) (lf 1548475) (lf 1548475)) (node (lf 14564368585) (lf 945847186716147732) (lf 14564368585) (lf 14564368585)) (lf 3195149)) (node (node (lf 51129237069845) (lf 8855247890182446678046) (lf 51129237069845) (lf 51129237069845)) (node (lf 178126521466949) (lf 909835987185123398) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105567) (lf 7748380198661611896868) (lf 2105567) (lf 2105567)) (lf 3178821)) (node (node (lf 57727112241189) (lf 8043618180232095678508) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813212455051) (lf 7748524298456525225992) (lf 113813212455051) (lf 113813212455051)) (lf 200118633070636) (lf 3252619))) (node (node (node (lf 1188989886728896521) (lf 7895963147455695224848) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64325524299813) (lf 17247141900) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045637) (lf 7231862345302922264590) (lf 64327672045637) (lf 64327672045637)) (lf 136905775554777)) (node (node (lf 150638596145172) (lf 8043681219631762702360) (lf 150638596145172) (lf 150638596145172)) (node (lf 12685058221) (lf 1157540563290570778) (lf 12685058221) (lf 12685058221)) (node (lf 14832853195) (lf 1044946171204288532) (lf 14832853195) (lf 14832853195)) (lf 3522841)) (node (node (lf 10551960982613844549646) (lf 7527046293573482151976) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1468220762757857351) (lf 639585914816921608) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15436906690) (lf 9076707901557701165092) (lf 15436906690) (lf 15436906690)) (lf 3293515)) (node (node (lf 128104447385737) (lf 9150404811357684154414) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793849541) (lf 90162369560588) (lf 121509793849541) (lf 121509793849541)) (lf 1974385) (lf 3506559))) (node (node (node (lf 13624369291) (lf 7600842263873569800208) (lf 13624369291) (lf 13624369291)) (node (lf 12416639143) (lf 141302814277644) (lf 12416639143) (lf 12416639143)) (node (lf 65426915254355) (lf 9076680867865308987406) (lf 65426915254355) (lf 65426915254355)) (lf 8389566525)) (node (node (lf 117659959279768) (lf 6641602571436743295004) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819325103) (lf 909817295487451172) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 9076536759274302636058) (lf 14832853197) (lf 14832853197)) (lf 3162407)) (node (node (lf 1315079681447624741) (lf 8855256902879259574312) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57730333745223) (lf 738665108095533064) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 8560199068592405823526) (lf 16577781927) (lf 16577781927)) (lf 3408225)) (node (node (lf 3020201997) (lf 9372026953419035902006) (lf 3020201997) (lf 3020201997)) (node (lf 14027448523) (lf 1098962979258581004) (lf 14027448523) (lf 14027448523)) (lf 68727329169461) (lf 1080971123556745246))) (node (node (node (lf 1216014783430770703) (lf 9371846788543219826704) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825541145) (lf 909815644944941070) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 909811792090447892) (lf 14967038151) (lf 14967038151)) (lf 2105599)) (node (node (lf 50031738724379) (lf 9371927859933582409756) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 1157540564095877158) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 8560181047596826542106) (lf 6375989279) (lf 6375989279)) (lf 3424565)) (node (node (lf 1324087980348211239) (lf 9150548923247225389096) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912455598217) (lf 9002704737087451774984) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 7748542346939895201862) (lf 128108474212521) (lf 128108474212521)) (lf 3178861)) (node (node (lf 97318524477583) (lf 9372081008709192351820) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465169) (lf 1044942872669356044) (lf 5436465169) (lf 5436465169)) (lf 1135043461982617780) (lf 6198790635077291409424)))) (node (node (node (node (lf 13355786375) (lf 7526983229984559317008) (lf 13355786375) (lf 13355786375)) (node (lf 11879686289) (lf 882794046778015752) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1044913185855012878) (lf 6107619411) (lf 6107619411)) (lf 1144050661371592886)) (node (node (lf 82209907429036952849072140) (lf 6420241640352802766872) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 747682203089248282) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 891820483057057812) (lf 16711884953) (lf 16711884953)) (lf 3211535)) (node (node (lf 85837127663781805736230924) (lf 7600959365160463040542) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377215173) (lf 1157552660871446598) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105565) (lf 7305793448880598712356) (lf 2105565) (lf 2105565)) (lf 3342661)) (node (node (lf 57727112224777) (lf 7822338316140471222316) (lf 57727112224777) (lf 57727112224777)) (node (lf 927853687049044106) (lf 9076743914961557405704) (lf 927853687049044106) (lf 927853687049044106)) (lf 17114734799) (lf 3473785))) (node (node (node (lf 110511187370117) (lf 6862963493724590800912) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593222676) (lf 91270269943820) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 9002749776382260445198) (lf 119311307530437) (lf 119311307530437)) (lf 9445854497302006923448)) (node (node (lf 5704687637) (lf 6641539521041959993372) (lf 5704687637) (lf 5704687637)) (node (lf 16980091037) (lf 1107970178647597082) (lf 16980091037) (lf 16980091037)) (node (lf 14967070923) (lf 1098993765584617492) (lf 14967070923) (lf 14967070923)) (lf 3490077)) (node (node (lf 1318945) (lf 9371720700947792756776) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 747672307484426248) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 9076897052742051069988) (lf 16443547845) (lf 16443547845)) (lf 3490127)) (node (node (lf 8560081976655523119240) (lf 8043708253324154880046) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120960239378634) (lf 111055640625164) (lf 120960239378634) (lf 120960239378634)) (lf 16174948529) (lf 878294295977984016))) (node (node (node (lf 42334217707533) (lf 9371729694952907980816) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819292327) (lf 135250735710220) (lf 12819292327) (lf 12819292327)) (node (lf 65427317907527) (lf 8560199055398266290190) (lf 65427317907527) (lf 65427317907527)) (lf 1153060609204125884)) (node (node (lf 10330573028833030774804) (lf 8855211860285916020764) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325175) (lf 945846090358997028) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 7748380193164053757978) (lf 16980353237) (lf 16980353237)) (lf 3309863)) (node (node (lf 99517413531813) (lf 7527172394363048755240) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135164195684672269221896) (lf 909801896485748744) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 9076743931454231822374) (lf 66528037642281) (lf 66528037642281)) (lf 3514795)) (node (node (lf 3020201997) (lf 8043735281518988918842) (lf 3020201997) (lf 3020201997)) (node (lf 13893198023) (lf 891802890870751244) (lf 13893198023) (lf 13893198023)) (lf 13724936101522781667380) (lf 954870334661230632))) (node (node (node (lf 113811198697611) (lf 8043708236831480463376) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639145) (lf 1107963581577830414) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 1107970178647539732) (lf 8120901719) (lf 8120901719)) (lf 3187075)) (node (node (lf 6107389979) (lf 7600815249972386922526) (lf 6107389979) (lf 6107389979)) (node (lf 2105521) (lf 1157559255793827878) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 8560199061995336056858) (lf 14967070879) (lf 14967070879)) (lf 3391803)) (node (node (lf 161631833538599) (lf 7379481350381815316524) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443769540) (lf 7305649318299359805448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 9002956972751445442630) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342701)) (node (node (lf 11745419407) (lf 9372026971011221946454) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 945864778902454284) (lf 7583965201) (lf 7583965201)) (lf 66528440377431) (lf 7379382255796850196496))))) (node (node (node (node (node (lf 1138823) (lf 6346382602065745772560) (lf 1138823) (lf 1138823)) (node (lf 3288719377) (lf 88519812939784) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 1098993765584617484) (lf 16174948557) (lf 16174948557)) (lf 69826975260727)) (node (node (lf 7600770206283894702214) (lf 6346382606463792283672) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622837) (lf 91270269943828) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 945846087204503572) (lf 8120901705) (lf 8120901705)) (lf 3416479)) (node (node (lf 837756402579759242) (lf 9150359766565317345310) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1663171) (lf 891820487016497220) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 9076743924857162055706) (lf 17114587295) (lf 17114587295)) (lf 3375425)) (node (node (lf 1035923583082487942) (lf 7379508371979579588652) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262142083443753096) (lf 7453232278088559411208) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052578913616040) (lf 9076843034835289964626) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506545))) (node (node (node (lf 13356032135) (lf 8855148803294062952464) (lf 13356032135) (lf 13356032135)) (node (lf 8855234388183685070992) (lf 1157552656710696968) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119860996235458) (lf 7231817309306648477710) (lf 119860996235458) (lf 119860996235458)) (lf 66528440393817)) (node (node (lf 114910844559503) (lf 7822194189957278826520) (lf 114910844559503) (lf 114910844559503)) (node (lf 8389107765) (lf 891801247240732698) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 1107993268392067092) (lf 50033349713947) (lf 50033349713947)) (lf 3490065)) (node (node (lf 34636696870927) (lf 9298086841542593069086) (lf 34636696870927) (lf 34636696870927)) (node (lf 7822338331541218279556) (lf 1044946175029739594) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105553) (lf 7453376408669798318116) (lf 2105553) (lf 2105553)) (lf 3293511)) (node (node (lf 92919941079177) (lf 7822347323339725979692) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167996997) (lf 882783596853706764) (lf 5167996997) (lf 5167996997)) (lf 15503843503) (lf 3416479))) (node (node (node (lf 7379382255801213173892) (lf 7895981161854204739600) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16443154597) (lf 111061479538700) (lf 16443154597) (lf 16443154597)) (node (lf 134704738771141) (lf 9002758783581515202574) (lf 134704738771141) (lf 134704738771141)) (lf 17114554555)) (node (node (lf 12282224793) (lf 8043492070646436053020) (lf 12282224793) (lf 12282224793)) (node (lf 4228309039) (lf 747687708901818404) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 6125057707475405668378) (lf 8389369947) (lf 8389369947)) (lf 3522847)) (node (node (lf 1319071) (lf 9297942731852075089960) (lf 1319071) (lf 1319071)) (node (lf 8486430125394151096454) (lf 639585915219591176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 9076680881059448520742) (lf 16577798375) (lf 16577798375)) (lf 3539285)) (node (node (lf 163831125229612) (lf 8043618184630142189620) (lf 163831125229612) (lf 163831125229612)) (node (lf 44535523139599) (lf 738675003700232204) (lf 44535523139599) (lf 44535523139599)) (lf 7986896979) (lf 900827138058944536))) (node (node (node (lf 1171471) (lf 7379517363785671557136) (lf 1171471) (lf 1171471)) (node (lf 2023607) (lf 1157509776159227918) (lf 2023607) (lf 2023607)) (node (lf 122609976631495) (lf 9076743918260092289038) (lf 122609976631495) (lf 122609976631495)) (lf 2089183)) (node (node (lf 972878685320454280) (lf 7895990175650529263644) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564861) (lf 882796790993436705) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 7453367395972985421850) (lf 6376087639) (lf 6376087639)) (lf 3195179)) (node (node (lf 810742502202318980) (lf 9371846801737359360040) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 110514274869385) (lf 6051225685288554807304) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621357445551554600) (lf 9002902928456405270596) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260771)) (node (node (lf 12617883812) (lf 9372026955618059157562) (lf 12617883812) (lf 12617883812)) (node (lf 13893165199) (lf 891803990382395404) (lf 13893165199) (lf 13893165199)) (lf 136905641205941) (lf 918841538447507508)))) (node (node (node (node (lf 11074084997) (lf 7600761199080276983824) (lf 11074084997) (lf 11074084997)) (node (lf 7583703081) (lf 141296371138568) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 693632409685622798) (lf 16174948497) (lf 16174948497)) (lf 13798732086666477846582)) (node (node (lf 7600842271574514024582) (lf 6346436649659320827928) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094124059) (lf 115459526115348) (lf 4094124059) (lf 4094124059)) (node (lf 14564384969) (lf 882796790993436692) (lf 14564384969) (lf 14564384969)) (lf 3178761)) (node (node (lf 981886983952621706) (lf 8855220868584682405918) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1459212463857270853) (lf 1157552660737228868) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 7231871364596804927524) (lf 1827037) (lf 1827037)) (lf 3506497)) (node (node (lf 26940786663461) (lf 7379535393577343860780) (lf 26940786663461) (lf 26940786663461)) (node (lf 181425459003467) (lf 8560172030501967134728) (lf 181425459003467) (lf 181425459003467)) (lf 8389238829) (lf 3309941))) (node (node (node (lf 40134926016521) (lf 6641584550441164013584) (lf 40134926016521) (lf 40134926016521)) (node (lf 1523892) (lf 88520215609356) (lf 1523892) (lf 1523892)) (node (lf 46734814781461) (lf 9002704740385986658318) (lf 46734814781461) (lf 46734814781461)) (lf 113643749955258445145505848)) (node (node (lf 221205) (lf 7379508360984463310872) (lf 221205) (lf 221205)) (node (lf 12685107373) (lf 945840589646340122) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 1098987168514752532) (lf 121510733439179) (lf 121510733439179)) (lf 3408153)) (node (node (lf 10551960966121102983182) (lf 6420241649148895789096) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1630279) (lf 1044950573076250706) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 9076689887159191650340) (lf 1892581) (lf 1892581)) (lf 3162443)) (node (node (lf 128104984289445) (lf 9372080991117006307372) (lf 128104984289445) (lf 128104984289445)) (node (lf 6241755205) (lf 1098956382188716044) (lf 6241755205) (lf 6241755205)) (lf 131956832059566) (lf 3383707))) (node (node (node (lf 7379454317793767399556) (lf 6862972500923845558288) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 65424767508519) (lf 115457378631692) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 7748515294555805351950) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17047437498)) (node (node (lf 14429905031) (lf 7379454319987958022172) (lf 14429905031) (lf 14429905031)) (node (lf 8523341871) (lf 891802896977936420) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 7748371185964799000602) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 1351717) (lf 7896017203845363302440) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 7748272096877392019464) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892551) (lf 9002902911963730853926) (lf 1892551) (lf 1892551)) (lf 3539291)) (node (node (lf 19998916654) (lf 8855337975369133785142) (lf 19998916654) (lf 19998916654)) (node (lf 12322848423588720623686) (lf 909811792090447884) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 64329148440629) (lf 954870333855924252))) (node (node (node (lf 43433863667727) (lf 7600959357463881646096) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639465) (lf 882794047180668942) (lf 3825639465) (lf 3825639465)) (node (lf 14430134471) (lf 747682203089190932) (lf 14430134471) (lf 14430134471)) (lf 1056893)) (node (node (lf 50029859676187) (lf 7527172387765978988572) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 909818394999078950) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 9076680874462378754074) (lf 8523604055) (lf 8523604055)) (lf 3359023)) (node (node (lf 1026919682631049348) (lf 7896161319033439420456) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119310502125705) (lf 7453178234893030866952) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388489) (lf 9002956971651933814852) (lf 132506789388489) (lf 132506789388489)) (lf 3211625)) (node (node (lf 4228243495) (lf 9372026963314640552008) (lf 4228243495) (lf 4228243495)) (node (lf 5436465229) (lf 1107976775717404684) (lf 5436465229) (lf 5436465229)) (lf 139104664330421) (lf 954873085252239432)))) (node (node (node (node (lf 9597689991) (lf 6346391609265000529936) (lf 9597689991) (lf 9597689991)) (node (lf 11879702673) (lf 738665108095639560) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 891790796242714638) (lf 6107603027) (lf 6107603027)) (lf 136905775308983)) (node (node (lf 44531361898509) (lf 7822176175558769311768) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564859) (lf 141303753916436) (lf 1564859) (lf 1564859)) (node (lf 16711885013) (lf 1044926379994693652) (lf 16711885013) (lf 16711885013)) (lf 3244301)) (node (node (lf 33537051025421) (lf 7379517371482252951582) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747322053) (lf 1157536168196784198) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826977) (lf 8560036937906308562980) (lf 1826977) (lf 1826977)) (lf 3195205)) (node (node (lf 57728185999399) (lf 7527172396562072010796) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410282221707) (lf 7748542312855034740744) (lf 120410282221707) (lf 120410282221707)) (lf 200119438377004) (lf 3277175))) (node (node (node (lf 1188989886728962057) (lf 9371702673355143708688) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 64324987297813) (lf 88521021014028) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 7305649321597894688782) (lf 64327135043605) (lf 64327135043605)) (lf 9445854497302812360920)) (node (node (lf 1946361877) (lf 9372026936926361485336) (lf 1946361877) (lf 1946361877)) (node (lf 12685058205) (lf 1044923634571608090) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 1098989367538040852) (lf 122610245066955) (lf 122610245066955)) (lf 3375389)) (node (node (lf 10671579279) (lf 7822194198753371848744) (lf 10671579279) (lf 10671579279)) (node (lf 179225630408775) (lf 74768132964360) (lf 179225630408775) (lf 179225630408775)) (node (lf 16443580645) (lf 8560235096289913225252) (lf 16443580645) (lf 16443580645)) (lf 3342667)) (node (node (lf 128104984289417) (lf 8043618181331607306286) (lf 128104984289417) (lf 128104984289417)) (node (lf 990906280989769924) (lf 91262015406092) (lf 990906280989769924) (lf 990906280989769924)) (lf 13577380161131920359472) (lf 3539327))) (node (node (node (lf 111061010333835) (lf 7822203192758487072784) (lf 111061010333835) (lf 111061010333835)) (node (lf 1515703) (lf 134148203487244) (lf 1515703) (lf 1515703)) (node (lf 65426915254343) (lf 7748524301755060109326) (lf 65426915254343) (lf 65426915254343)) (lf 14020102025498824769596)) (node (node (lf 117659959230598) (lf 7379472334386467536924) (lf 117659959230598) (lf 117659959230598)) (node (lf 12819325087) (lf 1157536165915082788) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 7231871359099246788634) (lf 16980353243) (lf 16980353243)) (lf 3211559)) (node (node (lf 160531650773029) (lf 9150404808059149271080) (lf 160531650773029) (lf 160531650773029)) (node (lf 48933166964745) (lf 747672307484491784) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 9076707902657212792870) (lf 15503777959) (lf 15503777959)) (lf 3440993)) (node (node (lf 368677) (lf 9372080996614564446262) (lf 368677) (lf 368677)) (node (lf 14027448519) (lf 1107970178647539724) (lf 14027448519) (lf 14027448519)) (lf 13724936103172250681428) (lf 878300894658461736))) (node (node (node (lf 87420906365067) (lf 7600977371862391160848) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639529) (lf 1157536164438687758) (lf 8120639529) (lf 8120639529)) (node (lf 16577650887) (lf 945840589646282772) (lf 16577650887) (lf 16577650887)) (lf 2105597)) (node (node (lf 3959676955) (lf 9372026939125384740892) (lf 3959676955) (lf 3959676955)) (node (lf 1515681) (lf 1044926383820439590) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 9002902905366661087258) (lf 8523603999) (lf 8523603999)) (lf 3522869)) (node (node (lf 1324087980348211239) (lf 9372026945722454507560) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906181) (lf 9076491713382424199176) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 8560199086184591867974) (lf 136905372803273) (lf 136905372803273)) (lf 3195245)) (node (node (lf 11879702695) (lf 9372026966613175435342) (lf 11879702695) (lf 11879702695)) (node (lf 5436448785) (lf 1098986069003108364) (lf 5436448785) (lf 5436448785)) (lf 1117027413064843444) (lf 6346364587667236257808)))) (node (node (node (node (lf 1171591) (lf 7600770206279531741200) (lf 1171591) (lf 1171591)) (node (lf 16174686381) (lf 891801246032773128) (lf 16174686381) (lf 16174686381)) (node (lf 7718264915) (lf 1098956382188765198) (lf 7718264915) (lf 7718264915)) (lf 1117028512710705334)) (node (node (lf 82209907429036952849072136) (lf 6641602569237720039448) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 747686059164614682) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 909834881834975252) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 103364831715482) (lf 9150485867354883948574) (lf 103364831715482) (lf 103364831715482)) (node (lf 125908377247941) (lf 1157559257941311558) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810593) (lf 7748515306650433257508) (lf 1810593) (lf 1810593)) (lf 3162439)) (node (node (lf 89464347826477860678582280) (lf 8043699245025388494892) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 981896882577490058) (lf 78066667864076) (lf 981896882577490058) (lf 981896882577490058)) (lf 17114734767) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 7379472327789397770256) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416622757) (lf 141298384551948) (lf 12416622757) (lf 12416622757)) (node (lf 134704738771155) (lf 7231871352502177021966) (lf 134704738771155) (lf 134704738771155)) (lf 9445854496202495295672)) (node (node (lf 29139004497941) (lf 6862900449926877265948) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341815) (lf 1107974029354909722) (lf 4228341815) (lf 4228341815)) (node (lf 14698569931) (lf 1108000964973576212) (lf 14698569931) (lf 14698569931)) (lf 3522845)) (node (node (lf 270367) (lf 6641611585233067819048) (lf 270367) (lf 270367)) (node (lf 127007486189767) (lf 882780298318807048) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547813) (lf 7305793449980110340134) (lf 16443547813) (lf 16443547813)) (lf 3162451)) (node (node (lf 8560118005452542083208) (lf 9150548926545760272430) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 120960038027460) (lf 115454224007180) (lf 120960038027460) (lf 120960038027460)) (lf 132506789224625) (lf 900827137522073616))) (node (node (node (lf 42334217805837) (lf 7379508356586416799760) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564855) (lf 88520215658510) (lf 1564855) (lf 1564855)) (node (lf 119311441748167) (lf 9002920913168100835342) (lf 119311441748167) (lf 119311441748167)) (lf 2089087)) (node (node (lf 10330573028833030774792) (lf 9297933718055750565916) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 1157540563961659428) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 8560036932408750424090) (lf 14832803997) (lf 14832803997)) (lf 3326247)) (node (node (lf 99517145063557) (lf 7600959370658021179432) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485861384) (lf 945830694041583624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 9076843010646034153510) (lf 62129453998121) (lf 62129453998121)) (lf 3539297)) (node (node (lf 103365905588388) (lf 8855419042361449857082) (lf 103365905588388) (lf 103365905588388)) (node (lf 113813078204559) (lf 945846087204503564) (lf 113813078204559) (lf 113813078204559)) (lf 139104933028069) (lf 900827139401121836))) (node (node (node (lf 113810124955783) (lf 7896161305839299887120) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416639129) (lf 1107974028549603342) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 747687700647411732) (lf 5973401625) (lf 5973401625)) (lf 3219847)) (node (node (lf 102815008792731) (lf 9297915704756752678942) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105505) (lf 1107976778603741222) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 9002920919765170602010) (lf 14967038159) (lf 14967038159)) (lf 3473723)) (node (node (lf 100617059377319) (lf 7527055302971760164908) (lf 100617059377319) (lf 100617059377319)) (node (lf 7969930299079227113608) (lf 7453223270889304653832) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 8560235117180634153034) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3285391)) (node (node (lf 12819226767) (lf 9372026973210245202010) (lf 12819226767) (lf 12819226767)) (node (lf 14027448525) (lf 1044943972181000204) (lf 14027448525) (lf 14027448525)) (lf 66528440377399) (lf 7822104113566684741648))))))
set_option maxRecDepth 524288 in
private def p25291 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16162c3852f0b090d7e318835f0f3a1e1439649d785fa0be40dd81c1001e36d2371c68d0dc527560da816a931b19dc33a89d70cf627542c5898d1caf0bf417981e49cab01540064e53867239461898e4f9b8a1c7a3d2c7a70f49366e6cd81cc9c9b392c18a467d8cfa1b240ad4e4b8e3a37f40ad4e49949205ea58fc6d10e371d4438d46d38da62c7c18a456b8ad614d23d4c79b0f511ad634686b49c8f01446dd4e4586221c5629687151c871e7c3b04e418a460bfc17c801901cd38fe14c82309bcf14fc6f34e3d80a2043a71dc54d0b5538e614c81069c6f153c1a54e35826e04226efc3a91bbd38ce36a868f8f3e1a3a703c6770cea192426080808dbf1b7c70383389c630bf41758023003e0802717c46f069538b6028800c9c5708dc0ad45058cea1414295410185ae040409d44e78ce211f4273850c86970c141a54e298cea16b21a0c401001a0d04181837e9c4f0bac28a813a8cc3143433087ad0ea5389621284c49c47084c0f245c18cf6102c2e04a439482290c1804e218cf6170270fc4d309aa0cb26ccc70905c926e62968d99039524761c983bc92132474036806b1211247648e806913713876181832a9c2b3854172468b8d7a0a44345870086830c141a0800c9c371a343af4e198f4e1d0a3adc68b0eb6143270bc51107d5385638387ad8f5e1eb2709c7a70de5384611e82e50de61e9c3844dfb893618f26f8c519070d37b629c832a84bb0a5c12e82308af715ec31f4a3b947628e41804ddb84360ad437ac15d03bd1aee08e823d0d761e6c37a4da58a820eda599c38d1bb60732594c4db08a12c5e2968df102f12c4e2a78534961f153429a4b0b80ea1b6434fc7950d3d2b0e2a08534957719942a686208df71ebc37d4aad8f4e1ae2386c6730b6e0b943c187850e192a6e33786730b2529ce28687490f5e1d4a50ac30306ca0d0a4fdcbb5048e2f0a3c0c53f0a691dd63c087398f5e1ce2399c6e50e4f1e7c3ba467f9bb60e3a041c6e50cfa1dd42cb408182e219ec33b867505fa0bac324864b093e0a3439985ab0b5a0f0c0f58201010602041f383e30cfd1a0e3a887268cff073c37386eb0cfe1a0c36b87210e6a0e4458b833b02fa114c12680d88e6719dc33a864b051a14bc2a6854513f62b0c55c8733031a06640ca8a151536003c6f3816b157607446d787650d031a046d247338a9a27ec5618a730cee19d4324867b0e662ab425f8ab508b62c2c373867f0dae1c840bc8ae506752c2e4fd86770cea1ccc556864b051a19ec54b8a6707c616c40f581ce952f07c40e7473393f6153456186770cea192c297828d0c92127c33d8b0b039e07340f585b107860e440eb873315361a046f387651b5e2aea4fdc54d13f62a5a585c67b0cea1b9c375867f0d061b5c39a817907222b960f583c30b612a5e0578a969457005c04349fb8cee19d4324851d0a2a27ec2628a730a8a14bc325828d093e19ec33c8ae5145616c40f581cf0dce1ba433f86810dae1c843b2817d02f22c2c587855f1402181c2964b0f94e619dc33a864b051a19ec51585b103d6073c373867f0e421b5c0be86e90d021d9419c86090a592c2e3028561067129266f586d4945727ec28a83c30cee19d4324849f0c960a34297854514e614742628ae50a6628ac34086e90e6607341c88a4894571c8c3b2833706760d341a8835908a610946d78a2b0dd61a0c39a8391165611145854a2b839a28ac6f3844503ae2b2a515c5270a3a36bc5158b1300220ef41944ae58cf619d45948b0f039e07340f585b107860e440eb873315ca1a046f387651b5e2cca587c6790cee1ba437586810d061d9439a838f1b5e0e9c5998ded161d27ee0598dfa8ddb19ec33c89fa8d0b1a143764dfb8cee19d432484bf1bf52c863768311163f1a1438e4a738cee19d4325854f0a8a2c742a68b210a5e0a34324849f14e6073c37386e90cfe1a0436b876502f236bc0ca8b1f1bce2b4a539c54f0a9a2c84297867b0cea07ac0f885b114e60f0c1f18b1707221ccc39a86810d061d943758daf039a2c7c6f381d715a5383e1c88ddb039d38366e683369c171a1436f4e098dbe0cec703c6850e511a763d0869c9c0b003c0b54e03879637924e9c67b0cf2157c2b089d293f7157c2b089fa9c0300446da4de59bca14b26ffc7950e6537f634286d29bf72ad40578a90839307240ad8df99bd61b9239fcdc50e7d37de00c800c9beb00640e047418ea21d026f9c52d1be31b5c3d087629bdf06540ac4ded888a17c26f5c79f0d9137a66ea838e9b2f365c39949c58c1627126f3c6790cee091c2f94de58ed237641c84de38eca36ba6f0c3a71bbf0e3c6eecdc70621376e3758dd98ea21cd26ebc3a7071d375639a852d0d061da26e9c67f0dae05da6dfcdbf046137461c88dcf867637366d387309b970e9c6e4c38f062a371e3978dc58f3e1c52236c6790cea11b430c4dc383ca05aa6e0c24d046136fe126817c9493076c5244dbd8dce19fc36b81789b77007c0064db983ba0eb46dbc11100c936d600b800c9b670e9c18a4db183ae056a6d7c5c30a5936b66c981ce9b5714b419d8da98ec6369e3d087209b4b1ba40e64da38f2a1ba26cacd95039d368637485c30d02367e3b2852c9b3b11bc2144d9b8a5a36663748d978f2a1d926cac17d1b271b9c6c8c7a10dad363e1fc820f0abe16da6c6c33d06f9) (q (ReplayFast.packedGroup 6 0x2aa020c03d001e19d433d87f302ba069c4d68041002e026a020c6750cf6149c17f82fd0156220c02c8a3f1cc228c201fc03d0a4e0bf417f86750cf619dc50184d1028200ec34386b9023a19e450082ab0de6053c02089cb007e220c0558e570cea19ec01e8017001e1fcc04dc5270a3a26bc4d283bd0133014c006403f8cf619d40488059007e26b2020c5d304e608f201fc00f02ba0124720804e807b19ec33a803b0d0e00fc4fc852705fa0bfc05688830d72148c17c809901ce22dc05f89cb008200f41c38317134a016c4d78a0902ba00ac4bb40418cea19ec17f82f90a46039c45b80bf1396149c17e80ad110627bc513804102ba01644d640998cea19ec29382fd05fe02b44418677140613440a0851d023a016c4d283c1062e27bc33a867b0a4e0bf417f80ad1106148c17c80e7141e00b445b403f8cea19ec29382fd05fe02b444187430d7219dc50184d1028219e4500851d0ba2120c01f811d0876016c18583c1134900fe33d86750a460bfc17c80c1007d010633a867b0a4e0bf417f80ad1106148c17c8a09005a00fe07388b6807b27cc33a867b0a4e0bf417f80ad110600ec34386b90cee280c15584d1028200f418b89a500b6046c51f80e9010100f6291851d1bce114201dc6770cea19ec50181410cf2280433585270a46147417f82fd0d5e1e6404c89cb007622dc245827901be037401480c1015a27e4441802b005a25dc4f7803f02ba26b40208387007a1142020c3170b1e269201fc66b05fa0be4179824b038600f62e485590c6100ee3cc86750cf219ec500866b0a4e0bfc17e809b13fa11f401d8883015a17d401f804112ee161413b8a55152618bc088812e807719d433c867b1402026c4fe809913960b8c01e8277007625da01ec6750cf602644e5809b13fa1c240a086770cea19ec50182ab0cd61e6433c8a0108fa0b8c17287550a460bfc17c82f301ce00ec080800f007a092c2e486308203390417f82f90a46039c04886750cf61fcc024800d0cea19e433d8a0108fa19dc50184d1028219ac2938515020224b427882cd0a1a270c1fb83f5134a27dc533807d072a0d9c1f541018cf619d428a82ff018e263415f82c713ce270c03d810080770bfc17c852301ce00a472086750cf219ec500847d0eaa1a8c33b8a0309a205043f9866b008600ec4f783fb0a1a139c04f84f113fe019c4968e270206003204dc6750cf61c2433b8a030556050433c8a010cd60324065892d131a09b416482e50cea19ec04c89cb0d86050433c8a010a4e148c17f82fd05f2039c04d82e3110600fc05585f50b0a019c5498a55022204b2171c67b0cea083410589771bb626b204dc67b0cea01040218883041a25da04cc7090d861abc33b86750cf6280c15581410cf22804335852705fe0bf41398e65116e026c284847d13fa0324065892d131a0b24172813500ce02ac44180990cf619d41718095026a032449640998cea19ec33c8a010136121c4f7847d13fa14243578e65116e09cc38486c30cee280c15581410cd60324065892d131a0b241728135041a02644bb80431411026e33a867b0cf228043578e65116e09cc33b8a030ba608cc3cc86a302821fcc335852305fe0be4318835d018a039c72089f9005200f400685870bea220c3168a5b01360282316c67b0cea0fdc1fd89a513de0c5c533409b805219ec33a82fd05e60bac106820b040e25dc4d689c3008627bc0ef83fb1cb2026c03382008beb00fc02087a88b0f0bfc33a867b0cf228043578e65116e0d7413986771406174c33587990c5a1c2436182ab0282149c17e8111025e27f406480cb125a2634164812d05ca019c04a8586825f1d5436186770cea19ec50184d1028219e4500866b0a4e0bfc17e8605131a031c49684f10a1a04bc03380970b0f02ac441435d8cea19e433d8a0104e619dc50185d30cd61e6431686310d5e399445b82330a460bfc17c8a3501ce2a541ae803d807a00ec3d4435d8cee19e42fa82ff05f2148c07380291c8217ec3aa872b0cea19ec50184d102821fcc500866b0a2a00342c3830b0a7a11145488db5062e27bc3d4803f11060fec286835d08b20cbc23c89fc9b6b19d433d87f3134a0ca402d80411105161e6da8a670a7e26942c389ae9ccb09cc0a0848b017e0372396c1430e591c2e17280df0e161ac63cd86b09cc71c2c1724e618cf619d417e82eb00ce07c410089c29c5319ec7144e5f8286038405086a58d621e6c3524a678cf619d4293851d05fe0bf417983b9072e014c02a839513fe02ac0918e2713ee220c47b892d00d603bc53346b38eba1aca72dc67b0cea15440fe85ac823b0aac08e47a98cf619d43d4855b1cbd1ea633d86751cb627ba3abc6b10f361d5a346c68d0e9d1b063d786c08e8b1ea43a2472d81c21cb408e47938f421e4a72cc1a71cb926be33d86770cea39644d78a029cbf15844bb4e5d8a7e05b272dc55d12cd26be2c689ae9cb319ec33a8e58944f19ec33c85850cea280445b897713de15840188a269cb316242c789ac9c270dec1944b1f963e0562354c68d0d5136a66d4852c9b6b19e433b85f28d77050435d49f5847a384c35749f38a7619ec33c854b035215fa4d2c2f305fa19d433d89f30cee27d42c581e51349365e2968d9707191e761888783963e055a396c6b90f4e1aba344c6890f05161e17e82f303c1) (ReplayFast.packedGroup 6 0x1d64286470f8eaa1432355c7530a190b9638782e4816b1aac05a49578cf600ec33a85aa826304fc0984133827e04ca04fc145013d04d609f813492ab19e46fd421d829a0872020c01300810bfe00782fe813b051404e4953804a38ba496c03b1c5124a61818e1e923f0c0c6f640ad829a02b2054c14d01510ca618183288157053405541218292048208fc149023d048e0a48122873b0c1c1ce432786060c9a196c3030659109618484248f3719cc6c7432586060c921a4c30506910d161828344868f0c141a344278612109a1cdc30707350e8618383a081cf052c073439f860e0e7a32ec6770cb918fe33c863e8c7b19e431e463b8cf218ea31cc6790c7118de33c86368277051c09d446d860611b21a1c54f060a16bc1a185b5069a158a370c79b0dc1246e328864c921b16d41e185ae8e230b942868e1b0e2123de0b981568e0f0b9414886fb0e0d23d638382e491db0b943898710919716d42d648b7811e332a441c3e7011d21de0ca817a811f01440474873874e0c42377c7af0ddd21be6d386ca90b71b240ab47618ec214b2412cdd50722127c21484531b55208e1c8881d893e10a618484288fe7393c19c47979b9a0e423abce51066d1d0e72783108dd300ec33c86750dd11cae01d85348e1304dc71e404f8cee19d402746f3885a0c4a376cb0b02f91a863a886a08dd3099c30d4607802211422e9c24d0de500ee30380670076174a36bc6250c211af60cc817a807700ec305c6770cea12fc32446018efe1e5a2dbc19905e500ee2a7855100750e0e00d800c85f301b40378822809f130c3244043831a2c5a01dc54d0cee19d401d8b010f32192a01dc60700ce148c28a84790cee19d42a2804f07861d0c01d824d05f2010c1c181f102fa1b5c3d086e70b6e192c297828d0452071c0e881688b6f072c0eb8adf08b62b4a1c1caed08b62bd2021c04307050be62db853305fa0be40dd870903810e0e3038b1d15f2182c36340438cf218043f9403b8e86151417e82eb0c0e019c1008383045a1cac30587570076010a305c1f115f1180633c86010dda1af2301c91f137601a4439403b8cf200ec301860b0dd1010e33c8675103a00ec0218966903b180c30589ec8fe718044f6855d12c51ea60ad86c98a5a390c36446318f4218c23b2cd910e2d1cd638a83148c0f15342a886068dd31bb44ba46018cf61802343c26301b1181e3d486750cee1924325829901022a845808607097e02cc57a46078a8a19d433b864b0532020457c854f0c92127c14685b70a6614bc33c8af10d0e275c01d86e91b5e2bf42f982290a5a181c3ab46e98cf619d43b487650ea21e5439a86e907222b940e747a98cea19dc3258a6d0f330a6404047878d060cea300c9730dda27aa01dc6790cea00ec3d486010abe27c23c1c13701b11dae13382308ecf098c11847638ece14b23abc67b0cf21d5c4e989cf0aba27423abc67b0cf225544ab855b12a51d0e2a785450b6e14cc293852306fa0e14396c0111bed1cae2a885450b6e14cc17e82f9037607040af8df68e4337cc0bd4709801e37da379c28d0461180633c86750f5225e21c1c6790cea0e0c37986030c0226ca379c6750cf20e0c4c686051381023e00f8137011d1b7e1e183908d8f38240be46bd8ab625d235ccdf302f91a9e3b5852c8d471d8c29646878b6e14cc293852306fa38041c246318e420cda2dbc63100ce19dc33a85d30b6e013a318c6a30d0e18c435186770cea16dc53b46a38712174c02886770cea1544040864b0c9228fc146849f0d1b0eb40ed862e8c6318c4027868780a2014c2a8808115e119ae1a883108c6319ac318467f834e05aa335c0510cf619dc33a85510b6207ac040864b0c9228fc146849f075a19fc0e746318712174a317c67f039918b6429887700de20722fac5f5104a01bc42d45f580d601b448645d38a4e1454027854f07d516de1cc86488b0f2424437404f8cf619d417e82eb0b6216ac2a88200809b013c000804c8aff0504060827501c1082e016820b00b2397a289c5eb0a69087610e80aa8a13140423c4383936a27144df4381870214841c144f1880a135429544e78ce616da092c1490249120e10e81e488fb0c0411f81de88db004429c8e1287f3143c28983bc86bf007c042435d826212ac34686c6865709e4245850d0eae037217fc017014606b402442f38dbe05ea171c3bd064d0afe3c1831284ef154c23642738a8a15fa11ec0c1099e1cb211cc78703871d74353409d84220ff404e40df8286037a0aec3f90ab6121c1af412f8a6e04b62a38534823b11bc069411b8f561d7435e40f581ea23d447680fb119503d607a891b01de2792081c3051b3903d607a80ed1251040629e85348137153c2d5404382e62be201dc67b0cea147417f82f30076049447b403f86ce011a01ec423089100ee01d867b0cea0bf417c82f305d607a44d6803d03ae28ea01ec6750cf60bcc17e803b03d2076c4d6403b807e00f4007803b0d0e1d0c33b86750cf6280c26886791402149c28e82fd05e6026c1e0830b062e15044fc85d1090610ec06088b70086370a04dc9a505fa0bcc0f289ae80831504195403f829e00ec34386f30cee19d433d8a03055619e4500803f013601044e585d304e608e204dc03d001e19ec33a87f30cf2280429382ff05fa1ea42c28a55003204440248ab91c5a))) (q (ReplayFast.packedGroup 6 0x1bf46cc46b98a8a15820cdc1550a8a116c22a8459033614b438d8dd9134a158469f45d3893e2c2a0cdc4530a8a0d2471b834d06ca0f0c2968d9f0ec2066c38d8dd91b461da46f581d707220e344d281cd03962a6c0ad815709420e94573829b0582081413787108ac30c0c29c85348337275c68741558716066c00080090ba61a8c6cf87611b4e36446d18deb02aa27f405980250ac2093471f801f14a9158601289fd0d461e4c6c88da70d7205ec30881f10ac20ce400f8c3693fb116c012801f003230dc5be81f103322c5a2e9c5d313fa3162636c34d0856387262cc6a31b3e1d846d38da31bd602cc5528d2b19a20cec1e58e4718752a960eb873c93fb00940cd45d388b60094695801f03ae3164209cd9f03e2368c0e5419b9b3a1a8c2968d9f0ec2369c6c887931bb2368c3b48deb1b5e055420985d3016627f4552819b19922aa61a88338954b38fc14c824d0c26184432f864f02f6127c2b0838f06720e9c68e49fd9b3a14b46ec8d9f1b461da46d786a31b221d846f581550826174c0598793060a153c29a854313fa280e0588c6c93fb38fc3d08299049a17b4309865f0c95174e229845b17ba0c142a78e370a6a0f0c2a18391071a127c25383a719921e8414c85ed0c99104e3518d911b3e368c3b08deb02aa14b46ec87691b5e1e4c6d384130166174c2a78bc71c7e27f412683390c2215840bd45d3978e38fc12686d71405104e3518d911b3e368c3b08deb02aa14b46ec87691b5e1d643af845b08262f72115c5d30d7105560ca81d710ee05540e6824d04660a34115419b99962aa4552819503ae21dc0aa81cb033607324fece3f049a21dc5ee441388a6153c1a48e37069a0f0c1c8838d082625d45018a9113f937361d38db5862a105c1c74db19c7e0a6412686130cbe02c4327849f071e0e9c6514a5b83ae296a6cec52d1bb2367c6d187691b5e1d846f580b31b3936be0ed83ad161636ae24f838e9b3b2f4c3d082331b622f826c7c1d7136b07c40e542cb8c22183433682cb136a198a58ec35906712c2e0e68597051a246a533c1db075a299c0e54b01871a2bf61e18347069a21ca57ac0130a82074457a8af9831a05aa3b3c76714692b0e1828ac295eb0e8c2c68329069a159a576c0130a820e8c4bb832908560d344ba4ae586b62db256fc6250bb52b4e1e58dcf07192ae614a822e8f3f15043cf4aa184860c0254ec0b118f12a5627282bd024907de14681cc834715440fb81a3030d2a4e04980629523075c4ff4a6d846617da533c06300da0e3252dc15b04661e824f2c02313c9295661186bb199528fe1a983389197232c30647a78c1a159432f85b50b1a1e9c2d54a358aa2062c0c3824d0c26197c2d985ad0806283a518c3c30c26197c2d9450b8c2209340c4818d0ad215941a6858d0f4e0d1a162c6130c2219b4162862b05221bec37e88f50f62142c3314a278aca162c2ec4a0f844638824f2cd9f1b4627943b3c1eb0ece073a4f2c55113c928261d3842f0629280e0808be29403183c465c5650cbe232a4ffc19d02ad27f60808367168927e6126818a934b0e9c4d2831493ef127c32649f38d321baa4f8c34713df0d3418849ed9b4637fc3b4890d83960e342ca81eb121927ae0c5818903d606340e58df902ad196632c864c93cf07ac2da85ae93cb098c0c54767851a1d9a4ebc3a713a737741c649cf86060032080c3030201272e31286a30f2618424b9c3050a9e1e021c5c78d12e60e2c4e2c0b3138302c463749bb855e07924dac75b0f69263632885b50b2125de2a0832c871725dc3b087591b3e1da46d1852d1bb21a8c3c9875f136a26341c5838f071a127c1e183cb138626ec4e049c3811e1c240f5828d039d270662389bf848e1e821c5c7610eb20e2c4c649bb8c4a18444d7c24d1c7d0e2e29687410d46369c19d838b084210ac4d749b5860a153c0128781136a0e3c1c6849f07860d1c1a689b30c4a2fb414c891b12f126d61d683a715862f924d9c60d0ac6197c2da85aa935f0e8c1d683a717ca26b62a08013065925de22d87610eb214b46ec86a30ebe25dc4c649a588260e3a4c6c7a10466091c6a78c910c4a10c42ed497983b60eb42cb497788a60c142a780250f020d2c1a483c3069a0e441c68413075a2fb44bac6250bae16242b149738ede1ebe0588c7e8f4f0f0c1c647a1853208ba3cfc01302dd0cce1998795871a0d341d183288f1b02c464b478b8e7e0c52163c367003a011a134c3ad0719066e163826903351e1632f860c8eff38fc54e419b85360a4437d88f50336055a39ec1cd051a1cf23bcc54f0c9e16cc36fc49f0dbd1dbe0eb8d9f1b461d760e687a90ea30a34119822e8e7b08bc389c23302b51aee1e5833a86bb127c48d413f827e0d7223ec2b508f9082e1fd820a85c70c0c171432b82860caa33cc2a50d750576338815c847b121411e457f890a15fa2bdc6790af504660a081188cc719b433140a1828a0282070c14301c103760a180dc8caf19bc32b47038e261c0a37bc7130ded1afe38986be8e0b1d7439e46c58eba1b1234dc7050d351a4e38286928d331d4434c46918ea21a4239dc7850e751bc63c286f0816b1e9c05a474b8f4e1d2a37ec7a70df91d263d787488edb1dfc3c647698f2a1de234bc7950d2d1d7e3d0876e8eb31e7c3c547558f3e1db2296c7690a5914363af850c8ea7) (q (ReplayFast.packedGroup 6 0x1a0634086cc9387197c126860e92eb098c4f54795815e32223bcc795066d03ee07d8d9f1bfe25d41d3838f093e14b40aac71b0ef103ee4ba8e2701f61dbc0aa8d2913861dbc0aa897501f634a41d3852d0e3615143358d36938714b43418b4913fa0f2c61c83c515b22b746cf8dff074e0e3c24f84e907861c6c3b48da30d46243459d81d303b21d4c25189c3199d2d261a7845706712cee518833110e525d63b78e2912ea367c6d18dff0ed236bc5ed4a27815e32024bace2701f61dbc4ba86a30ebe364429686831b3e368c7038b490a5e15145138e03003e2cea61bc3390c0a15a259dc00114d22cec2228425084e3874196846108d613c25a4c6a30ebe364429686831b3e368c0808561144e380c00f8b3b98762cec00c8b4906b206642b44b3b9876189461e4a27803e0f3461b49759c4e1d843ac86a30ebe364429686831b3e1da46ff8da30ede36bc7208a270a8a14bc70383891c0625d45d18be1167605ec126822d0466390c215844515be2f8a721c427064a127c1d1838e967728e40c681991676004402580490652387424c80a509b60fe42954a279c0e367c6d18dff0ed236bc3b087590d461d7c29686831c062e8c4ba8a270ac22f82513c75f1c860934118822d02020a341198a2717c5390e51c8e071b2205ec518818d0332114c59d842508520044024843d014a376a4baca39069a0ce42298425085210ac21e8445093e376c5f1838f06e625d45f04a27839a073c3128173144d28c66c88a3102f9390607d876f1b3e368c6ff87691b5e2f72717c46b08510f360f883cd152d38a66cf87691bfe368c3b781551b5e2f7a518c1eb1461373e1d389b39b3e14b46ff871b10470e3c09fc49f0ef103ee07d8025027d1de6213842b062904fe1d3854f13e103ee713876f004a26cc0aa854f0ef2254c3518d911b3e37fc6d1869f0786373c1c6839103e22a5c1d5817d00ea094407d84eb027d1de66cf8dff0a9e38bc2a78e291b3e37fc6d187691b5e153c2b08be10d461d7c1a6836710460d2c22987790b1a159c0cc8b3a8ef3153c35187930ebe367c6ff8da3039a072c14681eb0ef2197c2d785b50c2605cc2b3482387860cf441149b382aa347c01281550a9e367c3518dff0ebe1e4c720838d07860d1c1a5834d06ca114c69b89b30c4a040469c4e4182aa0eb45ef4e278ede389a4f8c9fd0a5a0f0c38d89f09c7b13042134e2f871a0f0c4a94e2988de0d22713cd9f1bfe368c3b48daf17b10c9e2a7834707ca153c1938347088210f41eb852a9c070f2c701881d0675387e1e1833b1c370e4440ec4531039384e1848dfb8a8a14d26fcc7270ec10b7616e82308b27164c3254ddb896212e42954dbf891e10922c9c6510b6216d42c94db5888a17e262cc4dd084d2ebe6a081f1189d2b4622284248e071d3c381829095372fb40f88bae94ab367c2968dff0e3636d23c3c52d07961e1a4fcc9f91461142e01385570c4a142a4f6c683067123de32f861282ab27940aa48b78a6e14d23d8c5950b22076432b47398d361c7237ec68503951bee1b08346882b15241b28346878f1bec148426d8326055a0cdc011123d05560aa85450336295413684150d4614b437e8d9103a607641e386a31b4e093c012801f003230dc61a8a3f1691093e6cf8da303e2093c54b43c79bb2116c22a8459004a34745688acd003e0e9c4fe8c37071e0f1c0f884a10ea605f237ec4150a5a367c6ec8da30ed2072c48681f1074e007c61a441583ae1a8c2968d9f0ec237646d187691bd607340e58a9b121a0a340f581f107560e9c1d284150166009436f88f71461105622d845508b2009439c426d94aa066c0aa87af0a8a09b40eb845b004a34fc1d389ed0e32105418a426d804a09b20cdc1550336295445b43cd851a36fa127c0b30d461e4c6c8869d18b205f41e68251049e0a4438086fd0d8a1ec4098866300e218340a286711b3122de45b822b9b3e368c11581ce9bab14b46ec8391094e316245bc5450ede22dc0ed8dd503d6376c3518a31049a02cc71f8bc69bb71dbc0f881eb0166376c68e8c37199637b64fe8de78786023a6edc545060a373c1a385af0ade14d26eac1f108a6116c6ea8bdc916f1dbc45b89b90a8a376a6eec49f0721376e0f5845b0d4614b46cf8a311bb2368c3b4824d016624341d38e3f199122de3b78545137207ac0f88ddb1a3a30dc4fe80b3078622da6edc1f103d614b46cf8dd91b461da4059890d074e30d44418cc89bab38dc6e7c3c307ce27f461a4d9d87863742518cda70f2628c419d4c598d4614b434e8d911bb201d40be83910592129458bc29102621b143804ae783e205f23a9c251049e1c4236fcce518961c2436f808e8e73312c58186ab0e720f441c8849f094e1c24672429b87a21cec3a9419b82aa066c14d826d1a22295468783a713fa2b4c2968d9f078630cc6ec8da3071e02cc24f89c3198d295635c8154934b36a419c426d8a8a075c35c86a31b3e1d846d387931b461da46f580b3039a072c54d81eb134a0f0c13685b2934b27f419d8d3e8537066c0aa8545053626941a383c313fa1ae468749fd874e365a4d2c34d06ca343c3bfc71510e50a6e0eb86a30a5a367c3b087931bb2368c3b48deb016607340e58a9b051a07ac3bc826d8cbe184c306826d049a0b040ad815705360814148877f1349275e248863a934b) (ReplayFast.packedGroup 6 0x1ae46cf8dff0a5a07ac14d84ab01661c6c6e68ce48957367c6ff852d0e362c2c6f38d9f1bfe14b438d8b0b0722127c14c870885371ae4296871b01f607ac2a2834303e234fc5048c90832f0c9c14d81971b3e14b46d18dff0ed21c6c6d78bfd180a12ac4398bf288bb1a8c3c9875f0a5a1a0c2a88a35030e06340d3845d0dbf27f45c68359066d12ae1a88bf2894729cc255445d87860cc42d783ab8b6a159a1aacd6d16762e62199cc6315ba313a165c4090091065e1d580fb0026150418183270536367c2968da31bfe1da43418daf08b21b7c0cb833307920f1419c834d06520e8c60283551b3e37fc1c786a30f261da45e88a4b149e128c165875b0c4a156c3d587b0832f03ec2a080131b3e37fc296868308ae11745f481ef03da1de41e28331180a1d843ac86a30ebe367c6ff8da301f627ac5258a4f0466091c603862515da15a42ec838f032e1954263871093d7004c2a088828dbf154429a44599b3e368c6ff87691b5e2ff21d5c32705360eaa22ac3cb07190eae07d8d9f1b4637fc3b48daf0d461e4c3af8013060607ac60283ab17d207c47168baa87570c0c2a889eb0f021894603429b94c227941c581f103d6367c2968da31bfe1da43418daf16921b7c14d80b3179a0ce45e9835117950e961a98b728537367c6ff845b08aa11645e684a7071e0e441d583a7074a2c0c583829a8dbf14b434186df1bae379c19d4dd78dbe1a8c3c980fb1bae1e8471f8247049a184431280b1195d375e35187931b3e37fc6d846df81d2367c6ff845b1bda0a6436f4b498a5a1a0c6cf8dff14c227941c581f11692375c22d8339016630b41a88c269baf30a462584a71bad2d266cf8dff0d461e4c296871b0d0629844f2838b03e22d2458583391b620d440588c14969307c422d8b0b9b9a312a530c9e5071603ec0f681f11b3e368c6ff8769016636bc5308e5114cb02c45d94a619b3e368c6ff87691b5e1a8c6c880fb0a5a02cc34180130a82396419483a3071a0e3c24f84a509422c2c0e881d902d606345a48c2914ca30b4530845b06720f141aa875302f52d26009830301622d2272cc34d1752395e22d833892ef004c2a083c30b460e341c883a3093e25dc3278649051a0acc26e81cd0cba07442f7816e9ca30c0c0098e2c9c2b03ec2a083030a690c9e1938c3d81f62f8629d8baf8a921e12561c3e7174d1e161828534868706a40c34327864e0d0a3b3c2cf0ba33854331434383d603ec2a789730d461d7c3c985d102e207c43b38c3d175e318c63289fd0c4a0f0c1a185b308a61e123b3c7610eb21a8c3af854f0a82004c5f083a306522f742d783e718c62bb463245d181f625cc35187930ebe14b438d8d9f0ed2153c5618767074e27f41e18347069616bc2d9834d08a616d432f830f0c1a28d42c885d11ab52b0e07d854f15851d9e6a08d6d0ece35ba714c35b10e5380e6ff838e910705bc11781d103ed0c9e4f2854f071607c40f5832711052f8e123822c910703ec4b98883187a2f8c1d389fd1b3e14b41e18dff0e360d1c1c7834d094e0c3c2168c2e987b0f9c1a3834b0b5e123c2e0840b070e088c112800f008a03240464be38166309a441c0fb12e62f84009854107460ca45ee85af07ce1a8c3b080b30ebe1d644414bdd802615042e08223043e05aa441cc2d15da30ba193c1f117ba0c9c0f588830a5a367c6ec8da30ed236bc5d34bdd83e207ac07d8bdd17c3004c2a08d9f1b4637fc3b4838d121a0f0c0e883470b5e05ac11185c097bb0eb400980b1060a2d260068051173d2bf60588c9095971cbc6e28db294730eb41d38be493f310dc6d949f183b6018a37ec1db15251bee37e87368bd7076c5ee45718a5e0d1a1b6cafd13f9066e1bd819a864f0e9c4f8432389ba197218ec46f12a60d24200836c81f703ec011831d01f638a43b783231b3e14b43518da31bfe1da4341871b1b5e0c9c2b8849f084e10a421584530bd6380c6d98551186a07f44fc45718aa20c2429a852d0d06367c6ff838f07220e9c1e18d1d1c0630d40fe81870ae216ba193c52d0e360c9c2158db317b517ae6d98d1c864f1a8c3c9852d0d06367c6ff8427084a127c229838f146a0e9c0fe8d1d1c0630d2191c31d01f6154471483090a6a1dbc2b081011b3e14b43518da31bfe1da43af87931b5e0c9c1918bb514721a0c2f586fa947307f45f18be10ecf18944f546fb8d0602bc6658e03184517ae1848e4717ba380c5d1432781f6154471485610d461e4c6cf8da3084a114c3b3431d81f638a43b78d9f0a5a37fc38d831d064e15441b485eb085636cc56545eb884e395c24f8dd6864f03ec2a88e29061214d418e85430d461e4c6cf8dff1b462d242f58c3d0c9a10a41468453039e07ac51a431d81f6154471483090a6a367c6d18dff0ed236bc3b786fb088210f418f8323063a30f41a38a39064d1bee37d8427093e0e441e1895714723942565c55106d215845648acb08de0db61a4842906da376a72bcac915963946213842508be376a37dc3d70df5390e327864905661972720c0af1939389e15c865c987b127c2118391078638da61dc2810c752d26237842486d30f5c1b483468a0b127c213432787ae0c9c28286770c912cee1a9887295bb0d44439458d9c6e0d241e1834d071a16342b14ad9869a06343ce4a0187961de24f5c551030e062c0c6824d1401)))) (q (q (ReplayFast.packedGroup 6 0xc2407d81a5001e0d542a8818702c214d21aacbe51c522cf20d2cd9f1bfe368c3b48daf0d461e4c296871b03d6057407d838b034a153c2a88be5074e27f41c783c3093e0d5432f8429084e114c215860d061e18941a88d4e834b03ec1c586a30f2614b438d8d9f1bfe07ac0d283a713fa0e3c1e1849f0b6610a4213865f08a610ac51a860d061e18941a68351032e353a0d2c0fb053605746cf8dff1b461da46d781eb17ca068c0c381a504ba290a124c249138608c21c5cd9f1b460db629f848686870d0c04043558b622634324434382ba367c6d18dff0ed236bc296871b17ea093e1d38822849316cc2d6864f0c960f5c25881d99c420bbc32e415d83b205743c241d982ba03ec18485410a6a004c2fd81d91b3e093c6d185a50396073c0e8828d13ee05ba0ecc24703b1084e1848e2c83b30c2422280410026150472e85f7051225520aec1eb01f60c242a085350a9e004c18585fb1b3e14b435187611b4637fc3b486831b221d7c3c987591b5e25dc12781ed049207440ec816b02de06344f282330b62197c109834315ea0e341c7849f09d210a4229860d0c2619c431586290c4a0d5419c83c506b205742c884c714ae1d4a1a1cbff0686302c323877902f6109c1e283c90856176c2ee86710c4e194c5298752849307ac12780fb0612150429a8d9f1bfe368c4bb87690d4636442a881cd051a164c124818d06850d561aa821318010d56009854102de086c0f28c010cb636d21a1cdc102f5092607d85411b3e368c0f88dff0ed236bc0f58013029e17ec0b5816d056a084c1a182491536120c044805117aa02bc4fd434380260c245d68e4717a60cce0578bc0849f03ec18485410a6a367c6ff8da312ee1da46d787610eb21a8c3af8551002617ec12781d102d605bc0c689e5046616c41098beb17da1894284858b0ac9093e07d83090a8214d46cf8dff1b4625dc3b48daf0aa217ec0e6828d0b262fac1248bed088a084c2fc8641084d09263b087590d461d7c6cf87691b4603ec57685d31bd1084e2a08309088a0924020842712aa19042f841fb856a084c18041978a9e0d1a040c24f032e03ec1c580810a7615144f581a9068607f42558459001e367c29686971b4637fc3b4871b03f636bc6d98bbf086e301a0fdcbf3171a313c1d686fc81030e2c0cb808101f607ec0c68d9f0a5a368c38d81cb0bb2069c1b683550a1627f47148b9508ba0f2c0fe83328a1714b438d83550d06359422e86df079607f4627435586aa35ea1b6c5510d461e4c3af852d0e36367c6ff897306da142c6b78e291735142e2a8850a86db14b438d836d1ad9176635187930ebe14b438d8d9f1bfe35646a083a713fa0f0c2ec866b1a9517662a789731c6e356c22987a683f70e2c0cb808101f6367c2968da31bfe1da438d81cb039e36bc0e8828d03f6003c6028b431c522fca0fdc7610eb21a8c3c9816b02ce14bc29f82330bb2068c0c3818903fa07ec126827b0e0a27dc32f89b90c1e18946b78c651afa0f2c4fe49f78c9e192c26b8e269373197c2d4861308a638da382cd6d165e2cc41d383011bd20ae44fb45d99ab2356c6a08625074e17641ae8de88717065c1c581db1c2a15445f4450b8a161894229858c8e0329445268300894b2ad45588300871702044dc42c587a21dd427342518c4a15a20cbc197049f020411541d38bde19320cbc1d30102065c35c80fb1b3e14b46d186830396074412781a9036a116c0588339191e0d4c5ab424f8a8a14ec518816a83a702041c581d304a230f4127425181f6004c29d8042849f367c127852c83a728446cf852d03a6093e6d18dff0ed21c6c6d78bf114122eea0e9c081071628446cf8da30396073c0e981d9049e07646cf8dff0ed21a8c3c982c5071a0e3c1e1849f094a129c71b8453051a193c326865f0ca2184c2c8825107e60a441e887050e010b160ec81d31b3e368c6ff87691b5e1a8c3c983a7158638dc22980b3051a292c6e082c4949702cc6d88cea849f367c6d181cf1baa0f0c71b8453049d142631285d88087010c2844a11871602043c247a78c4a1e9a4f2c0130a822f741118329121b101c7104785808603ec00985410a1305ac0e889b8871703ec0cb853b0a8a1e146cf838b1b4637fc3b48dae895706a429d88b7000a11660b6816b056a388a1c5c0b117750c9e2168c988537090c55c419793ca0e2a040c327032e0a6c0f5845914221ae42a280fb0a7617ec6cf852d0d46368c6ff87690d0636445188a4b06760f0c48689570b6606cc0d780810cd2142425585251541292e29d85451462114c040890c9463001429a4081831a06cc0d7817b049a38fc0408231052e0a54180814b028e0352486cdaf02d6074448683a717e5284607d834313d7367c6d18dff0ed236bc5f448839b3e14b46ff868314011ec61d38a548687152c1a144ab8a6a0014117822d02de0a3412681d114621b9c0e64487848e220a14dc0fb03d6065c2a283430a76367c29686a31b4637fc3b486830f261ae414d845b016612ac0f68e5714620cec1a683f1049a0f0c1e489570b5e16cc2dd865f0cd218343118671090e160c0da81b31c7e1ec41d38353071e243450884a103b21d4a3d8caa306021eae14a8230895714b4059871b1b3e37fc2558dcd19ad12ae296868308b61aec38d81eb06760f0c0478c3f1412304a14dc327032e) (q (ReplayFast.packedGroup 6 0xbdc17d814b1126254c0dc4a4b8002292a50fc35b06a2287a3b8c28304f60622046c35b0c4a0c4c3b885688117022c003808c967f014409b870906e3041c26c8124843b0dc400e834683cf0114025840d0439078e0f182ef03cd2cee17a82ed04f62cc60f281668d4b08441fe84e681bf09e424580df0d4a027a597c303060a14a4292837c876f13841db4b2d84fa08540bf81c09657006406c42d7965608c416b813b09fb11ac27e4b2b85b6033409d84fd89fa10a2592c18b031208b411882d5042a0a0c122804e963f125424683488e7f1cfc18947718e361dc2588c05307be0e72585c5550a692c1e1d6838e96070f8c1ce4af9892218da57ac54102d9141e1c3834885c30b84283813a95e310146f883c095db16ac56ec5b315af086471044f189f213c2281c3a906210b7e28182de8c5318a432b4ac38a9e16ba271c4e302492ad626f8124956305bc141816a8363003c0d8816c95430d6c18842b582d60ad40b64a9b88ee035a33fc1a90a9605ac0008188877f19fc0d3852f03110eee1df851b077529de30d8621092218fa539c35306212986508856894af13ec27f842894a712fc21444f1891e13c21b1c3b506c60c02528c2d3055f09f415740918786024404442af84360abc0274a4f886e0c4a51ac14d0296006c51a4a4b92a628f2524ca9f02222a1a51ac00f1469254e0a3814b12a528d60d3804494231a0c3b849e3891a13fc180461d8a9a199430c435586aa18724bac4bf073d23ce1d3838c8c0b36446d383390c0a05ea46ec053073d185e30b8c3a9197124431e48238a8a22da3ccc471084915ee144857a8f1f127414580e68ef31de402d805f107d1de646b805d101902b611280ac8aeb06642b4877902f515ae2ba856a8e8722dc32e4705893a18fa37cc4bf084d07ee26a84db084d00ee01d81fa863b00ec18e452b8076376a278c03b09e111f601d847c860300ec295404f860200ee027803a8dd30e8c1e1839c8dbf1b1437c46818d02056a360c71b0f1d19f6119867c8d0f2c7c189467b87be0e82330c4f705a2198233bc2d10cc519d64c888d901da240a329c65311b116262e180808a4f01ac03487048a3b162446e4515833205e217ec01302d50bae18188228077147401d86c084ef278c07688f2807719d433b864b0e86013c01d8a771cb61e64578403b8cea0a3433d803b0b5a07ac0e78da31b3e1d0c02785270cea00ec33d85ab0a2a019c1f585ad05fa0bac10088cb04ee2cac29f8ad703ae25d2329c0ef1205182e0ed870484ef17142e18b2504ee2cb2291c71b0625013e305804f0dd200ec33d86750a46145417586530b5616b41f184790dbe04ec718868693f737e42cb49eb8ed21652109c017042527960168e5e92af150429e824a925b0f2c2c9451d8a3a1d0e4ab83c3007619ec33a8742919738c44964743919607ac2d6451d8a4e145428e83eb12ad147672d8af11c0e1472395c3090a69147633b86750a3a14543a14027804e0d2233fc00f0cfd1b06182872a8d6f1adc36081309387004419449b9804a0d1a4c6c7590ec1232e33b8675119525de0ca817892a7098c06848cb8c92192c24f828d1c1d208e009800c8f67075471547a78b8614b23c2c3c30d8d1e0e0ca8157149205e23bcce0b0ee51d4e126823304591d0e325864905321312382c6fb07191b7e01d867b0cea0bf4175820107c616aa306c6250c191b5e72583108ca700ec33d867507ba16aa315c5c30dad10862e2842d084100e601c80ac8c531e9438746278e2a0c4a307c60f0c2718043b146118c4a183a2ecce4902ad174e351875f0ad1164e706838c8b23006c0c3458d8e761eca2b2c1d510b514161a885048a17393c19b45058e860cda255c2810c7908860038003015602a4110804a890f146428884990926389222ec01306510b7e16f813a88b3098c0c1438b801e05ba1b6c69b0e6d0d0e3d28d98864710ac282404383e2010a115c9f300c9068e229815d88561092040c081061203ec0ae81618a7637ea0aec16101020d0c6cf8da3039e08ac1468d9f1bfe368c3b48daf0d461e4c296871b02ba068c2a8832317c9068e14686a30f2614b438d8d9f0ed237fc0d18323874e0e3c24f864f0c9a197c32885910852109c229842b0c1a156c18741a381f60c243c0828d0d461e4c0ae829b046208bc13d89f70cea19a41c586251a8a2c440d18300834b130421441618102057418480fb03d60d0c6cf852d0d46368c6ff87690d061c6c6c8875f0f2636bc0b081f1034a003c191854f06da0e9c714831106a22d021b6cb3f17e206641ac8c3702f50c8e38d8781064638a46d98b45086e2cda191cba717ee2ee459f86250332232c0bd80af08a609343c18bca834b367c6ff852d0e3607ac0d2824f0a5e367c6ff8da30ed236bc35187930ebe057407d829b06da2fdc312838b0646127c25883910cba0f0c32585b1051a16d40e6856503a22be2191c6490646109a124c3c3067506966cf8dff0a5a1c6c12780fb06121e046cf8dff1b461da46d786a30f2614b434181eb02ba06945f88bf70c4a09241c5c65f0c1a183c229824d08520d5632382308493387c2d941a581f60c243c0816103e21a8c3c9875f1b3e37fc6d181eb02ba0694629862504920a340e6858d08a6232c0b98610834b0f9c4a941619b3e37fc6d187691b5e14b438d81eb02ba) (ReplayFast.packedGroup 6 0x249a08ac0f5013a051c0a4810b1236193c1e1814d028e14a417d81151c42167c0458a63024e20a40368910824f05340a382f10a3e1974093806d0f760372093c7d1104504561e1814d028e209c08a890f0227022c08941158a3e0bc40a3892b0cba1f540a5888d0b4a02860508915017e2a0a07ac149029a051c402809d0216246c464864f01ea16942d188bb0116230c089c06d14c503d628f82f10cba05240a387cb029622140508513117a23140618a82814317b429a409d814203f404e40a1813a051c0a480a101e622fa050c0f9013b051c0a488c7123202744ef80a105a20b3407a859f136d02860a488c711d6051c48c87eb0a520bec04e89df1c42037413b82ab09a2052c45880a113c2122c13c81a1029a21ac09e811301ea13dc33187b50f6e1d6c47683f5040e276c2d089b6822705344358147123204f42cf859d136e276c10384f507ea1c4206fc4f70ced0376178851f1046197204ec14b118e22c405089e1091609e40d0814911d605344358147123204f4178851f05f608441fe809d04ee197406f80dd054a0aa40898117138e265472f802b0dea256a06fc7eb029622c40a6886b028e246409382cd0592037c4db89cd104600a40158b2d12b5037609483fd04221c4417281150d660372094c21102510276108848b04f20aac04e8129825604a417281c30d66370204ec2ab09a20ff4108848b04f21c4428681270d520274088832a8143068446387eb029622c40a488eb029a21ac0a389190a4a0bdc09e82f10a3e3754050827504d609c44ad89cd138e15e46e689df01ea0ff427b81e90cba18ec2bd82770bf6276426884890cc107a60a588b1029223ac0a38919027a17242f485e313ba09dc26784850c51068646387eb028e24640a482f10a52147c17d86730cda19bc4ef80f504ee38842cc87428143231c6f38dd5041a052c458814911d6053443581471232149417b813d05e2147c17d82e51b32398c35980a10f4a1b844ec8ddb12b600ac2bf89dd1bae197431f82770ab215dc0d089df029e162c0f489949bb7231c6f38dd5041a376a6f3c7eb028e24640a482d1059203d46e689cc9bab052446388eb028e2464178851f054a0aac4e38dd504ed376e0a588b1029223ac0a6886b028e2464292813d05ca366435987a5014227642bd8dd713ba121406080dc81431acc0e184890141375e2e485e104ee134432b420d829a21ac106821112b615e44ef4dd58bc619726e6c52505ee185431e88231875028601683fb01c2044405048c781e2231a343c02b041a1a1c07048c7828e052407b88c69b83027408880dc8af314a417d85791c4136d65558db1875a28da6d7c0af0166321a6becd7d191610bc6914d7d885a10c46404293852608ba283cbff0a0d353e00b8e2c934b0d444d24c3d850a30de24c80e698170a1c2f4863e980338dc278819697ff0d24200834a97fb0e7c1ff83a097db13541de4bdd8ebe1b2a5a4c0031c690abe169816f055e39724f1c3ff03f610a44f18426923f10f448f4041860601025a2c5470ac12d06010808694b307740ab4a4b8cca38ea520c2471cb928ee12680d4946b0134023800f03751cfe216873f084128ae06880d5004a11e2489c01f010d23861a6818d0b05233e294851f0ac20f02460c14d028e28aa45ac525029a14a40a58045009a00441be488b829a051c01083df010d20361a680468d6f064c3ce411d828e052c08e46b18d6e0462343c6b11cc5148e155865682ff08a4068415f815e284a01eca4b05ee05340a3814905e20bec1748a41116a00f440d88c1119e23ec51980bf0d0e244c0af8a3a82eb02bc51b403d946622d40a68149007a02dc406403d946622d45258a4105ee0bc417d82e91116233c0bf8a3d007a2d04291824d140e05d400786d514b228ea0bfc8b5119e28cc5258a4105ee053417882fb05d2052c5a28a07146a013451d868711c205fc5a04b45946622d405b852294b337146f5831301860562467c14d02960634015804d140d22d60a58149111200f400089528d0f030405f8686807b00f4519488b8002000c0a68147169100f65a2888b119e05340a5804d149600545208001028e034c01e88b3086e031452c8247115d00f6292851f0079222e0a581471116000c0a48109116a03bc51b4b45919e05340a5804d140e28f45258015168a000429281470a3e030405f80d308a62f74015896105e611242378a4497bb14940a6851f10e2217c1238450968b00040a3814b1689233e51e8001028e052c51988cf168b093406848cf831a0004001814d028e052c46787fd11162d145a4c1eb00d202145174b459496290417b82f105f60ba45a28a07001e28ec0ba86dd0daa1c6c6f58313018a05625a2c0371c6605d2467c18d14962904000852505ee051c178851f05f60ba40a580c1017e1a1c51d815f13921124069845308de0bcc52245238052292c52082f7029a052417d814b101a222401588cf11c207ac5a0824d02fe06e451e815f02ea28cc47486dd0186148a5a0c14b028e000406848e18292051c460814d101a0004001808511c1292e000800305ee05340a3814905f6052c0098011140e292c40688c1111200ac46780d1037205fc1af88e1968a2382525c011140e0ba417d82f705e2004c51d8b410326292a5a0ca33016e2d025a2c069145d2d0600880130002))) (q (q (ReplayFast.packedGroup 6 0x14dc2f8436f8aa60dba4c9c3f3024d0b1e00882c691db015447647a580aa1e92227c553089d254e011895293231d94099498f832a17624bdc3dd1c6d25d60da800f02d9256e4fa80e092630d440ca82f28be318cc2f8491f8856247a239c55308e51ede1d481d50c5d1e76119879c8d6b1ad43db46238c4629b2245c6330bed087610e83df09162c42495c6330c31249e1f3820c924b13841e049238bf217c414388ca923f08cc2fc491b846e0efa48cc52f08ee187a48ac7330b2924460eb81ca921f2b2c4794747874e241a35fc6bf0e8d241e38d8dd91601240e0e581eb0b5d11ce23983e5069523b6261839e91d712d432c48dd83ba23661d881110e720c522f6c5ed0c9523263a5831485770aec32544638b8e02021b7c46306de0d22463c2d9040123166bc85371aed0db61d68db906da0e3a460c2810c7d22fe1e587970d75170652587050b7a170245ec8bf0a7622f245fccd10a6e334a45ec53f1a1122ee332864a91631a6436848ab98f214dc63d48a5996e14dc65a48a18a7e14f4664488d83b60732445c88b1a7215046b7488b8a7e14f468f4885910a34e429d8d84910b14fc29b8d3690fb32f429f8c8690d7301c29f8bde8e731ce40324849909235bc29c8d84909314dc29e8d6c907b0ec40ee806490530e8c03248278cca193a3f5c19514b11f56669854119d91f4e0ed8db68f771eec3b047d1843e3882371c42f085a2f0a0cfc79b033e1b8c3c447cb876219aa3ddcdc50cd5143621b82370a191e9626183a08a170d4c285479d8ca21aca285c50b14e51dfe1a88b808eb7011c56c8044895b129c1d384ad14111d3e1a98a4e8e9727ac38c4743832a06745c4470f842e013a382c52f0cca2b7452546c18d82176a381c2870c7d1bd638a81328dc3123422846cf8d221b42359c15b0b2e1da436646b1815e307230bc52f0c2d1abe1338e3e8d5300ac42f46878a5e117c58f84248cff0d4c3bf467785aa062a339c50f0a221142338c51b0a421142330c6650c9118de212842909a61142318ca5707d5185e332861a8c0b0f741d08c01073917a6131822c8ae715cc30f45dd84ca08b22d0c28d045d167e1a98312890b02c4608443b890a10ec632459d892e18da284c509077d155e2ab8c42890b10b4242458f88c210922c5c3510626393c72b457f86a6394a2bdc4bf0af325d44f183a08abb134c180455b8c4618722abc0b11825113e23b80250691113622785190899148e3b283128a1b1d8c35387350eda37f42ee858f02b5105e20b8de88a131db436744e7874e1cd2256ce030e31122e27883a0890b10dc60d445d8ed21c6221dc42d085e307a12cc25904590456242811481bb051406e431d8a920c72157c53f055d0d8e1b0836287eb170c28443bf8b862b7a105c48904150cae338832a86ef09f459d41bf89a2148a0dec1bf05ea06f21b4c377123d0b9600d83be859b14ec33f427983b6072a13bc54f06d109ae24b8c0a823b009408e421d80a6222a106c5490439009e2ab802684130a2c38241e98922185a0e1c40f015906862a0845c830318142b4413386b60c4a095c231055a092a094c2670459049e10484e6822b0304070843b1c321aba07ac1470296000406940db83aa1ea2050c14d028e248c43e8069137902761f183a0812b0a943584083888a109a01fc03f013a051c0a4810b029a0bc4294851f05f628dc0f281db01060ef46da88408107051c0a4810b013a00fc17d82f103ca28dc0ed814d107a2124403829f0992028427582c307121c0c256403f813a051c0a4810b014205340a580831b622aac06d8003000e014c04a8a3714c6284c0ed83b100d201ac0238aa303960d3401f86e70c622a9a06dc3a3073d02560298a370126298a041c1470292042c04e81270a52147c04a83bd05e20bec0f28307012a051c0a4810b013a0284294851f05f60ba451b83c1022a020c09980f514c601a4049806b12f6284c4c980db040103d60e686e71b22052c450830700a603d44bd8129142600ac0bc812b126104ce0a588a100220c6c509802d131d045651b814b1156045407a81cb0dce364409980110636284c01689988267014c4c2814b11560c1c0948a13005605e449d812b953e0604006412980a60f8c4604115860e0bec1748a6300d2024c0358985142626a4100801101b70e541c14097817a056a041c0a109d60b0c1c481470292042c04e809714c604cc361874b01b603d404181ca81eb05340a381eb07c6022a06dc4c70959025e050806903961b94393891b0b2d025604e81470292042c0508a05027a0bc417d814b146e079446c88a5133e264426484eb05860a7c07a8aab11ba12b4531874f0e96025404b86bf11da1c3c06d811881eb149c09986c3155a02dc08c40dd84ea1a1a050c09d028e052408580f50142193c3268115060e147c178865d01ba049c292866505ee18f4183814d028e0bc417d81290f0215442d285a3153e022c53181e503e22402094cab705ee05340a382f105f62a640f08817120e156c2ae88f9037628dc2a8805b02021e745514115828e0524085809d024e36d408a412783b628da08ac14705e214a428f82fb077a0794481411383d605340a383c302250286327811501ea02740a3814902160bc428f814b1236049c44687d5124a24ac2d180a10cb9049e0a3852905f638842ce87d301ba) (ReplayFast.packedGroup 6 0x13162a6899487330bdc1788956872f151c29c88cf06510be618381a90a9a0be429a4393829a051c43389b100d2245a17cc2f705e204bc29d824a80bf215402f40cf816202cc541405f8296149428b814714560bec1748953040201f4183814d029220145358a3d05f20e4c1cc800d1bee033c50d80931026211c02f887885f30c1c4a9814d028e18b41cb800d1bee033c50d84c501260be443d48058296149428b814714560bec1748953040201f4183880f155a00341cb8399100a29e40598a62900b18b452680b3146d18b60a6814702922014316881f12fe0164471481f80d201b4490480f85f60ba44a98201004a00640678423829a108c5388a2f1416203c0ed8846901f052c0ed88a9005a00ac17944c5829a0524473885900b2260a211c14d028e05240f888e7121621644c1806b00b21b1c52242e381662afa03ec9530a2e051c0a4851f10aa01f42628e391c7e014412682e3084618c657980b1150d108e17d82e90402108c50f849f15ce1b746ec838f07220f0c40285a781622932211c49f14be28cc57386dd1bb20e3c1c883c310090b8e59180b1151501f64a981470296047403e8b1515de0b8c00f80d301a2114c126878500a22c6a171c14712a601f4577814b14ea07c417180d1049a2b9c36c8da304f2291a171c855023a01f4294863105f60ba44a9820115de29d40f882e30846114c58a849f029a05240a580191442291c6da80930ff22024060885685c729d40a385290296034c00c8a21148e2fb445c407d823a01f4522807d101e007c08e8309093e05340a382e306be021c00681eb0786169c1c88e0f0a6a1cdc1468685045e072c0b281d5159d0b8e08e807d101e0144544407d80fa051c0a5880f003e034412680d30846114c08e849f029a1e140018a2d05c6367404542e38a52147c0f5817d0dba1b643418da306720d341718279140d1e1600f814d028e0d7c3c2808680fb254c51e8953101e007c184849f153e01f440f891280fb07ac1e1807d0b4e0e44707800d0a6a1cdc1468685045e072c0b281d5158d2a7e4a98147003e0534042881f80a235e4543480f823a051c42a8953093e05340a4852905f60ba40a58631040235145c08c0115d62a7c1e588bf08a6034c00c8a1b147a024c40780eb103d300608e849f03e230046e0838f100a29126e0c7310e6e36446dcc6850799300624f83cb072228ec3984b819a8a239246dcc01152d235646a88870186236a436c14d02962e0201ec03d0ef305340a4877911de21b402c89969b6b22fc5454db18642109a6c6c54b0ac12c361ac8af6946b0bdc0a682fb0296006451a4b0594160d6453d4a2d829a052c0228047031a0d3417948df945a11c4511451d8a3a237a521c14702963632305c3ad03e2182a461ca0d0162288a45cc14d028e2014049862c900b05340a388c31172201402f881700de20e2402c14d028e0524404806f100922e60a3814900ba01ac02d88b89187210c02d88c2908705340a4884300be203a503c2f705e20bec1748a07148a0d4c521481b80a204220d4cb0d10362c120c2c1a90a9606126ccc5250a2e051c0a580d3025211e26c6c26701a135e60578a9e9aef18942ba4a89951202bc5534b0d90362c341ac8a1c901b0bdc0a682fb029606340e0880d05e5351614c84c1007d31665778aff0b122bea605c9b51803364c573478583d61e1251dc1470296369c6c8833b02fa114c51d48e594c602bc52f48c3828e0524472806911852e0600c80469683374c3734b1b951602bc55548ad829a051c1f38b4090ab0bc417d81e48beb05340a588ad10aa00ac4a140a1829a051c2fa80a08b4316840e64a9983e21e0a542ca99015e2a12369ce2b086e1b4a45ac2f705f6153c2a281bb1169244e0a68147122528a60ce8199158d1ffe01887fe944b297c50fc0b114f1161e0a681470b0d180e29282f70c7e05340a38a0b144a28b451486250c0502661838098921307c40bc481b943e28941a98b1a8b0f24242c3885100de206a2c3c14d028e161a0f0c2f105f6078259dc30516251d6e0a6814b00321d6a54dc025153525d629d8974965b06d42c14099802e0262595c4db08952c9611f822c960314e42c14af5848e14fc2fb4adf86a2394a56ec3a91b91085632e84b118b106260c482150315124e249849908491c0e248870295b3123c6c649d58a762752565c48d09ba0c0216dc2db01ad2ade00c80d0955b0c1c72a4aa386620f42536c2170b611c3e1e3865685b30b6438743c7878e1e8a4eec4e50249103e20789dc855f091c157410b819a042a221c443084d296629980091649245648a81ca94a308b4117816d14a205ba52bc02301a11b8637084269413004c57a4259847e0962502c2470a7e05a24f5c2670c41278e3cc847104ce04a45958431987a0352105c0c104150c9e1938d411a8a10c4647432793c60c9c64a49e3886e10bc6ad49e184ae0a1406849df8b6616c42a28e2088b3008c22c49dd844a02aa4edc001048e08b4157c2af045d276621280010a7a13c24e6c2d90432013a4e3c02508ca039c06849bd8c3a2c3c55d82810a7218fa4dbc4d3091a13e418044f189e238724d4c3a9071d13c619684f1084d267e27d8300933301545e3407f80fe043a08ac4cf02290c76012831c932b0c1c29a421d80a608723eac8a10fa918362e1860c8be3)) (q (ReplayFast.packedGroup 6 0xcf44368003021218c43058aab15162c245918ad5085e237201ec95300d2017c42a8033007e0a34292814d028e14a40a5803d00322adc007886d008a06d4069824d15b22cbc0c6837d001a290c114811d02de14fc05080670532015a050c14d028e289404581eb18b236b40bb407d9b46073a01ec05f00d2215401985250a2e051c0a485290a3e0bec174807d021200f4197837f0142007c10083eb07720354503862d11c903563bc8587145d02860348525028e0524019807d021200f419788550a2e0bdc28f82fb0296034c52184790612109c228853f140a37ec0e0407d90aa00cc01f82f7028e0bec0a58003000e0344114816f02ce14ec0e0403d80d2017c42a80330a4a0bdc294851f05f601f409480d5070e07040b38a0502d2000c00084510a5e3694213803d014236641a383c3115a316451288c30c162c9c1ad8b0881ab215429d816f000a37ea050ca4d148e118c52e407d806600fc174805f00d2149428b82f7028e14a428f82fb029608a412380d501a2271c228801f07d62c545388aa7084e080405084a7163101a618185411bf601a2039c3cb03e22a5c51d86e680d32154009854102de05ac019803f028e052c0bf82f705f6008c6fa405f80660bdc17882fb12a601a4003800100320e7c07a81c100be01cc2a08dc280bf01a4003800100660ba41cf81e10a4a0094294801900be0e8428b80f5070a0bec4a982010a3e0f0403e852f0a9a168c70e86491c8617bc222822d08f209340988a6b14fe29e4538845b084504c6019803f028e05240348007021214a401283a100fa168c324851f00020e7c1e08525003203d41c2852f1c3a390c2f7822d049a254c146817280fb0bec294830700be01a40038033007e0ba40a3814902120e7c28b80f51c42147c1e085250032254c100828d029614d42d6831f0cca109c515824d035101a64a9805f060e00cc01f85250a2e051c28f814b1486034c068824d045201f4001805500d20e6c098813d03be15142b088b708a2109c1ee847883bf00fc14681a982e629ac5348a7b145e07544c7417385f60bc40ef82f7037205340b98a1b158e2bdc51e81d71452024c4154173820e02d40bd86d91b462a5a0afc941105a00b4448413d85ee0bc417d816103822cc2098c03300fa0154034839b0786051c0a580d10006093406984531486254c18385250a2e0534294886d008a0d3419e856b08f20df421384451512203419b8aff15ee2bec067c7250c0218aa034c033028e052c0698a4312a6149428b852901ea01a451a80cf08f20df418b8426819f0534294851f02960b1c1e040698066290c0a5814701a600fc068807d04520ba4178805501ea0e5417d805f12a608041c485250a2e0bdc28f80cf069a07040cb8479035210442138a09088a19740988069160a29c2034c069014104c65758b0d143501a60a3813d020e02d409880690cde131c27483f109521d343a4873b0d560d5c1e74131928e25ac03788fe820f057c5064069829a051c2fa883300d223f2067c07d072a00cc01f82e9028e052c068822914860bec02f89530402033c07ac545119d033e0a3814b01a2034c01f852505ee18f406785290a3e0bec1e089df0a7a190c2f940cf85ee0bec0e0824d08a6149429480f51412388456183850b0e180c0678a6a81eb149428b85290a3e11441c38427032e11e203ec033028e052c0698a43060e149428b800d073e0e841ee847900fa109a067c14d028e02d41798831128223ec0348a70816b064c0cc8ae280fb0c84039c5290a3e0f0202fc14d028e017a019c14d028e01f4019805f803e014c1f18086806701f425f8953028e052c019845301aa034c133802500be2bcc57f845b15d5017e0a581470066114c069801901aa09344a9807d00be130c0a5814708a6034c01280d504ce0b8c22d80b3154d017e17d82e9040229e451181f115ce1b646d184c3016a073a019c2fb05d2254c100807d0a4a145c17b814d02920bc428f814b0066000407a8a4308f201cc163800f0892077c318805f14f21c045478adb03e207544c0889d0182234a039c95300fa18c40398a230166130c5094073828e00cc00182fb05d2254c100807d029201cc1468107019e02d2076c09303aa20e205ac2f7029a051c0a482f105f60ba453c8701094a07c4049880901da2062039c14702960bdc0a6814905e20bec174805f14f21c040f880930ff2202440c884f0c8e217405b80eb016a13dc16886c30261017e26180ce8067254c318814b0a4a145c0a3805f049a28ac55b80d501a2001c2fd803311be051c0a480b31c72284a019c95300fa052c2928517028e017c1268a2b156e035423b812905f60ba41008a25029a14a40198a4503e2024c039839910a101ce0a682fb05d208040a587f905ee0d3417c8031072e0704416403392a601f40a585250a2e051c02f824d1456034417d82e90402001c512803306760f0c4024033849a052c2928517028e28ac17d82e912a608042fd814d0e52382c0398093006607c40bc80310ff101ce52680b1146500ce391869f0e3e1a3c0a68149012600cc01a827502e601c4039880909ea0b2407581310dbe094a02fc95300fa051c0a5805f04ce04a454d8ab707262892402c52905f615341ce85af119e38821c9c5250a520e4c1ccc37f168a0e121c9c2fb05d208041c982f90732) (ReplayFast.packedGroup 6 0x44236804908120e0c03c80aa8adb170c07d43d18a9a0f422b5c3b103b6165a2aec3cb066d042608781090562138a295c3b114e50fbe2e186250ba50ebe1ac89ff01261b3c01a432b86a21b7436a86830d221c6c3aa8337067200dc335856907de13b41d7832a8a530ec43dd452788e2294a1d2c52706a20e92293cae519e914961d887348a3f0d344f645178762077435945138852109424f842b1b9513c6254852c89cb0f2c41244c997ba15a2211c71b0845131e724815889531a0c38d833902bb114c0ae831282ab18bc0e6849f02aa1baa252c52f1b2e1d841e18dc513de26e224cc3a70f7511fe341871b066e1ba4188447d8da219446ec8dab0c9911e64c685da826304c4214444986a21fcc33544239bb2093a1ffc3510fe61f2a1fdc2290bd90fce11685e70c2d041608282d713c50f5e00c8aac87a319942d642c587e60b121e7c3f313261dd41e842dd852e0b7432740ab842e02aa11cc48f028d016e02d80bf166d027e3528239013d09fe13f8be2877315dc4aa43a1844a29b21cec56d1c410e661cc889f018226221ccc0c5017e229a1cbc1d703b62f1a1cacb491c8d0e4e26d8405028d0e162768aa2813f0ff404f437f83ae17aa174c27105d10d9e1ff891c86c7030c1fd827113c90d860c581890ee208c4156c2ad05aa013a1afc43d028d0d5e2e38da91cad0d260be8d93039505fe222817e867f19b423f814305a21c2a19ec401028d0c8663f819919110c760ca8b8306a22e12180c19516ad0bf65be877f16f50bee24a8dbe85f30f5c0a342db880e15f209dc2db02750bde0ed8bb485e335f468f8d39086e321a08dc11b02310ba606180e0813f084404f40f580162c4a06cc0d301b2126407a410593c611c43b5810508510af6215845315bd048e27282bd02450b8e1ff837306510b662228200859317143c34201840210920bcce0902f10b1e200840b14950abe25a8146811b066404640338066294213fc033055d096e01989da84a700cc52c4201806613c20f0c03305b1077e0198aca835300cc4e6417f806627620bbc0330af105d601989b682e700cc2bd416b806618120a9c03306c500ee019803a829b00cc18e414b806614aa0a4c03308f9051e0198300809f00cc027413d93ee08ba098c0330a5e0d2c27d8bff084a1a1c2ae411d8bca125c104863f04b6035a089c3b30262000c1ce40ed8066044c098841501da001c08e413186c20ecc1ce8329000e15c208ec9b70741044e00183210739041e71f8299049a23dc327409d80a6027207ac27f01cd03ae019801106ce11bc1a283490a5e03ac70e810303f60ffc21e899e81db152450a40eb8a5e0cfc19440d58a820bf2068c011013102d60ee89fe8143001c0234095801e2752042c49f135101ce0298b0280df07543894069851a1a02030c0eb00c1017e05f88b2807f064c0ac403d80023872019c953007a28f45198033148a04742d34033807a017c5238033007e0a340398a2f010a05d201ec03d0066149428b814d028e147c0a58069003e034c4a98a4300de0254489835f0b5222d4456864908f20c242138df70a26181a04ac06912a601bc0a5801f007a0bdc0a682fb0006002c43680450ad606ea042c1470292206a037c147029601a400f80d1049a00cc01f828d010a07ac0378d95143501be04281eb0296051c02f8069003e034c229803d006600fc146806f158e290c0ea81cf0dce1b946d38deb13fe2bdc04a8913115a0f0c19d8aea812b002c4118c5880df0bec04281eb007a0bdc0dc8147029601a400f80d1049a00cc01f828d00de014454281d503262d040e3406f828e052c02f8069003e034412680d308a600f442a80330292042448988ad0f0a0f0c56781d5032601ba042c14700be01a400f803d10aa00cc0a6808500a205340a3808b07860bec17b81b9150a07540378107029a05240a581931492201c015888680df00fc146814d028e052449d88f9119a20ac02d80ef16662aaa034c03d10aa00cc01f828d05ee051c0a482fb05d2052c06a8069141629a44a981d5040206e453581cd03261b9449d88f9119a223c4978deb09d603e426481ef016e02540a9406985f600f417b80d512a606e41748201014201a402f8855006600fc146814d029601bc5638a1900e607c40498acf105a1fe401880b506ca2142037c14d028e05240ea81cd0dd61b9434c8deb00de286c0f888391202234c02d852680df075428b814d028e14a40a5809301da2a4c4ff88170fee20ac03781f10746210c57b803107d60d943bc40d580d200f417b814d05f6052c00c801110da01141bd895303750286034803d00be21540a682fb05d229d456a895303aa080457781f101da1e0c5108b2700220dec4364069807a017c42a8033007e0a340a685290a3e0bec17483b912a6080403480a10c5a0f0c08980d515de288407a8ad481ab0ea406a4113829a2ba450e8ac901eb07c407640d5829a03545638a1903e2024c42940d583aa2cca050c2fb05ee06e428f8529077221545058a6914d629d453781d503260ea449a406985f60ba44a982010a3e14a402f83b9007a2154019803f051a05340a3814900d229a453a8a6f03aa1edc1d4875b108225fc3298b330006042408940698296051c02f801901a600cc17d82e912a6080428f8529077200f442a8517029218b41e183eb023a))))) (q (q (q (ReplayFast.packedGroup 6 0x814150865704de0d0a054c40d015106ee0ee826c835310241de40c383ae030a0cfc66514ed04d627b8134830f123c206814681c3021c1f480e082d310b456f415f816232320a8c1d705ed046e0df84d1023505160a5842881c30f640a3403b85aa00ea018c0e100620c820a1c4cd08e904ee39b86850e5e37ac552412384ce1dac2388647024504962ee82650aaa0d82091c22d085210941aa86210a8e09aa08ac3050aa614d207fc241048a013a06ec4c11c7a1e8414c81d2818b12fc1cd40c383b62e8a060c053004205aa05fc55f033d02b6010819681431c746fe87171b22017e0bd805d8ea6056202dc1f11b7a26d202cc003009b14f416c40318326067464b402d80060282015c0b318f1009e01385330a62002402c87d100ba0acc0158289044606ec02782d30ced00ae01380050186126c24e8009009602b4061849d0936009c00480050096016424b851900ba0acc1838303076e14c43e8816f00be2a5402d802b045a00b431a81d8805b00242998281035218e40c385c900621f5c3de87c50f9a09c4016811480630c0c182804d00620c745c74031805e00c43dc405f800a0024024853102de0c0c1828a9500b600ac05f80c1061a0bf401787c08057001400480490a6205bc3f287df0fb21efc02f802b0f8d030e02c8e2105ea04a431e40c1817e03040a887e9061a1f9a060c7e3061a1f8205fc7dd061a1f6a02ec059045d016e004800500961f3c3f787c90fe21fa43ee87c30062016a02cc027050e178c145863f0922016430a86430461016629989ea804f0e740138e20809b013417e835b06a634aa026cb7b1a420664687402780ba0ee4507854d07160a2c0e0852f04060bbc17a821f04320894465863d0c7205a4026847b004e166406089dd0b9201642ef80bf0d5222ba05fc26f017e228c3fe888902a203142678678817f09bc01580c310ea214441f866d059e0a8c0a88e1080b3172402c87fd10be02fc41f405981ba017c4e488af11d209d415480590479017e0a88b5500be23c4061888880bf031402f40dd9146261c4cd897d0732235c33682cf054a0372070cb6106022d52060c05d0a9a0704145838b07720bd44658a0f0a5e087c0b48225009a18f428c851108f618e42e480c104320bbc07f812501c103fe29783251c3a000c00083bd0b361e9404480d38276034a070c02f043e14bc2a7855105fa0c745b081d7073103062cc821f044a009c10c82ef0406050c13a8031024602fc4328861109a218c27782cf01c203044ee880a81c303fc0704123908a20ec41c884710960ba427782cf01ff1ab43d68662817f09d41518151028a215c4ad80bf1022048c0e288690c8603fc4408821067e21fa0a2c0c313ea0ba20a1c2250432087c10188010ff61fdc3fc826f0546166440184ef0995009e0a281430ff61fdc3fe815115c2285c1ac8199159a009c562405d8772283c2a6838b051607041fb8e2105ea0894465805d028a050c3fa405d844a086410f8203090213b4105815f127222644a7805d1069082e10182ef043e086411284ed06c624e444c8969129e09c4271820a86c7089410c821f0406057e29781690b32166c2a7848902be24fc4a5895106c620ba0afc385091212040af893d125e20ac167802d0cc61ad417443858912225444d88910fea0d8e1f8806d059e0e142c6866282bf0a8c026848104e2030c0af896d106e0cc4016836303ba2df20afc489009a13cc167815f12860cc45ad44f38cda1742276c897128a253449b896f04e20a8c2cc859b12e21224265c66d0ecd122627684ef12d912062408489112d0ee62a6867b07710fde2a6828b0382224c4a4814304e20fdc4ae890d15ae080c10f89410b32166c499896712be0a8c33682cf11ea1eb4279866287ef15341c589610516132c1fb8e20871717842ce428b850e178c31c41c1893a0a2c31e41bb851207041c581ba87ef080c17a821f0432089411188cb0c7a0ee44a0893312c611ec24e89491062224c13882a3028a0fdc329859912cd194e33682cf09de1c4202ec05d06c5177e2ef87ff10e1177e017802b1165082e44c8963106a082c468439d873a0bbc17a85df0c7e146432e45df8ca6177c587439d8ca60e74587467980b219e2329c6530a6919ee17a8e208ca7177c1ce82f50c71179615b84e2899306742648a9087330e642f246318046098c305462f828e052c717462d8766051a30fc351149d0fce1f98b0e8a0f11bc2834617832a131a1a5c49704d612ac1164175873605d41a5460b86c208b2089c3d302250ab65f184ab15e9062e25f8102831306240c587710559181e02981728c0b11bc01280d981b21092301c4670beb11040a345ed8b8617ae4c683be8bcb17dc3c788d48bb7100420680868ba714bc30f85e7045905761a8815d1551141e0128b1f029a141a075c01d01d516b606b8c3d045916a629e8445064a36c470e44df88c2039406b4395872a137c158c3950e120ac409243e580aa05ca17cc3e505f10ad615a81e48b4f292c2d98219118d1646116822f051a093446d458786a2395a2becc55189a118c627457b9a0e34142c48cfa8af3095459241ab8a42385a03cc1ab00f115de029867a8ae310a4212834b17fe13ec2698b1f028d11d632b874508710f6e24d863a8707151c49540ab88ea0f6c1a240798a96164400d830306f6) (q (ReplayFast.packedGroup 6 0xb1e0ee8bbc858b12342fa411388be119c13b811308be0f4c3018111084d044e089811107350b0e0ed81d717bd086e10d89ba855f075c02d421d850e275a055cb11043a02aa14ec375028d0a0613b8441018a0cf41944277876a18b2115c4f909fe0e6a10bc6bf023100e67238051011e021c10b8038843f2c4426a8576815700941ef80ab07660d14232814684231cdc16c420d83e20d2457388db0dda0a7436e82c31bb20e442758b16839f382c6dc4187876210520bacbdf030e076c0ba418787622f7a0bac74b062105ae28a89e7058904863b28aa0822312dc140409f815e328204dcca1015e33a204bcb71015e2d7a015c025005501ae2e385c3197900f62e28cc480570f743d2854f060e0d1c4bd834d00561e0401e809b00d6054404f86eb0e360c441d88bbf01662eca035c06b085e0c1c3c085350b920d343d2811103ae027c3728deb012d04464358ccf0762076c088848080d70c1c3c0834d0f4a0c4c38c8da300d6027e080848f039a072c14681eb0b5e102c475816a81370f7437c809f018901ae0578396807b0f742a78347060e00ac41185350b821e04080897b091e1e9401e836b02d612d4221865907360a341d1806b043e073434280b1194e171c353406b97e633a465081db022208ac0e6403d87ba153c1a383070056208c3c081e3020225ec24787a501820e1c578851b081603141cd81210b5e026c323864105be02a45f98ce91942076c088851d0ce900ae06083dd0f4a25ec015803d02ea1be42a78347091e09dc0b584b507360e8c270806b167502a6059807d816231c2035c20d0a9e0d1c0548559069a0cbc2b7853b0c9219342d781e305c20a340f5807d0622073c10f806b0dd61b9417886991bd61c9c0ad85970baa2fdc6298a93172101ae10f806b122a0844422407d80fa1c620b5c147078213e41cd402b87ba153c1a3897b091e2cec015811306322bb41cd8667055d00ae1ee854f068e25ec247802b0df22ca4062402b87ba153c1a38b3b086217040a7897b08a61e940b5854f068e0d341c981870b8e0c3c249839901620c4423d8717058e00aa1ccc3990222122c23d439999d612243ea430f87321b8c18780b10e2e2f0c1638bc08927171c2a78347069a02c423d81db0902122e6518489858e1a8a240c739062111ee7228ca487270e4c0598475816231f21c9cc091ae232fc68383931b11061e0c3847519d232846b78d6d0222076c163869500c911d618887170e321a5c23a887d0fa6341223ac2c71976340c1c9c43703b62362163c7930ebe189430685630cbe16d404d4187980e2fcc5df85c3086e1cd20b5c54f07ba0d1c4bd848f08a60d343d280c107460e6c24f84bd096a061c090814708160dac163809b15f2197c23a816b0726301c60485c308f50e4e1c98bf90e7e30321c9c5c708f60e4a23ac3b108ea0ec42408ca7015e33ba240c5c7090211ec0598cec890302cc675447b8c26183223acb8d1ade33a46b88c4f1ada3284088862501262052218c543167510565908278862f10b43c58420858b06642b3406b920a21144d589a709ea01ac162409f8a9e0d1c18b809e880b072c10fc1db03ae2f6a04fc54f068e101404f417587ba153c01e827702ea027e26d83c0807b0f741b28539013e00f420a40ed9c46079410f85ae813f0f7407640638dd61b9434c872700c6027c2ca440d86a211fa0fbc1d7074e1acc20682330efa08bc34281f6840b08143ce85f0881b0e9c2cb4401862a393438c82331b4616820aac3f7046608bc146815487ef056c72686d1085637646d5842682830504268862887c3387459583288773116c35d43b797a20e760578bbe836f09f40db40cf819e2aa202ec05d10ed0e660598bca872702c45e1405f8ec21a9c6f58e0b00bd08261338208871709141c2c86f16390dbe0ce835914c22c721b3c2150c910d8e12685d886c3124c31b42099536082448c43438856394a19fc19506a2028418942b9832a0bdc050872902b9095607f825484f70b9c177829504f5085610a82b915710c864138661052a085218ec003021b0a643d088ed09861794086430d95a2020c2298301893e22fa0b5c02512f611bc0b58c0500aa02cc5e942fd83ae216a136c5311a9d088e111863680e3075439e406183aa024c13681f10d961b4434e869900c201c217bce0b1bfa017a174c12109b2110a171c5310a5e04a4133823c85b31c7412742838a5e182a073c28501cd09f613e828304590b566f98ae685a72f240288ba485a314f429c87050a4208d2167c6250b86183a11ec66515762c3c11e861a85530eb43e94255957208b412a804e84f708c4326822f057209ec02741b7836e013a152c3e1028d0a8e1f387048517349429f8d72851302b41f385c0850312bc0a342758be617e424b84aa83030d640cc875f030109ce0c984c684e316ec1394245833a056211ec5e70e0508d618189bc83a7074c11642258b86272a08dc2ab023504d616881348447006426f40ab804a02aa110c4d506cd086629c82e28417100456c42058a6e122a056c3e70159080e24a839283b300741b741d38032007c21282d70861035e011826301ad011e04c8307001a088402341c583ae1b44375815702b607340e5826f040a08d4160870683830e9c0eb8dc91b66128438c871d1b461da46fe81cd0396165c0ab815b0582) (ReplayFast.packedGroup 6 0x33ec067800f04fe33fc06b8cfd001a012c2a082f8809733ec006801b019e035c67e800f04fe109421484d3085601ec6788ce7030a114417d830f031a012a06bc01b19f6033c00681b5001e09fc212801901ae11b41bd83f905960b8206bc4290312012a067ccfb001a048c0068cfb0852109400d8d0101ce33f40958cff019e336c2bc8c3701ad033e03d8cf116de0d640678d76825714fc1238be3045e191413a40e783d2151467d801b00f633c45b78d010a7631d466d838719fe170c0718ce700260da4067800d006608fc31d86a71c1605ec0c68b0106e60512071c7150e9d006e67d800d0246060c6808ccd001a006c0738b6f01ae098c2f480e30255039e00d8cff19f60034212842b18ea08dc0f48cfd0a12091200dccfb001a109421f80e704c6006c2a8860a81cf003406b80e70bd1060e6668cdb030633fc63a82371a0233fc2e180db179d062617d863680970064184804b090e18da0c2c00d19f60934111418399f60034212842b00f633c45688ce7070e0cfc67e40cf801a33ec12681d30b5a109203bc36f0c460e2a006c07704c6003203cc25117ba0562006c07708a601ec6788cfb045a08c4119800d0af22f8c67f8c7500f233f40678ce70a82004c100842b024a2dbc58e871f0eb20efc1af4125834e006c172803b0305033e03d8cf108a60d443f9861e80f3061401d82cc801b33ec1168233046201dc229807b19e233340678ce7024a062467d822d00f2152c29c8b6f0c1600040068200824b08c40bf853d088a04946c681a0819f3334116823300ee114c03d8cf1019e33fc10e8cfd07162dbc00d81251a02170c4d2421d80ee07a62a58630819f08b4119823100ee114c03d8cf1019e062667e838b16de006c2a881888343109c3228922819f01dc2a5835480ef01dc0d08cfd19b6114c67d835f19f601ec67881e9199a087413f8cff019e18ac67387910a821d641008033085608cc1df421d801e004c5b78ce706b616da0f4ccfb00f633c40ca893110ee0bcc67386db06b218045b7862b0022013467f407799f60d7c0d08cfd19f6336c126807717c633fc03d8cf108a608b40f48ce70a82004c177820080ef33ec1af8453034233f41268cfb19b601ec678822d03d2339c6668195043a33fc3d583090c4a0dbc5b780111bee0064125827d050a2784022807705ad087667d822d046601ec678853d088a08040088159070a2dba0f4c23315521c7c6f58dc51bde33345f18cff0c3e31d20d0ccdb0726339c2a28cfb08e233ec29c807b19e20e1c0d081e9199a004c0198cff08a6340410e83d283d314e463a8cff046e09cc2638b6f031a066c236837b0b022c0420381e9058a08b4234821c834333ec238824d19f608b43d583871a020874235854519f614e4229839900260804162837305b606821ccccff00f633c4125827d0f4e147c580439399b60e4c2a2839f0a760e1c67f845300f633c41cc81e918ea0ed438b874f149e2dbc1a68b2c876b369c1da43d38b861e9c3518683076b364419c88e102f50e7e126854507330e1c67f8cfb045a31d421b807b19e211c429d8453043a394c1a683530b0606d45b7439399f60d7c666838719fe170c2868c74870f15141aa435f88e234021aaccfb068f14dc39542f98026109401982ef885608cc2f642a38a9e008a0dcc9910d7901ee2a7807a80bf065402f407b99f6008e23780250ae100360dc8029187a33ec184802308b2098c52b800d00f60b5a0dcc02904fa092c17787ab04c606e2129c26317c5076629b8bae826304c4666802b1996094c15181d884a7172445e8131199a00ac66588a10a5222840988ccd0056332c2e488bd06a2266423f852c826304c41298cca854712fc2e488bd114209ae21482bd084d094e2e488bd11420e9c5e387cb0e2e1c646d38dff071e127c129842908a62aa2129c8a10b9222f424c81d9999e171c66a853705c504c62e488bd0a6e0d1c1358b67003a04c466785c719aa11cc0ec82f90a36094c1518c2284a70d1c0988ccf0b8e33542e488bd04d62d9c29882530cca0fcc66383fb0b2104c62e488bd068e09ac5b3801d02621a1c23382f9069712c422142f9803a051c17c836b032d0d1e0158ccd178e22841d884a482d70f0c0b5429d86f20a72180c39708250a0e2298283000e005c0b9842718460c046664283999200441818427001a127c25f8059199a08545e383ad0d1a37a414688bb0631048e091842884cb114c5684253803609941298283161509ae135833d9406333a135c13308e204cc2ac8429084a04a4133826b06a90bc62a686650c3a125c1784133863233542e38ccf0266332c19e8cc906b60d1c014854f0a0d0d1e21386f9093e3784666433d88de2b42099c5c7199e17ec18c855906b20cf438f8dc50e4e0d1c09988a1199201642228173124633343288979178d04ce099831108561be41d38ccc868f1094568842b0266332219ec359065e00a42e38ccf0bf60c642ac8b1d08a618242fe842515a215d41a58381198e098c4e843298e52382c38f875503321af42ff8568863333542e18cd2831306241164313873e2ff4492430f82f60d44291423989f208e209ac7b50d8a04d2178c61911821882152c39b07aa0a92115c50f0a22112a088c4410222051c115842885c3136c1af42df8022273a06ac1d101aa0b0a16cc0190095))) (q (q (ReplayFast.packedGroup 6 0x2c4401080ab02a60d12077c2cb0a9e03ba0bbc0af197503be1b484bf02060b2c25f8427085605dc001860701d20b5c1c3804d05d203bc5d48c4b11ba305a077c1f101de169432485ef0b210e1e1c3837f86fe12fc2148427091a05dc001852f0502199c7214387897e10a4213848d08a20dfe25f842703f6137406285a30c9103be0f1837f11a62614077890085970b2c0158369815e32aa165c307059622dc2b0802b0df210ac303837f06d22ea4625836f876210021b4c37f06c712fc0e3433d8b8614920e3c1f1042a193414681c70dce1b946c88deb15ce1d4c0ad425584aa25da165c2cb06790abe0ca82ae863f0c7c22082a486ab075454c433d80560b860578cac80bf06541ac838b0ea60bca011c07706aa008c02f833d05c10d7e2a6855119c50cf6058854d06bd0b8666782e106790d7e2e38c7c867b154466e41338aa2337a02fc2630046017c6cf87611b4637ac03885511791017e03b835504c6017c099426380ee0cf2099ca9d1a05036e2a8854f19b101de091836f02660d54011800d06be0d8c03b836901b60e1413182f681b70e1c3b08d9f0eb2368c06d839303aa1d721c9c52f16720044100842b17ae2ecc48d8bd481b7335c2f4823301b62f2a1b4c05f06d20b6203bc363059601dc1c9839904c70754131806880ef14bc1cf844515a2114c03b439f8aa2335a1cccbcb009a004459c439399ae09745b443878ec237ac548436399d631e41c38d0906c61d846f587b317a50e1e041849f02762c1c5e9438599c6170c670437b83aa0ea4200436f82660d54011836f06f6154466c437b859633d21b7c54f00450da60ea82f686c7342c2e18d0886bf00340aa813380461534006835519a2335407d831902662d9c12e835519a20034011854f1996335407d8cc906a20e9c5e381e3072e0eec1ff89970c1217f417d898b0956268212bc24104ae08b21aac54500450cc62e182d4861f073c2e186a685f3073c35342f797aa170c5eb42f199f2170c67b42df85be33ba143c63b18760a1c11642ef8d06376450042e5870a27fa16fc5c319d9008e3188022838b0d4419b87570e4610ac6ff8ddd084d008e01181c504950216181853d161d008e011808514060b2c54e425d82fe016416f4023810a008c12e81c505c30b2c68142db85e21092144cdc10721099e40e86ba810b008c5a2808484bb048c66741e98b8a14b438d87410de637941988420822b099c23b844f0ae60452042c02303d20212102c289167507a650181d383ae060e13380688263060c23b82670ba60452042c023001a02140e28ce9199e04c46798d03032a0e9c1a8866b0a0a1c5c1e1875f0756292a098cd03032a00340eb815700b604c20e2c023024711c409141c1893e372a042c00d010a07046748ccf155e2acc68283a7038a1c6c6ec8db3062223cc1c78433086a0fc427484a283830214011800d03a600340aa81d7001a085433283210c96127c14681cd0dd637640e0415983260d4c02582f709521c74368859f0b9e05620e9c665042a0d9c325849f051a1a345e34085804600341a38ce9199e076467983a70a6e18cc0eb82050856199430e8db30c36114c38b824d0769008e0f4824b03d20974042800d19c6337c663802319b20b6c5b48011009a074a16dc19d06b20fbc0808ce084fb066439041e983d2097413e82cb1a150b664c782cd849a01a213ec25d03d2003413e80fb0b863424165c195050b075c141c36300d109f6080808484bb158404242559b2624420f4c085001a33542b081e919a233541858023199603ec18c8133088a2d9c141842483d3068466741c1871e0eb45e541a78752241a0c7c19517a505761d38454810b021466b818f034e33240ae8cea810b063c0d3808519aa338c685815d849a075c4c7408583d2063c0d3824d010a33546718d071a1606540bd86dd0d061c6c0ae802319f1021600681a7031e07040424225875226ca0e9c56d19c1070600681c102aa33720e0c24d03ae05544c78d02826330ac0e986d0810b09346678cd10262334c1128de308a637fc2148085178d04c61848130831f063c0f4847483770e9c0e08419082d063e006818f157a2b0466a8cef1a0e0c2441181ba831f00340c78ce9061203ec2e1882319d9063e006818f19ba09441118ce084a30c24411418f834e09440068255031e097468285c30a1a31da12ec00d02aa09520c7c559049a14dc12e8cf315662abc0eb85d9069206440c781ef03ee1944139842b0bf208cc34082a10e0d09ce0eb83a7121e393446483c5054e1c3212ec537074e075c0fb83f70802194448f4255999e0c2441183191b9d094600680fb0b8607640a68d0482ab0e9c0aa41a7834e087466a424b938233720d3c1e9001a08740d34245832a028433541a7999e0c240d38131826214d2111c4230f4d08760eb8069845a08c41198068841310b42e284e683d3068400641d380421d1a0ddcd0d084607120d3c31901f506862e380fa82ab075c0aa418986b20d5a03dc25d04a9003603d800c830b004416c80e507c1060e104811482d3116c1ac8b1d14220942096c01304fd049636481ba81cf116c0b440d7801e09fa067c247025101ee0588c748097064c35187611b2237ac01fc17b0ea600fa00dc53b025900360068cfb02463404067801b0096336c2bc82630bd20494118404b8036) (ReplayFast.packedGroup 6 0x3ac0578b4681d70304018815301d603ba0a9c03104f6034c0aa80c081df02bc60b40d3806200fc049c0af1831012e2e1804a806b05345c9403181a60304077803102a602bc0db80e9033500c601f80c101a603bc11e8171015e2d740188cb500ba0d64348803501262ef211ec0e9015e32a40cdc2d70c0903be077819a846b144c10cc3a708a62b4a101c123196104761848b0f003211c43cc811d0c39040e0578cb480af0c2402b872c81a7034c0a98103007e080a0e3c0af193d040e06980ef82a600fc06080af0246156465c8e13114a170c07740d38336071c01f80c1040603a400e810308de127c25884b901a6051c1b5834507860a22101c0af055e32d20e3c0af033606de1578cac833703040cd81ab8a72384a0cdc0af007e03040a6819b02aa32720cdc0af029a32a20c7c303161e021411a81ab05a1062e332882702f3192c26b865c804f09340be81eb07a216cc201802707d613ec330405d832a1b4436e805c82a70f2c03ac1f101ca1a846ec807501f20e42060c0b303360302089c0af196503060578c1a80ff171c2e28c6a80fb02cc1b4403f80fa181c03f807d097e00fc214842702e6123402a8c2301820b3466440c180fa05cc02a803f0182332c25f8427085610a42298adf007e01f40b9805519a212fc183882306420c64180407f80fa01fc088c4bf022501fe01f807f0222289c03e84bf007e10a4213845308562b7c3ca411180fa12fc01f830702222f6c61a88231a460c840ed81531a49044603e803f015e0c1c41184bf084e10ac1908bb5191a0cf4645407f80fe03060c5807c80ff00fc0578c8280fb00fc03e823d021a333a01fc11100fe0444303803f00fa03046748bd103aa1ae416c8d02818300fc03e811117a20c1c0ea80c119e631dc03983a30da6341441182451a05044608681b7007e01f410184bf0222309c089c429084e1104097848d0549044625f81f1038e2f2c214842702e604bc2298113091a000c5e680c502220f0c10c818f02f1071e25f81d506aa10a4213848d038e0b36220812f0549071e25f830719d6208c0e3420397a230ac67483550d72340a0dbc10d007e01f41cb8203097e109c21581b706de2e82101c1b7185501f6086807d059a280a084c5c505f101f608482cd14ca0ba403e80d102e20c7c02982cd060e07540588b531b76064c03986b9063606f463c81e306b224ca03fc4c30f4a014c183831d053201fc716407d80fa042647682e90986014c09b810880fb0b3453282e9059a0c7c03e8053062e02c41018c78862f07540588317030631f218bc559060e116c04e80731bf6127c1d1831711550c7e17482cd0162030463942e9821a0ba405882cd17650ba608682cd03aa02c40db8c0e821b015408642cd882208f2165c55313290b160ed841284ab0b8c587423d807e36ba072c6dd0dd60f32030c55b0ad100fe03080e500c200fc05986b9015e075430382d9197500fe030803f01cb02cc0578607177d00fe03080e50c0e02cc01f809f00a602bc65d82038fd61034368403f8c0e080c01f8b8d03260754141403f8ab2014c033803f03aa151403983e3013a0e8c25a83c10b72018c481403f83260d4c23f86d10dba00fa101c01700521564029806700e60f8c04e81d5074612d41e080a500c6072c0f58088824b153411e40c3897e020a030c12500c2030c0578b9e8187075416c86b080c3049403080c28337075c0db40c3815e07c412a8bc080c30b1409280c306aa0754059806105c6080c42481531b0d0186162812506aa018405980af16c22654008819b19750b160f8812501860b145fa89770db2368c20242c586aa0afe0578ca2840712fc52986f9091a0c7a0cdc04d06fd04be1d984db0405049606180b3025e066c35c8307189e2d345d384bf1046314c1908c550b8604920cdc0c3016604bc13d846d0766066c26d80af0406306a13dc0af182904be05986b9018602bc1838bb904f604bc65084bf064109ee0f88559060e07546fd882306c621246b88da10809080e25f808314a60b140e4c5011c8503be0eb84128187030c07780e501660724101821f18c62eac3f581510d9606046334203969e2d4459a86f9032a0d440ea842b057d072607280ef018602cc0e48193015e087c0308909065630120e4c0b3039202bc52986f908a610ac56f8b6083932e641aa8b42818703bc07280b304060724061827b06a6087c35b83b1175509ee0828b4e8393080c07280ef016602bc5a381930392087c6328bab18ce170c2b2420381ca02cc0578203043e01845df421f94a61be4229842b0afd080e07780b3015e07245af8b37097e07540e341c9860e208a0a8c2e3098903be07280b301de054425f8429084e02bc229842b15be07240f88c1c839312fc2148453084e10ac56f8bc103aa07241e180c5074610020e4c6c70676093438f867d045905460578c1b19760b0c54c40ef816603bc08282c3015e306c0f88150836f0b34605415182521dac119828d039103be05980e5060e02bc0a88c1b097e294c0b986f905ba123400180070856208c1b382870cce09ec0db80ee82a302bc1838203097e208c0a881c6840702bc05983070a8a22dc1618cbf00d6104a0a9c5c3082503be077834d04061d5c1e180c481df0124207858481cb02cc07740d3803a119407280d2815715dc25e821f07be)) (q (ReplayFast.packedGroup 6 0xba6189803f05d10c4e69a85c31a650c0613384e505d3346c2e18d18838b05f41e582671a1e071468b42678796099a15ec52105f60ef415e42e18b86139216ccd830b8636020e4cc090b86301a09dc441097e294c0e4813a81430f2c05042d78a5611742b540698d3201a2168c88d13e61bf2152c429054a109a166c71515410b262e280b31a190b1e13a864506250b0e2a8863080bf171c02f42bf815e341203ec07d19e50af629e844706490aee0828d2e826334ec08ac11502610ae6216852484cf073c144872904cd0ade1a984f0855f10fc2c74015802a391a018c3090061012e184804a854b114c1a14285807e043466342838f4a23b41e183a30a1508362e1820c800f001c0b94169833205a20a2c43d02890a0652982bd0df109ee2c58c8c84e702bc665417d848a05f4130c2231a6105ae1ac816a848b00fc3d7803f1a2a0f940c941a386a2068c4d2416b82d60cda11ec0b30019088e0588c8480ab015407542158b86048c69a420f815e322a0d1c1a30c4d08360c086a2840b1ebc68a41938326331a02dc3b103e2076c0c389150abe016a0fbc41f0832372a0f7c3a914a907b60588c92839b07540e641bb80ae00a469b41b7815e2d620cdc09300ed064e0578c7e8243048435e4191835a38120c1c0af001905f60498077015e3212085c10b046105660578c8c829b335c0578c8e82830aac0a0413b887a0a0209ac665026902fe10780be8207143c08141158a920452014c14f005104d62a685a68207135c0ef842681ff12cc22140758162320a02fc5c51a79015e014805f1872015c71f824d0586302a02bc029007e015a02fc05f015a0d341f3807500522f7c1d483110e32368c13c81eb02ea16d456140c181fe08b203ac05f1676153c18285590052347c44581010ada34ec3328205027a30e42c882290249017e0148d29007e017c61c83cb00ea008c4d780c080bf00a401f805d80c6015e6d7802280971304018c3951c7900a601f80570126008c0ac8029015e05345de803100ba00fc0498023005202bc0918bc502062cdc02f804b08a62b445e14103826a01642b68bc280bb00fc0498023005202bc15c8bb8805300a4049803f0046048c0be8103066602bc15f8cc3027633042e1805c8277020c24f83ad02760e3a0bec155005200fc0be415980ae0a8c0ac814d007e024c01180af17750566049803f004600a41704057806200fc0ac8057005205dc0a6839c8073176c01c417d8126040c03b415980c6008a0a9c051026905360ea82d881fb129c01140578062018c02b4039826e00e2050c6a31bca369c20e833a813f02c464f4029806200a4031c2990f42014409b8b3f056e38e201ac5c3196100a635c8035007e008c01880af038e00a40eb8b5903260a0a014c0af0ab2019c014813b03ae2ee41d68063071e03f40e640718dd61b44038406981e2019201ac03502aa01a201ac069006a00fc0118559015e027c7098b5d02b2229204fc03f004600c403480af0ab2019c0148e13114a2ef416381230762018c65c80710b861b22034c069006a015c04f8b8d03260a1204fc057007e008c08980af16be0d4c0c980a110e501ae0358cbe80d300fc0118057013e00fc011803100ae00d408980af00d232f40eb856d030632fa034c0af0a8a14dc5188537002e156454683a703ee075c3288069049a097c1a485d903de07b40c6819104e610ac2fc823301fe1b5c051834d009100d60be814d02fa054c01a8031060a015c01f802307ce02b459d88230ade292c0cd80af197a012c65f419b973615b45ce417d82a600d40be815517160c244118d670096048c6b4417d807e01f401141538062249c0a9803500ae35945f883091046359c2b683ad027635a41c7849f0641054e0a989270061054e01f8023006a02bc03e8bbb01ef0dec19180f6806b00fc02b815303ae01a412685d9032600d45cb415380ae00fc2ac803102a605f44938d750612384c41181e303ae0eec4628bfb042a0ec44d185cd0801045e08b814282fb35ac0a68d6282a700fc018892717f601763538dfd00b904d61818e00821f16ec1e840f983f2013a07bc9a90e5e1cdc6f5805d8d0a01c202bc03f0166008a018c05d007e00c401187a11c7e024c119824d00ae185c01f803100460a6462e8c6303421dac63440ef8cca0aec0c540eb86061cb2074c371021d017602e803f0062008c3d08299012608cc02b86b90d5e03a462781d7074e07dc23e815a81d3068462a8a8114fa08240dd40df88b60b22069c3b90b8e36a2060c3cb0419017601f803100460174049c4c101ba0a6410a864c80bb00fc018802300ae316c3d08e3f046609340eb815b0d9637ac6c8876102fa171c2e281eb18c2317c13083d10b7603fa02bc03f0062008c71f824d15ce364c6c7403182e2030401880eb00ae00a402e81bd012602bc0c98c1d182a0d6402f812308a6308456883ef183d024e0c98029065e03a418583530702024c16b88fa812703dc07c895912ca191c4b3813501bd0176060812300ae00c402e80af183e012c610405d84a2030202bc03f0182048c01880eb00ae024c0578b47183a308402e868301a63054008804d0ada307a069c33f03462aa202bc031018200fc06980e9024602bc5a380ef00ae3052077cc2104a2088c60f40eb8062030407580ef01d200a40cd40eb8062) (ReplayFast.packedGroup 6 0x4c2a08033047e090c100843d08820ba4317804f06ea0bfa030c0af196d011e6d3816a800f018406b800f05460c240038047179a031400680991852058408e82f1058903161518ce501ae33dc6398437179a0ea456e8315093e1c6421482f31b46040c326828d1119011e003806101ae0c240238ced02c2087a023c00700c2035c1848047018a003430384bf14a609ac179845303f60e6c1e1833b02c21ca40e78c2c818b0c240628bb3033e058463c40c584ce035c0078437064603141d4819f0e6a170c0918d0a818b084c1a88adf09e2114c16d82f6808f035c1848bcb02c2011c0068607184e047416f82c4808f0c245e580d702c2047416f815e806b084434d82a8800f0a8c003806101ae0c4c0578bbb0646011c65486f90856047401a8524808f0a8c5dd80d702460a8c01a8224800f018406b8309000e011c05780c502c20a02062c0d717860c8c0cf8cc0808f018400380d7015e3292003c061000e0c240b08047015e031409284bf0df209ac08e842b067a330a092c30902c232d41a8811d1972170c27840c5833e0474661808d827e1e9a023c30902c202bc5e0835109e204742e18bc4800f018419180d7001e0a8c04681c7097e001c37c8a5305e604742158671091a114c0fd837d018a011c1e180cb067608b438f80af04661d6465183bf194d02361918267015e305400b811d0b12329a030c2a3061206dc0308bcd16da33940468cf704fe2f8c01c824d001a0ea4090816119e902361518c7319ca0c2421b816119ea06e4046824d19f204941164061836e0a8c030820306460e9410f824702520caa10fcbd51a1209ac25f819f0019080e0db80610646080c18e85c90e9e10dc38b871b1b4e28fc229842914a60b6c24f800d15ba1e9c5eb420385460e945a98b3916e6293c1358719093e12fc6ff89a900190186184814f16d6018467687d517c609340b08b0f04e633aa030c3090b9205846758359033201841f78cee80c30c240b0825900c209340bc41b785460c240db831304060c5c0578bbb195e09fc5f18039049a32a41d48161024232b2101c1b706260a8c18b80af064632b4101819906b60fba0dbc319036e0c7c0578323043d0a066608281196d087e18d83530612087c29f8b0f065704ac152421f9982067c10f8cb686370c245e18bc10a7e2c3c18d43238612058218fc309015e2d8c29f8161161e2d8418dc12b04d506de18c8309036e02bc6528be30a7e09340b08b0f194609ce0958359033209cc214431986320c6c057831d8612058418e8353056e087c2e182a5093e377c0918cb8863b0d4c1848bc1033209541f78bc486370c240578b37063605845b0431b84d612fc0cf8b5c863306dc057830902c2328c1ac819904aa0fbc6534317854602bc5ad431385463902187c0af195d0c060fc83a1011500d601a8cae85e71b8421442e9852e097c11842bb86062c3c66242b5801e06d415a8094857322344f982a88513360c65f82a91a0d09de1968e1d06f209da142cb0f18f909a67238baa84272eb41098bd28277013409d86f883ff2c3c65c40f9961e3432048c1ff01f10006000800304f20eb413481eb012227c2139c45305e50866009804c8073000c0b94021826e008418280ad07ce00e20f8c5250d4e076c05d869b00c90716184801a833f0ea41a88449103a377a09fc71b1bb204fa0cdc47105b505be334816e827f0ea409f89a8831f060438b417b8086316a0bcc54d033d01860bd82f30daa114c3aa806082df05e432740ef8cca27dc077816e82bf1a9c342888d051a367c3b483ad1bd20d744bc41418b8a0ae209ec30b147104d633781408207146c081410985863452013c027058630cc01f810918723044098c0af03350426013848480bf18941fa80bd0bad009e0e2805f004e34a40158d310a9e0c141618d150a6a015c442856d0261017e16187af004e01d4015822300be0c142a78535058607c4084866507e60fec09a822f07860a340c78e0e82130be42e3815e80bf009c02f81091a59017e09e811500bd04f601f80b3004638fc12682d481fb0a6409e40df84f21ccc2b54027838a0b0c06f80271a2a00fc69883cb03761ae468f80fd1a7609cc4fe83a70e622b4c6c8860915cd03f601f8d3103761ae468f866504320e0a013c02705861eba013c0fd004e02c40698c8c804f037c07e8027031f0e2424f84a7104e0a6401140278cca15341e58389065e0e4445f873108a6364430e8abb0706009a07ec03f0445037e0e282c3031e037c68a803f1b8209ca06fc2c301fa346414280df01661abc66340df81be346a142cd1301660a1207ec18f05860ba407e805f0796034c4fe8d2481fb0f2c07e85c505760a24394841b0d7503f633283cb007e04f46f2829901f90ba601f81091a65063e0e282c3031e345401f8d310d7206ea0c7c3030586063c35c817d01a6095468d418f858605f40c7805f0141063e161803f02fa0cbc0c782e908a6171435d82bb0e510ba601f832f031e114c3c342bb839e3462139cd1f02ba34c20e2c2a3038a0ba415d8445190638f413942bb85460ba41618d111a5a0c3c15d42e985d20e24161817c85d30b0c0e2810505d2099c0be42e99a260c3418041c58586041415181c51a2234740e7803f0422349a0e2c309038a151445b830105d21a9c0e78d0f1a261be4215852517b1)))) (q (q (ReplayFast.packedGroup 6 0xec087814880170034004c5470a760584332800b000a002403f89f701f20a6c14b8229009e2aec30d81af0b7612442c083410b55006629f81c6801b00344df8019047a09fc002853f137e096c05880b308c60a1200cc00d01ae001c00689bf02260064023800d12e6001c0248cbb197e2d7c655818f1c51012600389bf048e14fc5f1824d04ea025c05781b70ca20b5c6794047819e003200cc00d137e011c00c80a8808f001c00689bf01360066096800d80320124003800d0a82011c02d80c7000e00342a08049003202c4023405b8a82027a023cd8119660b646b584370a4a300a00cc049001a03a40798019016202cc0624019808e003c2a0800704da006402d40f3801a01240748047001e15040a7811d0d460be43c980a91c7e03f4136824d0cbe3154629861118a1011e02380f3016200f4081852d0e3602cc7148c7881e714c471f87a1049a059472380b101e5011e2a0852f029e04740588b59194e328c0238463004a327208ec5c70b8a0a2a074c049001a001c08e80e9024232fc035808105f2005c60d4121803202bc2bd40e9801e001c2a0844d1c7e1e84136824d02c603a41dd83a702de10ec17c8121181505be39a899d0243076c0e4411d809200342a080070242026c04b811d197601ac1d382cc823b001c00685410136047421b82be823b001c00685410092026c0bc811c824315042988007029e38fc3d080fd049a059432f8e4701d205bc21d83a705f2048421b806a824322140908b9a82df05bc0bb888503722e6a0bbc5c305aa0b3c631416f9b0e06e45ce40e99ae235bc1988c4e818f32dc0a08bbc818b082463d404985c60036024812900921e84062800d018e001c59d80b31b0636046bf8b97041a35d2062c0490f42031c06280e88253003c01940e99676031c0248007025203a45af8cbb039e32aa094c0c700921e840cc411f852e05ba074c00716761e840bd8097076e01f435181f1030203a2063c049025101fe002803280b7118c02d82f90afa31ac0a08bb080b7171403f8c0d1b16016c6b94049848608fc08f80c7009208f4062c0c5016205da062c5c705910126121823f023e2cec06380c5001e38fc07e824d0cd2013c0d6819100c600640e8848300920d3460580b1182e0d5c61040c7818e031411f8243023e0666007800702f61a9c021869b0332044c0af8bab002e02020ccc289181105ee035817981d2170c15f40e9815e341a063ce3f049a0a6400380c5001e08fc121811f01fa197c334804f035a0644031801903ce074406380e90016302c62d8269181607c463282cf18cd05a663d8c7918e605a463e410381662d4a062c0c5020608f40628103016208fc121811f007a05de059815f1765047e0c5822902f1040e0628e3f049a02c4357806301e700f417c81b0807b171c01e40c596760312071c07d02f605da062c0070486031418583bb0702040c08f809702260edc07983a90bf601f4071818f154103ce185844d076e01f41d483531bbe23bc3f689e901e602ec1424103861638fc12686af0206038c0cc81210e420e9c16c40e39b0a361c65d85c301c5040e5cd8b4316be2e742e18102818b001c062809b000e04fc04b811300fa0edc0bd81f19b0a04946c3417b82f602bc0e7ccbd041a32fa0bdcd05041a341a09fc303161d031600386af018a35bc6b68d65171a08346b840c58d5e018c0e78007002604fc06282d902f503160098e3f049a001c0f88d7b018a318a0f8c1990d7a1b7436c86830d3237646d181f114ce315a0f8ca0106b231941f78c66827f004c18181c9027d073e0038b8d172a2e5c0628b4e838f28c413f4113822600320dbcb43180a0e9c090417782ee340a023c6a70ec21a8c7058755008d06ce17c8c1483632d1c13e8c1c82db02bc04c82f9185504fe0218268826b0ec40f8411d8e6a0ea460286f5168500860288020821708fc0d84103886e149207cc53b047e06cc0b640e39af6038c6b640c58026150406240e58f3e086c50440c585de0392030c22b07f20cb2003c00700c20a6471e84c1034a2ad408540b787b20c02030c2430525001e003801300c209fc15180c5000e004c2a08061006608fc1218233040210f4220842b04fe0a8c05b82e9024618bc0278cf9050e17b467a83730b7e06bc2c240b7854601840038013020615040198233040210ac1848b0f016d03161878cf6816f02bc65685ed19610186030800700261504019823f0486080421e844104fe0c2409d800d016e2f5413386b901f230bc68480c5036e2dd41f681db075a057c1ac81810652164c34a8777163a0f24032897908ae04d205bc309000e150458786b9002604ec030800d006608cc100842b023a099c0e385ed050a30c40ed83ad02be03145bb819906b204fc349869b006e02dc03241c7824a342a08ecbd30bda2f5a030c0070026150409d827f023a018435c80af17860aec6608267183e03145b181db075a060434a86e702d506de0a3814b09fa0fa433382dd0602013a08ec0070206004c2a0813b015e00cc119820108560c2408e8cb50bda07fa08ec3090a822c3c0098201085600cc11980af023a099c0928cc31842057c06283ad03b62d940cc8359027e067e34d868502d70194078c0f1111904fe3b9877d0ad2172c4bc41258b86057a08ec54106122f042f68b0f1789040e35c8006818b) (q (ReplayFast.packedGroup 6 0x153429980371a9a35442e386a71bfa02cc06d8e4700222f9c05a8b84806f026c2a88545007e00042a680631aae355401b81530479018e01f808f0166018c1af408f807e116c2e385450a5a02cc35386850d06026c04f813306760f0c04781eb1221027e01f8031016600040c4809f02a6008a04fc5c70aa2057c59e409b806215442a2803f0002153c2a68d111a2e346c01385c708b614b434180b3163a331c0a98b78812f02cc637407f83122d2a01bc45b170e0d640ce8b1d07161c7c34780370172324a018c031007e15440f6803f0aa202c4059810d18dd01866488055815e3362018c5510a9e00fc57e8061000200fc09685510a8a1e340188551138a15342a88e3f049a01541ac845b1cae1c94300862b00f302c464c4061807e153c2a88afd00de00fc22d85510a9a0004028852f02160e2400982e904fe0a6c0278061035a02cc3b181850c020a744948107138101be2a8854d007e01560588c9a80a3004c2e385c504fe358201fc5450aa201446ac805502121534000801304fe356c6ae85c30ec61db4353869b192a14bc03f8233007e0efc0c6842b01760354196882917d101562a880510a8a153c00080550a5e352c6ac8d5300de310c64a8063015e3372037cc9500de1574057871f19ba37ac52d406f869a0d645c489c3074602bc22a8cdd0e5e1e846f5806f17d101562a88051192a1544028800117d215146ac854f1a96075403c8c43012e02bc02a8cdc812f2e243a183ae80f301442a8854d0002153c6a585451ab22fa40ea8d5d01a22e243a1835905ca13242fe82fc80a3000c03c4001804200040588551191e0004058854f0aa2324400080b10a8a154464b8001016215342a88c9b06a20d5c000c5510a8a01442a78d4b0a9a357404b8be91aa635046ac83510a060ea438b87190e36112449687bb0ebe1a5c6d18dff0bfa310c2b48071031a04240008a40812f1544042c10d01090256141808599ba01d60578c9480a3153c2a685450aa20144001832700d601d464a8c91192e162c64d40758aa2014400180750aa215142a6854f00a201ac00183270162352c6ae8d590b860d44313407f8a5e00ca035c00300b5014603f805100d602c403cc5450aa200a40dd817c80d701ac0148c8a80d7153c2a68545010a32ec6438cbf1956065431283510ad201e43b982331c1601ac11640858a9e15342a2842d0052320c13d8c8880ff014403f8029190101fe02880b10052347a028c55100a2016e64780b11a8101462a885450a9a153c02b80510aa2153c02b832700b601d60588d5a80b715342a28551016235740848d590b86189411b86c10c3d015e57e8d4a80a3326464a8c9701ce326a01fc5ed18da0fba018c0b116ad00860148031005600c401f8003004e02cc0108262807f00c40018027015a0d341518d31065e00fc68f8003004e019c5ef83a91bbe274c2748175030e015c1e7403f8006009c05682a31a620d940dd4031807e1dbc018800300b634a40018074807f00c4028807f0052000c69485c71a5e00fc69386af190612b4011407f8052016e018800300b6320c057809304c501de10b84388063000c01f80290006014403b807f0062098400187b1190e000c09a8bde8063000c0138dcf190a0adc0578b7f0062098a03fc0770006014403f80851a62000c1114085800614b438d87b11a7227e4643407f80ee0144001852d1bb21c6c0b8824f02f901de03b805d800601740134077800601440b8807f02fa0c240018513074e114c224809310461e5403b407f800601fc10a8d3280ff000c0498077015e322c091856d19190146028807d800600a4013406b849a21da028c02900a2016c001805c80a301ac091807d0052000c0b882450006320418480af00ee005600a803180a203fc018813709760abc00b8147014a038203ec02900b6016429e817f088a09740418ad106961ae4491865b0c821914118822f019a090415e814b01c20f640e181e10b6101ae001803f0246000c0b8809300ee00a40be806b015e03ec646406b800600a4035800300520562035c5c3041d016e1c4800302e205f2021c003007d00f635c8085033500ee0fc85bd014e089a006c3cb0e521cdc70d86ba801714ec1838dfa8013150409d4007847e0ddc116400380160c1c003853f161e006409682470a7e09fc5f1822f00060b1a003c03b000a0034005802b0012001c007800b013202c401e81b30a5a0be43418c21183a161c60b4009800e00ec002800b00560434058805a800f0014005802b0076003408680070012003c03e83b7008632ec03585291941010e0bd816c8013001c0058005005600ec0868008807700140a8800a801b00340058541098a043401d80b1007a004c2a0804301660344607403b801a002c2a084c5000a00ac086803b00b702cc0b48b52807702c4006c00b0a8213140098005021a001c006803b025208cc4fb866704ee10ac02d80af197a32ec65f806b0bd5016e6838d030bda341201dc02b00110036003800b005600142a084c5021a0a3414b829501ca08fc0278009032207440bd8d9a8013038c04b40058a76058402d800500fe00ec004400b801a002c00cc5450031002e006800b00b7058400280f90536011c024c11f009d011e2a2853b035e09c42dd83db0b01002e005800d001e25d401dc0950a76042c29d80ef052e) (ReplayFast.packedGroup 6 0xe8c1e08409043a10042158425003e0334043401185860a8c5e48cd7006a3362003c03d001e026400a8007015a048c023400780d200f40078099002a001c2a080830486080422080a7009e0bfc1ba8010800f00f40078099002a01a40038243012201240078099002a005c05181ad05fe01141b0820b0192022a034c03d001e026400a82a312ea01a40038033014e0a6c297804f035a0bfc0b382fb01da0f641be40698a8200ca01ec06900261504019806d00d2004c2a082c3004601e411986b9040210ac01e8093015e0312036c0690a820c245874069858600a41618389002a01e40348be5024604946a3406985860e2400a807902460b0c15180691aa202345f34069858600d45f785c30169019600c80a0807300e413f40358042076c03483b1006a02ec03b831511921c6434b8da313e2019413c888d040e0a7c16082910dfe1bc434481f307fa01b4282812680ef076c1d885cd086a10dc06f856b0ef61df434c868500ca223414f80768177076c1d88069006a1a9c6cd852513f61a6c3428435086e1954032827900ef0464160868a80d30ec401a81db00d201dc03286990ef615ac26686eb04f2223416082a10e1d01de03483b1006a104405d856b0ef61df438d8685062222341a7829f00ed02ee05d811a80ef02ec267807680d3076c1d88035062a1c6434b8da30ed2019413c888d0ad60b0415583c7037d00d60ed83b1006a0c5438c86971b4605aa01ac03507621044215842508a601a43f9831080d301a41d881db069e033c3be856b01a21a64375888d051e02bc0a140d19b6e045c03240cf83b6067a034c3b103b6170c3d380691b35028630380390df209fc2158401004d00d6161803480bb0ec40ed852b06a61c642408da301e100d6010805d0062048c01a8c9a80bb00843038a530df2149c02e84530856076c1d883ff0802357c00280a0818f1d440e640c599c617b466f4037806e00c205bc123002a351c042c5c300f100a63038030802b048c12b8015000614fc1298be301ae096c123803104be08bc0428029018a094413a82ad09ba0acc3218147009e024c5f18003054604ac214813d08a6033405b805d15a632445f3803519b1031627e846b01b100a6123822f051a000c011825301ae0c246478be5170602bc51c868d19ae0b4402e849f01fe0ac200ac023058600540148131191d00a601182c3002a00a4061401585860084018801500420b0c0aa8192802b00540aa8026802b008c18480148187008468740c1854610440408d3f01ee2f9a05ec453093e374205cc1dd017a02ec0ad88b1107902d65f2867f1679026e1c683c3032d021621f85f70922109200cc3b117cd0006161807d003200040184019858601f40424001858601f402f802703aa01c434c8dd9152611540008b891a96007404d400580320012056c53b056902a62e28078808f0bd402340a785ce047a031c02300c5029600180308143019c0134089836a14ec2a285810b760ad202cc0b100b1020e17a82ed03ca2ac2040c1090546344203dcb0f1aa101862e280a080b30cbc08a8c9b19220a8c64a85c703de2eda026c0030b8a012e13f8078807b0a8c648802300f200f40888030807b048c64d85c3007a007c09180811935010e02186b9004601e40cd8c9b003e1622021c6b9004602bc0cd804b19c60e1400f808080831ae4011807900be00f417080af0336024c671403d8046017c03c82e10246326a01dc0210061008e01d80c3088a38f4151803d00ba01341a680410b52008c161849f00620c34021404d81860134161803d00ba01ec1d184451c7a0a8c02c806080f700f402e80c3088a38f41518ad1010626b4229849f00460b0c018804307961e5c19a405988aa0f2c3988da704ca0cd2026c2c3006100f622280590a7a05fc0418425069600f411c83730f32248c32280a480872f9c648836d1a2100f629e804d002601643038445064a0d2c0d4817f010608840448e3d008607ac1d1849f007a00c40eb86fb071d010e0fa807a807b07f40c9403b80b214f4222817f02e2000c021807d007a384c12e81bd010610941a589230c8a078c052832503520ef41108087007604e406680c0814b08e42ed80cd0461027e0918d508137069c038407980f2356c64c80af01263382047c0af19bd01fe1eb8cdc806300c46498093030501d61d38d5280df35046a583511ab1018e000810080bf155c02ec2c300b900de25f80370cc1017602e807d182606940578c2480bb11c403e805d188e304c05780dd1849017602e86b900fa31242e18c3f00be009c2868c1280bf0c8c02ec07d1892311402f805d188d017e03e8c450546310402f821915a209745d2802708a62d2c0ee82e480bf01f46228c3f054601f46208351054a130402f405d8b861d8c3b686a30f2601f402e805f984a02bc609405d8b8601f40d284c11826114c02f860d0ca2197c32440118c5e1184008403f816601d2004c039001100de01b8671084d00de21384290ce6077a018c1ed1aa500460a2842480030004021800100520172000c0110aa200fc04b810d00010046058803e800315442a2854d0a9e00fc0188011006e00046af8d5501a63112000c551007e07b42a8854d0a9e000401f8031002200dc03785c701a601fc05980eb02be0b4a01bcd5103423522008c09b0aa2151401f80010a9e))) (q (q (ReplayFast.packedGroup 5 0xc2000c00517d2001400883b1029e076c00a86971b461da44f8883d039607342b5820705821d447268009037e1e8c37781f300ce1064000401580220ec40ed8719062a002400a877d0d0a076c36680c702b50056366815b02ae09bc1d88719062a0c442b58595054e1e6c3c486f7017208ea008c1db076214b46cf86a70f52391434c87691bfa16540ab826f017e00bc4f8400d83b2325a005c0210586001402b4007801e2d5a002c00700fa002c1618015000a048c0188011001a001c02f8309104601e417081551a8d002e00282c3002a053c091803100220a8c69f8d51001603ea00ac123058600342a2834700f2004400b80151a8d005e161800503ae0a8c25f86f914a610ac229801708021ca41d1801904920e6a008c1ab001b048c15182c30022003469f8d51004601e400ac5c30029003600281d70586001c02f8011043a005c394800d006212fc37c8a5302e6114c19d833907860d341cd81fb025e0f046a1840905ca032c0168b82802f00146fe86850e790046161800700be004400b8351054a08d425f8030802f0044161803517d500563b78004802300143b782c30546027c005c2a3058600140eb85c300f2019400a40098b9a173c28b4005800e0b0c0138003002200140048035176d00260028007004e000c16180170062002c1f280110012068c0474005800e009c00182c3002e00c41f280050299005e00882c3000e009c001805f00121392008c2c3000e009c00182a31922001469f8009002201e421b801709ce00c200bc007004e0b0c151800319220f9402a401185460b0c00380270006324418480150a7e14d41f280af01b50026003802700060b0c15180090062005c0088d510b8600e403c4017800e009c00182c300120014184854d0f0200da008c007004e000c1618009006200e4003802700060b0c00280790b86351c01a8bee801300141618007004e000c02f8389002a01e42e18009002e351c0088c9a802f0b0c003800300be0f2c1c48015038a0c8405e82da8013001c013800305860e2400a8079000a0a8c69f8c911aa210dc0e08320800b001c013800305860a8c18480230a8201e40048031000a170c020807a800b001c01380130a8208042158003058600cc11980090062001408282c3004601e4003805f0546139423c8d4d0c4a3542002c007000a009a004c0070012009a008c15d1b8e27e2003c0210586001c0218016800f001c008801707120b0c06181d3016e03ec6a34017858600a2008c01703b6001c16182a308220ec401a80c1010200ec03883e50d3200446db8c90802f0b0c0038be517b205540eb8031013a01cc02983e3095e) (ReplayFast.packedGroup 4 0x212003c2c3000e0024002806a800f00240088015014a003405880030b8a01e429f85c7193601341658007021a002c5db805d18dd003600180110a5a1c6c00b800f01622d5c5db852b02820ec400580791542003200bc0110006005c00c842d00950066052800301621cd41d188ed18dd005e0598010802b00240088003002a0a644df8079002e0164005401783d2018424f870900bd005600189c4802300440028003002a00c45f480050006005c03c85c31aba00646e287271b6617344bc4019802e0a6c372888d051a062a00bc0050006091c4df822f17d2337464a828d057100560018031002a005c002800300622fa4002830500060ea416681611ab1005e0028003171200c400a80d700f214b438d8017149e325200bc00500062e24018834d00ea367c6ff801d013500560028003001614b438d867f17122fa4281834d011201ba008c0050006004400a8b89002e02540054017800a000c5f4801517122f846ac83b1059900560028003001e01fc0028003007d00460028003060e0044007827f00f2170c6ae801b04a90046002800317122fa40868cdd00ba00ac0054009800a0b0c010820480030014004800100b50026002876f0012074c6ae85c300c601e2004c76f00c602a2000c0010162002404b8000801300043b7810d03ee)) (q (ReplayFast.packedGroup 2 0x4fc0108005000e0b0c0068d1b0212000c005802701560684018400d800e000c006800b004a0baa006c0070006002c2a080f4800700340038009000a000c161803f0496000c16180130a820c0c723805f021a220c052400d800a001c161800d004204242e38d1a801b0b0c0018051000a0b0c0018d5d025a) (ReplayFast.packedGroup 0 0x210586000400480070a82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25291 : (runProg 6 (evenMask 217) (s25291,get4 s25291 0) p25291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h70 h74 h75 h89 h118 h119 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u85 := (R u21 Z1042 21)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25291 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u85 85),Z5870,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2061 112),(R Z7006 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3005⟩,⟨⟨Z345,Z4888,Z345,Z345⟩,⟨(R u96 Z1446 96),Z6163,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R Z7205 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3322⟩,⟨⟨Z658,Z5208,Z658,Z658⟩,⟨(R u96 Z1658 96),Z6444,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z7466,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3595⟩,⟨⟨Z968,Z5424,Z968,Z968⟩,⟨Z1867,Z6800,Z1867,Z1867⟩,⟨Z2677,Z7800,Z2677,Z2677⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4777,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1244 96),Z5998,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2104 u33 33),(R Z7051 u74 74),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z3051 u121 121)⟩,⟨⟨Z379,Z4955,Z379,Z379⟩,⟨(R u32 Z1523 32),Z6300,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,(R Z7250 u74 74),Z2300,Z2300⟩,Z3388⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5277,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1756,Z6596,Z1756,Z1756⟩,⟨(R u112 Z2481 112),Z7525,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3644⟩,⟨⟨Z1015,Z5478,Z1015,Z1015⟩,⟨(R Z1923 u117 117),(R Z6886 u70 70),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u119 Z2823 119),Z3868⟩⟩,⟨⟨⟨Z185,Z4804,Z185,Z185⟩,⟨(R u89 Z1337 89),(R Z6062 u70 70),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2167,Z7098,Z2167,Z2167⟩,(R u125 Z3134 125)⟩,⟨⟨Z472,Z5063,Z472,Z472⟩,⟨(R u32 Z1574 32),Z6343,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u125 Z2340 125),(R Z7280 u74 74),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5330,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1798,(R Z6722 u70 70),Z1798,Z1798⟩,⟨(R u113 Z2558 113),Z7590,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3704⟩,⟨⟨Z1040,Z5576,Z1040,Z1040⟩,⟨(R (R Z1976 u70 70) u118 118),(R (R Z6911 u70 70) u74 74),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,(R Z2892 u118 118),Z4016⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4831,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 Z1399 89),Z6109,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u75 Z2219 75),Z7150,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R Z3234 u61 61)⟩,⟨⟨Z591,Z5105,Z591,Z591⟩,⟨(R u96 Z1608 96),Z6377,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),Z7420,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3510⟩,⟨⟨Z925,Z5375,Z925,Z925⟩,⟨Z1845,(R Z6758 u74 74),Z1845,Z1845⟩,⟨Z2648,Z7630,Z2648,Z2648⟩,Z3765⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5744,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u119 Z2017 119),(R Z6953 u70 70),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2984,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1210 32),(R Z5956 u70 70),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),(R Z7020 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3015⟩,⟨⟨Z349,Z4911,Z349,Z349⟩,⟨(R u96 Z1457 96),(R Z6198 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),(R Z7209 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3335⟩,⟨⟨(R Z666 u73 73),Z5225,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6538,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),Z7476,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3615⟩,⟨⟨(R Z986 u81 81),Z5436,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1871,Z6811,Z1871,Z1871⟩,⟨(R u54 Z2748 54),Z7830,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3832⟩⟩,⟨⟨⟨Z141,Z4782,Z141,Z141⟩,⟨(R u89 Z1281 89),Z6018,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7073,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3060⟩,⟨⟨(R Z401 u70 70),Z4960,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u32 Z1533 32),Z6315,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2316 u61 61),(R Z7257 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3399⟩,⟨⟨Z739,Z5306,Z739,Z739⟩,⟨Z1761,Z6608,Z1761,Z1761⟩,⟨(R u112 Z2485 112),Z7532,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3651⟩,⟨⟨Z1019,Z5483,Z1019,Z1019⟩,⟨Z1931,(R Z6892 u70 70),Z1931,Z1931⟩,(R u119 Z2833 119),Z3876⟩⟩,⟨⟨⟨Z190,Z4808,Z190,Z190⟩,⟨Z1348,(R Z6072 u70 70),Z1348,Z1348⟩,⟨(R Z2184 u74 74),Z7105,(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u125 (R (R Z3152 u117 117) u121 121) 125)⟩,⟨⟨(R u75 Z545 75),Z5071,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1578 32),Z6362,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),Z7401,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5342,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1815,Z6734,Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z7597,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5610,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1988,(R Z6933 u70 70),Z1988,Z1988⟩,Z2946,Z4096⟩⟩,⟨⟨⟨Z308,Z4852,Z308,Z308⟩,⟨(R u32 Z1414 32),Z6114,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,Z7161,Z2227,Z2227⟩,(R u125 (R u119 Z3252 119) 125)⟩,⟨⟨Z618,Z5117,Z618,Z618⟩,⟨(R u96 Z1646 96),Z6410,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z7446,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3521⟩,⟨⟨(R Z931 u81 81),Z5384,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1850,Z6780,Z1850,Z1850⟩,⟨(R (R Z2652 u50 50) u51 51),Z7739,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3773⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z5754,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u119 Z2023 119),(R Z6964 u70 70),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2988,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),Z5969,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,(R Z7039 u74 74),Z2083,Z2083⟩,(R Z3023 u51 51)⟩,⟨⟨Z353,Z4938,Z353,Z353⟩,⟨(R (R Z1489 u25 25) u61 61),(R Z6208 u74 74),(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u112 Z2274 112),(R Z7218 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3357⟩,⟨⟨Z676,Z5233,Z676,Z676⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6558,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7492,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3619⟩,⟨⟨Z991,Z5455,Z991,Z991⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6845,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z3850⟩⟩,⟨⟨⟨Z161,Z4789,Z161,Z161⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6032 u70 70),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2146,Z7080,Z2146,Z2146⟩,Z3078⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5007,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1548 96),Z6322,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u125 Z2327 125),(R Z7263 u74 74),(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3434⟩,⟨⟨(R Z747 u11 11),Z5316,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1770,Z6632,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z7539,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3663⟩,⟨⟨Z1029,Z5522,Z1029,Z1029⟩,⟨(R u54 Z1943 54),(R Z6899 u70 70),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u119 (R Z2837 u117 117) 119),Z3882⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4816,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1378,(R Z6076 u70 70),Z1378,Z1378⟩,⟨(R Z2188 u74 74),Z7131,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3158⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5082,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1582 32),Z6367,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z7405,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3495⟩,⟨⟨Z894,Z5351,Z894,Z894⟩,⟨Z1821,Z6742,Z1821,Z1821⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7603,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3756⟩,⟨⟨Z1095,Z5669,Z1095,Z1095⟩,⟨(R Z2002 u55 55),(R Z6939 u70 70),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2958,Z4200⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4861,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z6134,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2231 75),(R Z7192 u74 74),(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u9 Z624 9),Z5150,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1650 96),Z6420,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z7453,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3540⟩,⟨⟨Z936,Z5402,Z936,Z936⟩,⟨Z1854,Z6786,Z1854,Z1854⟩,⟨Z2667,Z7752,Z2667,Z2667⟩,Z3799⟩,⟨⟨(R u21 Z1160 21),Z5787,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2035 48),(R Z6992 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2993 u121 121),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4770,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u96 Z1236 96),Z5974,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u9 Z2093 9),(R Z7045 u74 74),(R u9 Z2093 9),(R u9 Z2093 9)⟩,(R Z3046 u121 121)⟩,⟨⟨Z359,Z4946,Z359,Z359⟩,⟨(R u125 (R u89 Z1511 89) 125),Z6294,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u112 Z2281 112),(R Z7224 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3378⟩,⟨⟨Z694,Z5263,Z694,Z694⟩,⟨Z1750,Z6574,Z1750,Z1750⟩,⟨(R u112 Z2477 112),Z7498,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3635⟩,⟨⟨Z999,Z5468,Z999,Z999⟩,⟨Z1912,Z6863,Z1912,Z1912⟩,(R u119 Z2818 119),Z3859⟩⟩,⟨⟨⟨Z180,Z4799,Z180,Z180⟩,⟨(R Z1329 u25 25),(R Z6046 u70 70),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2159,Z7088,Z2159,Z2159⟩,Z3100⟩,⟨⟨(R u9 Z462 9),Z5058,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u96 Z1558 96),Z6328,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u125 Z2333 125),(R Z7270 u74 74),(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3452⟩,⟨⟨(R u75 Z767 75),Z5321,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6716 u70 70),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2551 113),Z7549,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩,⟨⟨Z1036,Z5543,Z1036,Z1036⟩,⟨(R Z1972 u70 70),(R (R Z6907 u70 70) u74 74),(R Z1972 u70 70),(R Z1972 u70 70)⟩,(R u119 Z2872 119),Z3976⟩⟩,⟨⟨⟨Z261,Z4820,Z261,Z261⟩,⟨(R u89 Z1390 89),(R Z6090 u70 70),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2201,Z7139,Z2201,Z2201⟩,(R u125 Z3190 125)⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5093,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1603 96),Z6373,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z7414,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3501⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5363,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R Z6754 u74 74),Z1828,Z1828⟩,⟨Z2628,Z7612,Z2628,Z2628⟩,Z3761⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5712,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u119 Z2013 119),(R Z6946 u70 70),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R Z2968 u50 50),Z4276⟩⟩,⟨⟨⟨Z329,Z4870,Z329,Z329⟩,⟨(R u32 Z1432 32),Z6142,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R Z7196 u74 74),Z2236,Z2236⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u9 Z631 9),Z5193,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1654 96),Z6428,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z7459,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3578⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5416,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1859,Z6793,Z1859,Z1859⟩,⟨Z2672,Z7773,Z2672,Z2672⟩,Z3813⟩,⟨⟨(R u119 Z1184 119),Z5849,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2047 48),(R Z6999 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2997 u121 121),Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4750,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1201,Z5871,Z1201,Z1201⟩,⟨(R u112 Z2064 112),(R Z7009 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3006⟩,⟨⟨Z346,Z4900,Z346,Z346⟩,⟨(R u96 Z1450 96),(R Z6174 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R Z7206 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3326⟩,⟨⟨Z659,Z5213,Z659,Z659⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6533,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2434 112),Z7468,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3596⟩,⟨⟨(R Z983 u81 81),Z5425,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1868,Z6808,Z1868,Z1868⟩,⟨Z2678,Z7801,Z2678,Z2678⟩,Z3829⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4778,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1245 96),Z6002,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,Z7068,Z2110,Z2110⟩,Z3052⟩,⟨⟨Z385,Z4956,Z385,Z385⟩,⟨(R u32 Z1530 32),Z6310,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2304,(R Z7251 u74 74),Z2304,Z2304⟩,Z3393⟩,⟨⟨(R Z721 u70 70),Z5287,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1758,Z6602,Z1758,Z1758⟩,⟨(R u112 Z2482 112),Z7528,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3645⟩,⟨⟨Z1016,Z5479,Z1016,Z1016⟩,⟨Z1924,(R Z6887 u70 70),Z1924,Z1924⟩,(R u119 Z2830 119),Z3873⟩⟩,⟨⟨⟨Z187,Z4805,Z187,Z187⟩,⟨(R u89 Z1338 89),(R Z6064 u70 70),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2168,Z7100,Z2168,Z2168⟩,(R u125 Z3135 125)⟩,⟨⟨Z475,Z5065,Z475,Z475⟩,⟨(R u32 Z1575 32),Z6344,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u125 Z2341 125),(R Z7281 u74 74),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3462⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5332,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1812,(R Z6724 u70 70),Z1812,Z1812⟩,⟨(R Z2574 u118 118),Z7591,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3708⟩,⟨⟨Z1041,Z5583,Z1041,Z1041⟩,⟨Z1977,(R (R Z6914 u70 70) u74 74),Z1977,Z1977⟩,(R u49 Z2895 49),Z4024⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4832,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6110,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2223,Z7152,Z2223,Z2223⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R u75 Z599 75),Z5106,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1629 32),Z6378,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),Z7421,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3515⟩,⟨⟨Z927,Z5376,Z927,Z927⟩,⟨Z1846,(R Z6761 u74 74),Z1846,Z1846⟩,⟨(R (R Z2649 u50 50) u51 51),Z7733,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3767⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5745,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u119 Z2019 119),(R Z6956 u70 70),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2985,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4755,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1215 32),Z5958,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R Z7024 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3018⟩,⟨⟨Z350,Z4927,Z350,Z350⟩,⟨(R u96 Z1458 96),(R Z6202 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R Z7212 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3337⟩,⟨⟨(R Z667 u73 73),Z5229,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1712,Z6540,Z1712,Z1712⟩,⟨(R u48 Z2460 48),Z7477,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3616⟩,⟨⟨(R Z988 u81 81),Z5445,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1873,Z6839,Z1873,Z1873⟩,⟨(R u54 Z2749 54),Z7840,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3842⟩⟩,⟨⟨⟨Z158,Z4784,Z158,Z158⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6020,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2136,Z7075,Z2136,Z2136⟩,Z3061⟩,⟨⟨(R Z403 u70 70),Z4961,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1535 32),Z6318,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2318 u61 61),(R Z7258 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3403⟩,⟨⟨Z740,Z5308,Z740,Z740⟩,⟨Z1762,Z6620,Z1762,Z1762⟩,⟨(R u112 Z2487 112),Z7533,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3653⟩,⟨⟨Z1025,Z5490,Z1025,Z1025⟩,⟨(R u54 Z1932 54),(R Z6894 u70 70),(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R u119 (R Z2834 u117 117) 119),Z3878⟩⟩,⟨⟨⟨Z191,Z4812,Z191,Z191⟩,⟨(R Z1359 u74 74),(R Z6073 u70 70),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2185 u74 74),Z7128,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u125 (R (R Z3153 u117 117) u121 121) 125)⟩,⟨⟨(R u75 Z548 75),Z5072,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1579 32),Z6364,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),Z7402,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5344,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1817,Z6735,Z1817,Z1817⟩,⟨(R u113 Z2605 113),Z7598,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5649,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1990,(R Z6936 u70 70),Z1990,Z1990⟩,Z2947,Z4124⟩⟩,⟨⟨⟨Z309,Z4854,Z309,Z309⟩,⟨(R u32 Z1419 32),Z6118,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2228 75),Z7170,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3264⟩,⟨⟨(R u9 Z619 9),Z5143,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1647 96),Z6414,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z7447,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3524⟩,⟨⟨(R Z932 u81 81),Z5395,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1851,Z6783,Z1851,Z1851⟩,⟨Z2664,Z7741,Z2664,Z2664⟩,Z3774⟩,⟨⟨Z1148,Z5775,Z1148,Z1148⟩,⟨Z2025,(R Z6965 u70 70),Z2025,Z2025⟩,Z2989,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1229 96),Z5970,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,(R Z7040 u74 74),Z2084,Z2084⟩,(R Z3025 u51 51)⟩,⟨⟨Z354,Z4942,Z354,Z354⟩,⟨(R u89 Z1498 89),(R Z6212 u74 74),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2275 112),(R Z7219 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3359⟩,⟨⟨Z677,Z5237,Z677,Z677⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6560,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7493,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3620⟩,⟨⟨Z992,Z5456,Z992,Z992⟩,⟨Z1899,Z6848,Z1899,Z1899⟩,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z3852⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4791,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1307,(R (R Z6034 u70 70) u74 74),Z1307,Z1307⟩,⟨Z2150,Z7082,Z2150,Z2150⟩,Z3080⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5014,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1549 96),Z6323,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2328,(R Z7265 u74 74),Z2328,Z2328⟩,Z3437⟩,⟨⟨Z748,Z5317,Z748,Z748⟩,⟨(R (R Z1786 u33 33) u51 51),Z6664,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z7543,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3665⟩,⟨⟨Z1030,Z5526,Z1030,Z1030⟩,⟨Z1951,(R (R Z6902 u70 70) u74 74),Z1951,Z1951⟩,(R u119 (R Z2839 u117 117) 119),Z3884⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1383 u11 11) u25 25),(R Z6077 u70 70),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2189,Z7134,Z2189,Z2189⟩,(R u54 Z3175 54)⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5088,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1599 96),Z6368,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z7408,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3496⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5353,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1822,(R Z6749 u74 74),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z7605,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3758⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5702,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z2004,(R Z6940 u70 70),Z2004,Z2004⟩,Z2959,Z4224⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4865,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z6136,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R Z7193 u74 74),Z2232,Z2232⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u9 Z625 9),Z5185,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1651 96),Z6422,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z7454,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3564⟩,⟨⟨Z941,Z5404,Z941,Z941⟩,⟨Z1856,Z6787,Z1856,Z1856⟩,⟨Z2668,Z7766,Z2668,Z2668⟩,Z3800⟩,⟨⟨(R Z1173 u55 55),Z5813,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2038 48),(R Z6994 u70 70),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2994 u121 121),Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1238 96),Z5978,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2095,(R Z7046 u74 74),Z2095,Z2095⟩,(R Z3047 u121 121)⟩,⟨⟨Z375,Z4951,Z375,Z375⟩,⟨(R u32 Z1520 32),Z6296,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R Z7225 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3380⟩,⟨⟨Z695,Z5267,Z695,Z695⟩,⟨Z1751,Z6578,Z1751,Z1751⟩,⟨(R u112 Z2478 112),Z7499,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3639⟩,⟨⟨Z1002,Z5472,Z1002,Z1002⟩,⟨(R Z1918 u117 117),Z6866,(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R u119 Z2819 119),Z3861⟩⟩,⟨⟨⟨Z181,Z4800,Z181,Z181⟩,⟨(R Z1330 u25 25),(R Z6048 u70 70),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2162,Z7089,Z2162,Z2162⟩,Z3101⟩,⟨⟨(R u9 Z466 9),Z5059,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1560 96),Z6340,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2334,(R Z7272 u74 74),Z2334,Z2334⟩,Z3454⟩,⟨⟨Z774,Z5322,Z774,Z774⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6717 u70 70),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),Z7550,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3684⟩,⟨⟨Z1037,Z5548,Z1037,Z1037⟩,⟨(R (R Z1973 u70 70) u118 118),(R (R Z6908 u70 70) u74 74),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,(R u119 Z2873 119),Z3984⟩⟩,⟨⟨⟨Z262,Z4821,Z262,Z262⟩,⟨(R u75 Z1396 75),(R Z6092 u70 70),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2203,Z7145,Z2203,Z2203⟩,(R u125 Z3191 125)⟩,⟨⟨Z581,Z5095,Z581,Z581⟩,⟨(R u96 Z1604 96),Z6374,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z7415,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3503⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5368,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,(R Z6755 u74 74),Z1834,Z1834⟩,⟨Z2645,Z7615,Z2645,Z2645⟩,Z3762⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5727,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z2014,(R Z6949 u70 70),Z2014,Z2014⟩,(R Z2970 u50 50),Z4280⟩⟩,⟨⟨⟨Z340,Z4877,Z340,Z340⟩,⟨(R u96 Z1440 96),Z6146,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,(R Z7199 u74 74),Z2242,Z2242⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z634,Z5198,Z634,Z634⟩,⟨(R u96 Z1655 96),Z6438,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z7461,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3589⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5420,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1860,Z6796,Z1860,Z1860⟩,⟨Z2674,Z7776,Z2674,Z2674⟩,Z3816⟩,⟨⟨(R u119 Z1192 119),Z5857,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2048 48),(R Z7001 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2999,Z4738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4751,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1206 32),Z5895,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2067 112),(R Z7016 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3009⟩,⟨⟨Z347,Z4904,Z347,Z347⟩,⟨(R u96 Z1451 96),(R Z6178 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R Z7207 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3328⟩,⟨⟨Z660,Z5215,Z660,Z660⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6534,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2435 112),Z7471,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3613⟩,⟨⟨(R Z984 u81 81),Z5426,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1869,Z6809,Z1869,Z1869⟩,⟨Z2679,Z7820,Z2679,Z2679⟩,Z3830⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4779,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1247 96),Z6006,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7069,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3054⟩,⟨⟨Z386,Z4957,Z386,Z386⟩,⟨(R u32 Z1531 32),Z6313,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,(R Z7254 u74 74),Z2306,Z2306⟩,Z3394⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5288,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1759,Z6604,Z1759,Z1759⟩,⟨(R u112 Z2483 112),Z7529,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3647⟩,⟨⟨Z1017,Z5480,Z1017,Z1017⟩,⟨(R u54 Z1927 54),(R Z6888 u70 70),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u119 Z2831 119),Z3874⟩⟩,⟨⟨⟨Z188,Z4806,Z188,Z188⟩,⟨(R u89 Z1340 89),(R Z6066 u70 70),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2170,Z7101,Z2170,Z2170⟩,(R u125 Z3141 125)⟩,⟨⟨Z478,Z5066,Z478,Z478⟩,⟨(R u32 Z1576 32),Z6349,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2343,(R Z7290 u74 74),Z2343,Z2343⟩,Z3465⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5333,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1813,(R Z6728 u70 70),Z1813,Z1813⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7594,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3710⟩,⟨⟨(R u21 Z1044 21),Z5585,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1978,(R (R Z6915 u70 70) u74 74),Z1978,Z1978⟩,(R u49 Z2901 49),Z4060⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4837,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1401 89),Z6111,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u75 Z2224 75),Z7155,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u125 (R u119 Z3248 119) 125)⟩,⟨⟨(R u75 Z600 75),Z5107,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1642 32),Z6380,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z7444,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3517⟩,⟨⟨Z929,Z5377,Z929,Z929⟩,⟨Z1847,(R Z6762 u74 74),Z1847,Z1847⟩,⟨(R (R Z2650 u50 50) u51 51),Z7734,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3769⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5746,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u119 Z2020 119),(R Z6961 u70 70),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2986,Z4432⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4758,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u32 Z1218 32),(R Z5962 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R Z7034 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3020 u51 51)⟩,⟨⟨Z351,Z4933,Z351,Z351⟩,⟨Z1466,(R Z6205 u74 74),Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R Z7213 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3339⟩,⟨⟨(R Z669 u73 73),Z5230,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1723,Z6546,Z1723,Z1723⟩,⟨(R u48 Z2471 48),Z7486,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3617⟩,⟨⟨Z989,Z5453,Z989,Z989⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6841,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u54 Z2750 54),Z3847⟩⟩,⟨⟨⟨Z159,Z4785,Z159,Z159⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6022,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2144,Z7076,Z2144,Z2144⟩,Z3075⟩,⟨⟨(R Z405 u70 70),Z4971,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1546 96),Z6320,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2319 u61 61),(R Z7259 u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3432⟩,⟨⟨(R Z745 u11 11),Z5309,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1763,Z6624,Z1763,Z1763⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7536,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3656⟩,⟨⟨Z1027,Z5505,Z1027,Z1027⟩,⟨(R u54 Z1934 54),(R Z6895 u70 70),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u119 (R Z2835 u117 117) 119),Z3880⟩⟩,⟨⟨⟨Z192,Z4813,Z192,Z192⟩,⟨Z1360,(R Z6074 u70 70),Z1360,Z1360⟩,⟨(R Z2186 u74 74),Z7129,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u125 (R (R Z3156 u117 117) u121 121) 125)⟩,⟨⟨(R u75 Z557 75),Z5073,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1580 32),Z6365,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),Z7403,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3491⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5345,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z6738,Z1818,Z1818⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7599,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3738⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5658,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1992,(R Z6937 u70 70),Z1992,Z1992⟩,Z2952,Z4128⟩⟩,⟨⟨⟨Z310,Z4859,Z310,Z310⟩,⟨(R u32 Z1420 32),Z6120,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,(R Z7188 u74 74),Z2229,Z2229⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z621,Z5147,Z621,Z621⟩,⟨(R u96 Z1648 96),Z6416,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z7450,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3525⟩,⟨⟨(R Z933 u81 81),Z5396,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1852,Z6784,Z1852,Z1852⟩,⟨Z2665,Z7748,Z2665,Z2665⟩,Z3793⟩,⟨⟨(R u21 Z1149 21),Z5776,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2030,(R Z6968 u70 70),Z2030,Z2030⟩,Z2990,Z4556⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u70 70) u74 74),Z4765,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R u96 Z1232 96),Z5972,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u9 Z2087 9),(R Z7043 u74 74),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3032⟩,⟨⟨Z356,Z4944,Z356,Z356⟩,⟨(R u125 (R u89 Z1499 89) 125),(R Z6224 u74 74),(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u112 Z2279 112),(R Z7220 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3373⟩,⟨⟨Z678,Z5243,Z678,Z678⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6570,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z7494,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3632⟩,⟨⟨Z993,Z5459,Z993,Z993⟩,⟨Z1901,Z6849,Z1901,Z1901⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3854⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4793,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1325,(R (R Z6036 u70 70) u74 74),Z1325,Z1325⟩,⟨Z2153,Z7085,Z2153,Z2153⟩,Z3081⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z5016,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u96 Z1556 96),Z6324,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u125 Z2329 125),(R Z7266 u74 74),(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3439⟩,⟨⟨(R Z749 u11 11),Z5318,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6713 u70 70),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z7544,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,Z3668⟩,⟨⟨Z1031,Z5529,Z1031,Z1031⟩,⟨Z1955,(R (R Z6903 u70 70) u74 74),Z1955,Z1955⟩,Z2840,Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4818,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1388 89),(R Z6080 u70 70),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2192,Z7135,Z2192,Z2192⟩,(R u54 Z3176 54)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5089,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1600 96),Z6370,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z7409,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3498⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5359,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1826,(R Z6750 u74 74),Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z7606,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩,⟨⟨(R u21 Z1101 21),Z5704,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u119 Z2006 119),(R Z6943 u70 70),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2965,Z4240⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4867,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z6138,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2233 75),(R Z7194 u74 74),(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z628,Z5186,Z628,Z628⟩,⟨(R u96 Z1652 96),Z6424,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z7455,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3566⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5405,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1857,Z6790,Z1857,Z1857⟩,⟨Z2670,Z7769,Z2670,Z2670⟩,Z3810⟩,⟨⟨Z1180,Z5816,Z1180,Z1180⟩,⟨(R u48 Z2039 48),(R Z6995 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2995 u121 121),Z4735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4775,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1241 96),Z5990,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u9 Z2096 9),(R Z7047 u74 74),(R u9 Z2096 9),(R u9 Z2096 9)⟩,(R Z3048 u121 121)⟩,⟨⟨Z377,Z4952,Z377,Z377⟩,⟨(R u32 Z1521 32),Z6297,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R Z7248 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3384⟩,⟨⟨Z697,Z5269,Z697,Z697⟩,⟨Z1752,Z6580,Z1752,Z1752⟩,⟨(R u112 Z2479 112),Z7522,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3641⟩,⟨⟨Z1005,Z5474,Z1005,Z1005⟩,⟨(R Z1920 u117 117),Z6867,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u119 Z2821 119),Z3862⟩⟩,⟨⟨⟨Z182,Z4802,Z182,Z182⟩,⟨Z1333,(R Z6050 u70 70),Z1333,Z1333⟩,⟨Z2164,Z7092,Z2164,Z2164⟩,Z3103⟩,⟨⟨(R u9 Z469 9),Z5060,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1561 96),Z6341,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 Z2335 125),(R Z7275 u74 74),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3456⟩,⟨⟨Z777,Z5326,Z777,Z777⟩,⟨Z1796,(R Z6718 u70 70),Z1796,Z1796⟩,⟨(R u113 Z2556 113),Z7564,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3686⟩,⟨⟨Z1038,Z5561,Z1038,Z1038⟩,⟨(R (R Z1974 u70 70) u118 118),(R (R Z6909 u70 70) u74 74),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,(R u119 Z2876 119),Z3988⟩⟩,⟨⟨⟨Z263,Z4825,Z263,Z263⟩,⟨(R u89 Z1397 89),(R Z6094 u70 70),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2206,Z7146,Z2206,Z2206⟩,(R Z3210 u118 118)⟩,⟨⟨(R Z588 u11 11),Z5098,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1605 96),Z6375,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z7416,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3505⟩,⟨⟨Z920,Z5373,Z920,Z920⟩,⟨Z1840,(R Z6756 u74 74),Z1840,Z1840⟩,⟨Z2646,Z7616,Z2646,Z2646⟩,Z3763⟩,⟨⟨(R u54 Z1114 54),Z5733,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u119 Z2015 119),(R Z6950 u70 70),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z2971 u50 50),Z4288⟩⟩,⟨⟨⟨Z342,Z4878,Z342,Z342⟩,⟨(R u96 Z1444 96),Z6161,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R Z7200 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3318⟩,⟨⟨(R u9 Z637 9),Z5200,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1656 96),Z6440,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z7462,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3591⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5421,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1865,Z6797,Z1865,Z1865⟩,⟨Z2675,Z7779,Z2675,Z2675⟩,Z3817⟩,⟨⟨(R u119 Z1193 119),Z5859,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2050 48),(R Z7002 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3002,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4753,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1209 32),(R Z5954 u70 70),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),(R Z7019 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3012⟩,⟨⟨Z348,Z4906,Z348,Z348⟩,⟨(R u96 Z1452 96),(R Z6182 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z7208 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3331⟩,⟨⟨(R Z665 u73 73),Z5219,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6535,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),Z7472,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3614⟩,⟨⟨(R Z985 u81 81),Z5433,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1870,Z6810,Z1870,Z1870⟩,⟨Z2680,Z7821,Z2680,Z2680⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4780,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1250,Z6008,Z1250,Z1250⟩,⟨(R (R Z2134 u73 73) u121 121),Z7072,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3055⟩,⟨⟨Z389,Z4959,Z389,Z389⟩,⟨(R u32 Z1532 32),Z6314,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,(R Z7255 u74 74),Z2313,Z2313⟩,Z3397⟩,⟨⟨Z738,Z5290,Z738,Z738⟩,⟨Z1760,Z6606,Z1760,Z1760⟩,⟨(R u112 Z2484 112),Z7531,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3649⟩,⟨⟨Z1018,Z5481,Z1018,Z1018⟩,⟨(R u54 Z1930 54),(R Z6891 u70 70),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u119 Z2832 119),Z3875⟩⟩,⟨⟨⟨Z189,Z4807,Z189,Z189⟩,⟨(R u89 Z1342 89),(R Z6070 u70 70),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2176,Z7104,Z2176,Z2176⟩,(R u125 Z3147 125)⟩,⟨⟨(R u75 Z544 75),Z5068,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1577 32),Z6350,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),Z7398,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5338,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1814,(R Z6731 u74 74),Z1814,Z1814⟩,⟨(R u113 Z2603 113),Z7595,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3715⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5603,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1981,(R Z6932 u70 70),Z1981,Z1981⟩,(R u49 Z2907 49),Z4084⟩⟩,⟨⟨⟨Z300,Z4839,Z300,Z300⟩,⟨(R u89 (R u75 Z1402 75) 89),Z6112,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2226,Z7156,Z2226,Z2226⟩,(R u125 (R u119 Z3251 119) 125)⟩,⟨⟨(R Z617 u74 74),Z5109,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1643 96),Z6409,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),Z7445,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3519⟩,⟨⟨(R Z930 u81 81),Z5381,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1848,Z6779,Z1848,Z1848⟩,⟨(R (R Z2651 u50 50) u51 51),Z7738,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3771⟩,⟨⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5749,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u119 Z2022 119),(R Z6962 u70 70),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2987,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1219 32),(R Z5964 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R Z7038 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3021 u51 51)⟩,⟨⟨Z352,Z4937,Z352,Z352⟩,⟨(R u21 Z1474 21),(R Z6206 u74 74),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2273 112),(R Z7217 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3351⟩,⟨⟨(R Z670 u73 73),Z5231,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6548,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z7491,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3618⟩,⟨⟨Z990,Z5454,Z990,Z990⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6842,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u54 Z2754 54),Z3848⟩⟩,⟨⟨⟨Z160,Z4786,Z160,Z160⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6030 u70 70),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2145,Z7079,Z2145,Z2145⟩,Z3077⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4981,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1547 96),Z6321,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,(R Z7262 u74 74),Z2326,Z2326⟩,Z3433⟩,⟨⟨(R Z746 u11 11),Z5313,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1765,Z6630,Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z7537,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3661⟩,⟨⟨Z1028,Z5508,Z1028,Z1028⟩,⟨(R u54 Z1941 54),(R Z6898 u70 70),(R u54 Z1941 54),(R u54 Z1941 54)⟩,(R u119 (R Z2836 u117 117) 119),Z3881⟩⟩,⟨⟨⟨Z193,Z4815,Z193,Z193⟩,⟨Z1369,(R Z6075 u70 70),Z1369,Z1369⟩,⟨(R Z2187 u74 74),Z7130,(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩,⟨⟨(R u75 Z558 75),Z5078,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1581 32),Z6366,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),Z7404,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3493⟩,⟨⟨Z883,Z5346,Z883,Z883⟩,⟨Z1820,Z6741,Z1820,Z1820⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7602,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3741⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5668,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1998 u55 55),(R Z6938 u70 70),(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z2956,Z4164⟩⟩,⟨⟨⟨Z320,Z4860,Z320,Z320⟩,⟨(R u32 Z1424 32),Z6130,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2230 75),(R Z7189 u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z622,Z5148,Z622,Z622⟩,⟨(R u96 Z1649 96),Z6418,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z7451,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3536⟩,⟨⟨(R Z934 u81 81),Z5397,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1853,Z6785,Z1853,Z1853⟩,⟨Z2666,Z7751,Z2666,Z2666⟩,Z3794⟩,⟨⟨(R u21 Z1159 21),Z5785,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2032 48),(R Z6969 u70 70),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2991,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1235 96),Z5973,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u9 Z2090 9),(R Z7044 u74 74),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3035⟩,⟨⟨Z357,Z4945,Z357,Z357⟩,⟨(R u125 (R u89 Z1505 89) 125),(R Z6228 u74 74),(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u112 Z2280 112),(R Z7221 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3375⟩,⟨⟨Z679,Z5248,Z679,Z679⟩,⟨Z1749,Z6572,Z1749,Z1749⟩,⟨(R u112 Z2476 112),Z7495,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3633⟩,⟨⟨Z998,Z5464,Z998,Z998⟩,⟨Z1906,Z6856,Z1906,Z1906⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3855⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4798,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1327,(R Z6042 u70 70),Z1327,Z1327⟩,⟨Z2156,Z7086,Z2156,Z2156⟩,Z3099⟩,⟨⟨(R u9 Z460 9),Z5053,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1557 96),Z6326,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,(R Z7269 u74 74),Z2332,Z2332⟩,Z3451⟩,⟨⟨(R u75 Z761 75),Z5320,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6714 u70 70) u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2550 113),Z7546,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3670⟩,⟨⟨Z1034,Z5537,Z1034,Z1034⟩,⟨(R Z1971 u118 118),(R (R Z6904 u70 70) u74 74),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z2865 u55 55),Z3886⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4819,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u89 (R u75 Z1389 75) 89),(R Z6089 u70 70),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2197,Z7138,Z2197,Z2197⟩,(R Z3181 u61 61)⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5092,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1601 96),Z6372,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),Z7413,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3500⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5360,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1827,(R Z6751 u74 74),Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z7610,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3760⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5707,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u119 Z2009 119),(R Z6944 u70 70),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R Z2967 u50 50),Z4264⟩⟩,⟨⟨⟨Z328,Z4868,Z328,Z328⟩,⟨(R u32 Z1431 32),Z6140,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2235 75),(R Z7195 u74 74),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u9 Z630 9),Z5189,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1653 96),Z6426,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z7458,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3570⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5414,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1858,Z6791,Z1858,Z1858⟩,⟨Z2671,Z7770,Z2671,Z2671⟩,Z3811⟩,⟨⟨(R u119 Z1181 119),Z5834,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2045 48),(R Z6998 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2996 u121 121),Z4736⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4776,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u96 Z1242 96),Z5994,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2102 9),(R Z7050 u74 74),(R u9 Z2102 9),(R u9 Z2102 9)⟩,(R Z3049 u121 121)⟩,⟨⟨Z378,Z4953,Z378,Z378⟩,⟨(R u32 Z1522 32),Z6298,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z7249 u74 74),Z2295,Z2295⟩,Z3385⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5274,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1755,Z6592,Z1755,Z1755⟩,⟨(R u112 Z2480 112),Z7524,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3642⟩,⟨⟨Z1014,Z5476,Z1014,Z1014⟩,⟨(R Z1922 u117 117),(R (R Z6884 u70 70) u74 74),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u119 Z2822 119),Z3866⟩⟩,⟨⟨⟨Z184,Z4803,Z184,Z184⟩,⟨(R u89 Z1335 89),(R Z6052 u70 70),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2165,Z7097,Z2165,Z2165⟩,Z3104⟩,⟨⟨Z471,Z5062,Z471,Z471⟩,⟨(R u32 Z1573 32),Z6342,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 Z2338 125),(R Z7276 u74 74),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5327,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1797,(R Z6721 u70 70),Z1797,Z1797⟩,⟨(R u113 Z2557 113),Z7588,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3697⟩,⟨⟨Z1039,Z5574,Z1039,Z1039⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z6910 u70 70) u74 74),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,Z2885,Z4012⟩⟩,⟨⟨⟨Z267,Z4828,Z267,Z267⟩,⟨(R u89 (R u75 Z1398 75) 89),(R Z6102 u74 74),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2217,Z7149,Z2217,Z2217⟩,Z3211⟩,⟨⟨(R Z590 u11 11),Z5100,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1606 96),Z6376,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z7417,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3506⟩,⟨⟨Z923,Z5374,Z923,Z923⟩,⟨Z1844,(R Z6757 u74 74),Z1844,Z1844⟩,⟨Z2647,Z7621,Z2647,Z2647⟩,Z3764⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5743,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z2016,(R Z6952 u70 70),Z2016,Z2016⟩,Z2983,Z4332⟩⟩,⟨⟨⟨Z344,Z4883,Z344,Z344⟩,⟨(R u96 Z1445 96),Z6162,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R Z7202 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3320⟩,⟨⟨Z647,Z5206,Z647,Z647⟩,⟨(R u96 Z1657 96),Z6442,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z7465,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3594⟩,⟨⟨Z967,Z5422,Z967,Z967⟩,⟨Z1866,Z6798,Z1866,Z1866⟩,⟨Z2676,Z7797,Z2676,Z2676⟩,Z3823⟩,⟨⟨(R u119 Z1194 119),Z5865,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2058 112),(R Z7003 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3003,Z4744⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25291 ok25291)
