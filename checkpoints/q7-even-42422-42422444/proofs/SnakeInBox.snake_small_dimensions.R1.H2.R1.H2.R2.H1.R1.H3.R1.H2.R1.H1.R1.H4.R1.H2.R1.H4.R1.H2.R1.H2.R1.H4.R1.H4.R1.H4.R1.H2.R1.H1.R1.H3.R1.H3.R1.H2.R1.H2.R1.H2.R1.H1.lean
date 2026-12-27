import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s33942 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3195205) (lf 2113540) (lf 2113540)) (node (lf 11611234469) (lf 8855211866882985787432) (lf 11611234469) (lf 11611234469)) (node (lf 121509793849541) (lf 747686058896179222) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789388489) (lf 8560172033800502018062) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 8043618181331607306286) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 1157536166317735978) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735727) (lf 1071938082960162836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 828750302635278484) (lf 9372062961325334003728) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12685107381) (lf 8855355999663247949896) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 129751902421006) (lf 8120901657) (lf 8120901657)) (node (lf 1153058409375531192) (lf 945840591928442906) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1315079681447600132) (lf 9371846795140289593372) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117111478853765) (lf 17248239642) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587355) (lf 108864805060676) (lf 17114587355) (lf 17114587355)) (node (lf 3408145) (lf 8781541985277836836906) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810447) (lf 7527172394363048755240) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556295) (lf 882794047985975322) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 8707908115977032499214) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090458612408334) (lf 900827138327379996) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1564855) (lf 8855392014166615818286) (lf 1564855) (lf 1564855)) (node (lf 64327403610181) (lf 945863684692525124) (lf 64327403610181) (lf 64327403610181)) (node (lf 111225898279995991998988336) (lf 7231889371298733047830) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 981871590655615114) (lf 8043618169236979400728) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228243487) (lf 8855365009061525962828) (lf 4228243487) (lf 4228243487)) (node (lf 50033349713947) (lf 90170020102166) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025498824900668) (lf 7748398213060121411620) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 100617059377319) (lf 6862945487022662680606) (lf 100617059377319) (lf 100617059377319)) (node (lf 118210990497927) (lf 14094180434) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827033) (lf 130855440597066) (lf 1827033) (lf 1827033)) (node (lf 3277083) (lf 7453376426261984362564) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 9372026945722454507560) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 765702107411333156) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639757) (lf 6125057704176870785044) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525703317) (lf 1144024269602144328) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622839) (lf 8043618184630142189620) (lf 16711622839) (lf 16711622839)) (node (lf 990909030104334484) (lf 141300532674630) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389599349) (lf 6272631660065350516762) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636696870935) (lf 7822131141761518780444) (lf 34636696870935) (lf 34636696870935)) (node (lf 499769) (lf 8043744299713359953998) (lf 499769) (lf 499769)) (node (lf 8191345281055680184474) (lf 115459056353306) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17114718399) (lf 8781596025174830497828) (lf 17114718399) (lf 17114718399))) (node (node (lf 10920940896786848227364) (lf 9371765731446508404766) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 128106595147973) (lf 747686058359308302) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876163) (lf 8559955861018387841038) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 8781713136357328388164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13758734469) (lf 3309935) (lf 13758734469) (lf 13758734469)) (node (lf 16174686381) (lf 9371864818334892130348) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 891803996489564198) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368015970476) (lf 7305793440084505690132) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615582834823) (lf 9371657637358869921808) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819325083) (lf 9371900852629469298742) (lf 12819325083) (lf 12819325083)) (node (lf 14967038163) (lf 1157554862176436328) (lf 14967038163) (lf 14967038163)) (node (lf 17114652855) (lf 8781415875692177211418) (lf 17114652855) (lf 17114652855))) (node (node (lf 8191210140627843104910) (lf 8043564128240474112028) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105521) (lf 9372081016405773746266) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 107763280150566) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 8707773021182350671910) (lf 3260675) (lf 3260675))) (node (node (lf 1342104577880981547) (lf 8043708244528061857822) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410416455883) (lf 1071945231530573838) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958119) (lf 8560027918612425900046) (lf 1958119) (lf 1958119)) (node (lf 3522861) (lf 8560235117180634153034) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 15906218155) (lf 7600842277067709333544) (lf 15906218155) (lf 15906218155)) (node (lf 15906480331) (lf 1157532866440626198) (lf 15906480331) (lf 15906480331)) (node (lf 136905372803273) (lf 7748524301755060109326) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113811198697611) (lf 3441021) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685058197) (lf 9371846805035894243374) (lf 12685058197) (lf 12685058197)) (node (lf 6107603027) (lf 1157540564364312618) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452463) (lf 7231862349700968775702) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 32437673631771) (lf 7379400274593406222360) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 8855365006862502707272) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 84672327663636) (lf 14564384921) (lf 14564384921)) (node (lf 17114685659) (lf 8781713113267584204826) (lf 17114685659) (lf 17114685659))) (node (node (lf 125906229469349) (lf 8043735265026314502172) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 17248337958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 129755526299716) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 8781559999676346351658) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 9150485872852442087464) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330887) (lf 909815645750247450) (lf 61029271330887) (lf 61029271330887)) (node (lf 1925323) (lf 1062927585170522126) (lf 1925323) (lf 1925323))) (node (node (lf 14026940559) (lf 981891931754414110) (lf 14026940559) (lf 14026940559)) (node (lf 12819292327) (lf 8855401021365870575662) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400518164) (lf 1157554859760517188) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107217) (lf 8560054944608236683286) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1286173) (lf 9372026936926361485336) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 8855392030659290234956) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439131) (lf 111060741341206) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980484317) (lf 7305793448880598712356) (lf 16980484317) (lf 16980484317))) (node (node (lf 127004935774343) (lf 9371720695450234617886) (lf 127004935774343) (lf 127004935774343)) (node (lf 7896134315035445444742) (lf 17248878696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810649) (lf 130855977467986) (lf 1810649) (lf 1810649)) (node (lf 3440925) (lf 8781541999571487998020) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13758505099) (lf 3473761) (lf 13758505099) (lf 13758505099)) (node (lf 3288719377) (lf 7600842279266732589100) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 891802896977936420) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057823949) (lf 6272640663966070390804) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810733705035423876) (lf 1144050657881211000) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416524441) (lf 8855355988668131672116) (lf 12416524441) (lf 12416524441)) (node (lf 48934106488855) (lf 1157554860163170378) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 8781388854094412939290) (lf 8389566517) (lf 8389566517))) (node (node (lf 52231030431771) (lf 9150296715071022415900) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564861) (lf 9372062995410194464846) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 10335715354) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 1071946879053185060) (lf 1056889) (lf 1056889))) (node (node (lf 128104984289447) (lf 7822257243650597011486) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906181) (lf 882794047180668942) (lf 128107668906181) (lf 128107668906181)) (node (lf 128658297356482) (lf 6272568603073497448462) (lf 128658297356482) (lf 128658297356482)) (node (lf 3424553) (lf 8560199086184591867974) (lf 3424553) (lf 3424553)))) (node (node (node (lf 918828891648376964) (lf 3457393) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 12550856885) (lf 9371900847131911159852) (lf 12550856885) (lf 12550856885)) (node (lf 7583965257) (lf 945847192018108454) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574799) (lf 882786898610257940) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118208171532423) (lf 6715398548333900709904) (lf 118208171532423) (lf 118208171532423)) (node (lf 1532075) (lf 9372080996614564446262) (lf 1532075) (lf 1532075)) (node (lf 14430134423) (lf 1157555961956515948) (lf 14430134423) (lf 14430134423)) (node (lf 139654621610166) (lf 8560172040397571784730) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 270365) (lf 9371765730346996776988) (lf 270365) (lf 270365)) (node (lf 1630403) (lf 9372081032898448162936) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 127554489745446) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 8707908129171172032550) (lf 3326211) (lf 3326211))) (node (node (lf 102816082665643) (lf 9371873817837565493278) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 725164212334313492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1892519) (lf 7231871352502177021966) (lf 1892519) (lf 1892519)) (node (lf 3522871) (lf 8781695125257353756746) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 12684992677) (lf 9297942731852075089960) (lf 12684992677) (lf 12684992677)) (node (lf 14832738501) (lf 1062938032812687382) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579048063176) (lf 7748542316153569624078) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 6420178585566483398790) (lf 3359103) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437260579666835849238) (lf 9371864819434403758126) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 981902380739748034) (lf 1157555957527330858) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9372026984762366017710) (lf 8560027923010472411158) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1270064574955225115) (lf 6862900447727854010392) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091053) (lf 8855401035659521736776) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 107762072190996) (lf 16711885001) (lf 16711885001)) (node (lf 139654890078426) (lf 7231871364596804927524) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 1026915284316102788) (lf 9150566931048665137180) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1468220762757857351) (lf 17248583748) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778329) (lf 115462009143366) (lf 778329) (lf 778329)) (node (lf 3277079) (lf 8781596028473365381162) (lf 3277079) (lf 3277079)))) (node (node (node (lf 891803995751956615) (lf 3277139) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 131403384971431) (lf 9298077839840896450600) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929432590) (lf 945840592800858138) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 8559964871516177481748) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004497941) (lf 954870335063883822) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 9298140893534214635566) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785941) (lf 909835987185123398) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507191877809) (lf 8781532967083465801750) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10478164998020239958036) (lf 6346391615862070296604) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12819292319) (lf 8855419052257054507084) (lf 12819292319) (lf 12819292319)) (node (lf 14967070931) (lf 130851950936086) (lf 14967070931) (lf 14967070931)) (node (lf 1720445434923434078) (lf 7748524313849688014884) (lf 1720445434923434078) (lf 1720445434923434078))) (node (node (lf 1035923583082487942) (lf 7600842271570151194654) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 17248927854) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 15570206824) (lf 1777873) (lf 1777873)) (node (lf 3408159) (lf 8707773037675025088580) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10537279621) (lf 3178857) (lf 10537279621) (lf 10537279621)) (node (lf 7583703081) (lf 9371765739143089799212) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 1157554857613033508) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 8781397857995132813332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 6420169578360718196752) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 9372026952319524274228) (lf 34638576050203) (lf 34638576050203)) (node (lf 12617996333166656798742) (lf 141300801110090) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 66528305913909) (lf 7748380193164053757978) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572614550798350) (lf 8043537106642709839900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 9372081013107238862932) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 108862657576996) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 8707628905994274553894) (lf 2105593) (lf 2105593))) (node (node (lf 8560118009301034123428) (lf 9150422816960100646942) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874296258756) (lf 909815644944941070) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676933) (lf 7748326143371455447054) (lf 15906676933) (lf 15906676933)) (node (lf 3195179) (lf 8560235114981610897478) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 1523892) (lf 9150666019036560490540) (lf 1523892) (lf 1523892)) (node (lf 14027448521) (lf 1071947981584711718) (lf 14027448521) (lf 14027448521)) (node (lf 1648386740367253582) (lf 8707773011286746021908) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 963857191877664902) (lf 9371765723749927010320) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124077) (lf 8043735281518988918842) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 90169483231246) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 7748524308352129875994) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 7822257242551085383708) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 141303216980001) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 107763548586026) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 7748515309948968140842) (lf 3482023) (lf 3482023))) (node (node (lf 1053944578930204810) (lf 8855419026968287068190) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 44535388921925) (lf 1157518572655034388) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 7305676343195658960910) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 1071967769774112842) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1220741) (lf 3539273) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 8855256902879259574312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 747686059164614682) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 909805197839646734) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7600842271574581174406) (lf 3539327) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1515703) (lf 8855364992568851546158) (lf 1515703) (lf 1515703)) (node (lf 1744981) (lf 891820489163980868) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 6272640665065582018582) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120407194837147) (lf 9371720692151699734552) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 9372026963314640552008) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 127553281785876) (lf 1794139) (lf 1794139)) (node (lf 139653681987770) (lf 8560036937906308562980) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 1324087980348211239) (lf 9372062967922403770396) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393167559) (lf 13557309514) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 13288505414) (lf 1056857) (lf 1056857)) (node (lf 3490073) (lf 1044928579823796266) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1663115) (lf 3359063) (lf 1663115) (lf 1663115)) (node (lf 131403384938639) (lf 8855401018067335692328) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 88521021751322) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441600868428) (lf 7305604288900155785236) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 46732801187861) (lf 927851487487967304) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 9298276001523035996206) (lf 8120639513) (lf 8120639513)) (node (lf 990910679573217476) (lf 1157552660871446598) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445818464107209818288) (lf 891795197376643094) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14832345237) (lf 6862900449926877265948) (lf 14832345237) (lf 14832345237)) (node (lf 17114325151) (lf 9372026965513663807564) (lf 17114325151) (lf 17114325151)) (node (lf 14698569931) (lf 93468823470106) (lf 14698569931) (lf 14698569931)) (node (lf 2089183) (lf 891802893958037540) (lf 2089183) (lf 2089183))) (node (node (lf 26940786663461) (lf 7600869293167915466782) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098593321030) (lf 1157507577135939598) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1712289) (lf 6051198666989325418510) (lf 1712289) (lf 1712289)) (node (lf 3309861) (lf 8707809066472044118084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13758603409) (lf 3244397) (lf 13758603409) (lf 13758603409)) (node (lf 11879702673) (lf 9371846803936382615596) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 765703206922960934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127393965) (lf 7748398204264028389396) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1252047979033116695) (lf 6420178585559972954128) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107355) (lf 8855337975369133785142) (lf 12685107355) (lf 12685107355)) (node (lf 14564384967) (lf 1071972168693039186) (lf 14564384967) (lf 14564384967)) (node (lf 17114800311) (lf 7305676349792728727578) (lf 17114800311) (lf 17114800311))) (node (node (lf 122606218076303) (lf 9297933718055750565916) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515697) (lf 9372081014206750490710) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 129753378816036) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 8781532975879558823974) (lf 3195139) (lf 3195139))) (node (node (lf 1044936280432255140) (lf 8043681222930297585694) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 50033081294923) (lf 1044923633766301710) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 7231862345302922264590) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 8781695123058330501190) (lf 3326251) (lf 3326251)))) (node (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325524299813) (lf 9372080991117006307372) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948557) (lf 1157532867782803498) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735787) (lf 8781695095570539806740) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330428900450345598996) (lf 9371864802941729341456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107765) (lf 9371927876426256826426) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 108861181181966) (lf 8120901717) (lf 8120901717)) (node (lf 13872528070709319761976) (lf 891797396399898650) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 24741763391493) (lf 9150422815860589019164) (lf 24741763391493) (lf 24741763391493)) (node (lf 1459212463588810756) (lf 10805739540) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6375989279) (lf 127554758180906) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 7453376411968333201450) (lf 3211535) (lf 3211535))) (node (node (lf 59926403964965) (lf 9372026940224896368670) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285802504266) (lf 1157540562887917588) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1621361843598065704) (lf 8781415869095107444750) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506497) (lf 1071972167820623954) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 9150359772062875484200) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 1157516373765963798) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899593) (lf 8707745986390446866446) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416622757) (lf 7600959373956556062766) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 945849385739436065) (lf 1728595) (lf 1728595)) (node (lf 132507191861423) (lf 6051225692985136201750) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 972878685320454294) (lf 9372080975723843518480) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107373) (lf 9150503904843137646664) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 130851414065166) (lf 14564384981) (lf 14564384981)) (node (lf 17114833115) (lf 8707908122574102265882) (lf 17114833115) (lf 17114833115))) (node (node (lf 99517413531813) (lf 8043699236229295472668) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 11007172644) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 111063828348996) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 891806192492920874) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (node (lf 34637770711055) (lf 7600959370658021179432) (lf 34637770711055) (lf 34637770711055)) (node (lf 43435743043599) (lf 1157532866709061658) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958123) (lf 8781695092272004923406) (lf 1958123) (lf 1958123))) (node (node (lf 10035389090458612408334) (lf 981891931620196380) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12282290327) (lf 9150539919346505515054) (lf 12282290327) (lf 12282290327)) (node (lf 64327672045637) (lf 1157540566109143108) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225898279995991730552880) (lf 7305676347593705472022) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 981886983952629915) (lf 7822320290746845429784) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341871) (lf 9150512914241415659596) (lf 8523341871) (lf 8523341871)) (node (lf 12765570287955625000986) (lf 93468555034646) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 14020102025498824769596) (lf 8560054952304818077732) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 96218610196615) (lf 8043537107742221467678) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007083520135) (lf 14093918290) (lf 127007083520135) (lf 127007083520135)) (node (lf 1827025) (lf 13556940874) (lf 1827025) (lf 1827025)) (node (lf 3293467) (lf 7748524331441874059332) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13624369291) (lf 3375457) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 9372062974519473537064) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 1157518573728776228) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127639725) (lf 7231862348601457147924) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190661) (lf 954875284275494988) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622761) (lf 7527172400960118521908) (lf 12416622761) (lf 12416622761)) (node (lf 990910679573102740) (lf 945866983227408458) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121131093) (lf 7305649328194964455450) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915351) (lf 7895918118056491204636) (lf 52228882915351) (lf 52228882915351)) (node (lf 499761) (lf 9150666037728258162766) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 127553684439066) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 945846089486581796) (lf 2105473) (lf 2105473))) (node (node (lf 97318121824421) (lf 7379535385880762466334) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 1157516373229092878) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925351) (lf 8781316789903305113614) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 1062957271984472132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13758734493) (lf 3342703) (lf 13758734493) (lf 13758734493)) (node (lf 11879653521) (lf 8855364991469339918380) (lf 11879653521) (lf 11879653521)) (node (lf 5436448841) (lf 1157533967026012198) (lf 5436448841) (lf 5436448841)) (node (lf 9298226494919463764140) (lf 7748515297854340235284) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118207768879239) (lf 6346436645261274316816) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564859) (lf 9150666024534118629430) (lf 1564859) (lf 1564859)) (node (lf 122609976631447) (lf 1157555961688080488) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114521783) (lf 765696606833295386) (lf 17114521783) (lf 17114521783))) (node (node (lf 8191210140627843072142) (lf 6862999529118679597084) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105505) (lf 9298276037806919712880) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 108862791794726) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 8781559997477323096102) (lf 3285391) (lf 3285391))) (node (node (lf 163830319906859) (lf 8855364983772758523934) (lf 163830319906859) (lf 163830319906859)) (node (lf 120410282221707) (lf 1157555955648282638) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911047) (lf 8707601871202370748430) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 8707809069770579001418) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 11879686309) (lf 7895990182247599030312) (lf 11879686309) (lf 11879686309)) (node (lf 130306155323589) (lf 1157533965952270358) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803241) (lf 8560181040999756775438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96217938911367) (lf 3473789) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148056213) (lf 7600977388355065577518) (lf 12148056213) (lf 12148056213)) (node (lf 6107619411) (lf 1157552658992398378) (lf 6107619411) (lf 6107619411)) (node (lf 131407143362735) (lf 7305649325995941199894) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 50029859676187) (lf 8043483061248158040088) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 9150512912042392404040) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 90169885884436) (lf 14564368585) (lf 14564368585)) (node (lf 17114685627) (lf 1062934182240288794) (lf 17114685627) (lf 17114685627))) (node (node (lf 125906229502117) (lf 9371900838335818137628) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 11409825834) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587343) (lf 130855037943876) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 909820591002435626) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221927) (lf 9298059825442386935848) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 1157536165243994138) (lf 61028197523471) (lf 61028197523471)) (node (lf 1925291) (lf 1071934784425279502) (lf 1925291) (lf 1925291))) (node (node (lf 936845490254913678) (lf 900827139132686376) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12282290327) (lf 9150548926545760272430) (lf 12282290327) (lf 12282290327)) (node (lf 119311307530437) (lf 1157555959272161348) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107185) (lf 8707628897198181531670) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 33537051025429) (lf 9372062965723380514840) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325087) (lf 9150539935839179931724) (lf 12819325087) (lf 12819325087)) (node (lf 14832853195) (lf 115458787917846) (lf 14832853195) (lf 14832853195)) (node (lf 16980484285) (lf 7748515306650433257508) (lf 16980484285) (lf 16980484285))) (node (node (lf 100617059360903) (lf 6715398556030482104350) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486430125394151096454) (lf 15839010924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810641) (lf 14093811794) (lf 1810641) (lf 1810641)) (node (lf 3473693) (lf 891820486144081988) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11611119755) (lf 3490145) (lf 11611119755) (lf 11611119755)) (node (lf 3288702993) (lf 8855220876281263800364) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 1157533966891794468) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823917) (lf 7231871355800711905300) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954848893111279748) (lf 1144052856904466556) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16711622825) (lf 9371864822732938641460) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 1071967772794011722) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852433461) (lf 738675009069023258) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636696838159) (lf 9297870667660967264284) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564857) (lf 9372081009808703979598) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 91270471270436) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 7231889380094826070054) (lf 1056881) (lf 1056881))) (node (node (lf 128104984289445) (lf 7896044219945569435678) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 1157532865903755278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 7231799294908138962958) (lf 15906709733) (lf 15906709733)) (node (lf 3506473) (lf 8707773038774536716358) (lf 3506473) (lf 3506473)))) (node (node (node (lf 918828892453732490) (lf 3482023) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 12483739828) (lf 9371909854331165917228) (lf 12483739828) (lf 12483739828)) (node (lf 5436416017) (lf 1157540564095877158) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574767) (lf 7748524305053594992660) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782210711) (lf 7379481334988652527632) (lf 118209782210711) (lf 118209782210711)) (node (lf 1532059) (lf 8043681238323460374586) (lf 1532059) (lf 1532059)) (node (lf 14967038151) (lf 141303082811500) (lf 14967038151) (lf 14967038151)) (node (lf 139654621479094) (lf 8707745992987516633114) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 270361) (lf 7379535384781250838556) (lf 270361) (lf 270361)) (node (lf 1663171) (lf 2105377) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 129753513033766) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 8781713119864653971494) (lf 3350935) (lf 3350935))) (node (node (lf 129205167038635) (lf 8043735266125826129950) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 747686058761961492) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15503777959) (lf 7453232281387094294542) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 1044946172009840714) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 9371729708147047514152) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480325) (lf 1157555956185153558) (lf 15906480325) (lf 15906480325)) (node (lf 9150666052579048063144) (lf 8560199055398266290190) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1396149973103861782) (lf 7822347324439237607470) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 117661972979906) (lf 93466273333281) (lf 117661972979906) (lf 117661972979906)) (node (lf 8855513644349823500462) (lf 8707601875600417259542) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1270064576834273307) (lf 7600770210677578252312) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091037) (lf 9150548940839411433544) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 108861583835156) (lf 14564270233) (lf 14564270233)) (node (lf 139654890078394) (lf 7305658340891777351716) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 1026919682362613892) (lf 9298140883638609985564) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 179225630408775) (lf 13288874054) (lf 179225630408775) (lf 179225630408775)) (node (lf 778321) (lf 127556637229126) (lf 778321) (lf 778321)) (node (lf 3375385) (lf 945849388021465130) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1171595) (lf 3293523) (lf 1171595) (lf 1171595)) (node (lf 131404458746027) (lf 9371864816135868874792) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858300615) (lf 1157552657918656538) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 675621315750838292) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 1144021519950659638) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 9150666020136072118318) (lf 8120639541) (lf 8120639541)) (node (lf 117112149942421) (lf 1157536168196784198) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856689) (lf 882787998121885718) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10537361557) (lf 6420178592157042720796) (lf 10537361557) (lf 10537361557)) (node (lf 17114325175) (lf 9298140910026889052236) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 10067279894) (lf 122610245066907) (lf 122610245066907)) (node (lf 1720445434923302974) (lf 8560181053094384680996) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1035927981128999046) (lf 7822203200455068467230) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535120453701) (lf 1319028) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 130857722298476) (lf 2105561) (lf 2105561)) (node (lf 3490079) (lf 8781560013969997512772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11611021445) (lf 3309929) (lf 11611021445) (lf 11611021445)) (node (lf 7583703057) (lf 8043618180232095678508) (lf 7583703057) (lf 7583703057)) (node (lf 8781587041621250719886) (lf 1071946882073083940) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104127590605) (lf 747678909788897300) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650343447) (lf 6862891436130552741904) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371881812010) (lf 9372062981116543303732) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 119311441748167) (lf 1157552661676752978) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 8781397861293667696666) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572614550765582) (lf 6862963500321660567580) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 9150666042126304673878) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 111061680865316) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 7305793449980110340134) (lf 2105585) (lf 2105585))) (node (node (lf 1044931881915957412) (lf 9297996769550045495326) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044953874766045382) (lf 1157536164438687758) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15906676901) (lf 8707556835206096961550) (lf 15906676901) (lf 15906676901)) (node (lf 3244331) (lf 8707809067571555745862) (lf 3244331) (lf 3244331)))) (node (node (node (lf 25840603766799) (lf 3375481) (lf 25840603766799) (lf 25840603766799)) (node (lf 1523894) (lf 9298239971626505338924) (lf 1523894) (lf 1523894)) (node (lf 16174948559) (lf 1157555957258895398) (lf 16174948559) (lf 16174948559)) (node (lf 1648386740367253550) (lf 8560235087493820203028) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 963870386419859607) (lf 8043618164838932889616) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124061) (lf 8855419042361449857082) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 91268994875406) (lf 5973401673) (lf 5973401673)) (node (lf 66528306077785) (lf 8560181047596826542106) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1319065) (lf 7896044218846057807900) (lf 1319065) (lf 1319065)) (node (lf 46734412128261) (lf 17247928353) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604055) (lf 108863060230186) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 8560172049193664806954) (lf 3514795) (lf 3514795))) (node (node (lf 1053944579064422538) (lf 9150566932148176764958) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132458688581) (lf 882794047583322132) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129453998121) (lf 7453250295785603809294) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408193) (lf 8707908153360427843666) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1351813) (lf 3162443) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 9150404808059149271080) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1157516374034399258) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960235) (lf 8560235084195285319694) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842271574514024582) (lf 900827137522073616) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639143) (lf 9150512897748741242926) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158341) (lf 1157533969039278148) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974385) (lf 7231871356900223533078) (lf 1974385) (lf 1974385))) (node (node (lf 120409073901723) (lf 7600842268271616311320) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 9298276015816687157320) (lf 8523341883) (lf 8523341883)) (node (lf 51133398212635) (lf 129752305074196) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 8707610890496253411364) (lf 2072701) (lf 2072701))) (node (node (lf 161631296618535) (lf 9372080982320913285148) (lf 161631296618535) (lf 161631296618535)) (node (lf 127007486189767) (lf 13557047370) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056849) (lf 115462277578826) (lf 1056849) (lf 1056849)) (node (lf 3522841) (lf 8781713122063677227050) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10403045515) (lf 3424599) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 9150548923247225389096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 141297579884570) (lf 131405666967695) (lf 131405666967695)) (node (lf 1639371844329504812) (lf 7748326146669990330388) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10182981059645284720644) (lf 954873085252239432) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416639157) (lf 9372062977818008420398) (lf 12416639157) (lf 12416639157)) (node (lf 8117540287063797563540) (lf 1157554859894734918) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818464106941382832) (lf 8781596017478249103382) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8117414157133615939732) (lf 7379409283991684235292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516157) (lf 9298276018015710412876) (lf 516157) (lf 516157)) (node (lf 120410684874907) (lf 107762474844186) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089151) (lf 7748542328248197529636) (lf 2089151) (lf 2089151))) (node (node (lf 31338833174565) (lf 8043591150937750011934) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098593321028) (lf 725164211931660302) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 9445732885817342951584) (lf 6272559595874242691086) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326245) (lf 8781596042767016542276) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13758734481) (lf 3211631) (lf 13758734481) (lf 13758734481)) (node (lf 16174686383) (lf 7600977387255553949740) (lf 16174686383) (lf 16174686383)) (node (lf 5436465229) (lf 1157518573862993958) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368016167116) (lf 8560054943508725055508) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 87421443301511) (lf 6862900443329807499280) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548475) (lf 9150485880549023481910) (lf 1548475) (lf 1548475)) (node (lf 119311441649815) (lf 1157555960211685458) (lf 119311441649815) (lf 119311441649815)) (node (lf 16711999671) (lf 7748398207562563272730) (lf 16711999671) (lf 16711999671))) (node (node (lf 7010483411371519295630) (lf 9371720694350722990108) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515681) (lf 9298239996915272777818) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 130852890460196) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 882796794214907942) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 9371846796239801221150) (lf 1400875) (lf 1400875)) (node (lf 181424653697099) (lf 1157552657113350158) (lf 181424653697099) (lf 181424653697099)) (node (lf 1908967) (lf 7305649321597894688782) (lf 1908967) (lf 1908967)) (node (lf 3391789) (lf 8781713137456840015942) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1216014782356914191) (lf 3506553) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 64324987297813) (lf 7600869301964008489006) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 891806195512819754) (lf 14027432081) (lf 14027432081)) (node (lf 132507192090799) (lf 1044916485195890708) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84628054252200188107210772) (lf 8043708236831480463376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094009373) (lf 9372026955618059157562) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 111060204470286) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 8560235090792355086362) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1315079681447624741) (lf 9297996768450533867548) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459212463857246212) (lf 17248190484) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523603999) (lf 129753781469226) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 7748524317148222898218) (lf 3244303) (lf 3244303))) (node (node (lf 59927477723173) (lf 9372062969021915398174) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285802504260) (lf 1157554856539291668) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132506789404841) (lf 765690009763528718) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522881) (lf 1062977063193772136) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 12684992683) (lf 9297933724652820332584) (lf 12684992683) (lf 12684992683)) (node (lf 13758980293) (lf 765700457405693974) (lf 13758980293) (lf 13758980293)) (node (lf 136904835899561) (lf 8781532962685419290638) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113809185431687) (lf 3391869) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416622741) (lf 8855337970971087274030) (lf 12416622741) (lf 12416622741)) (node (lf 50033618231379) (lf 945849391041364010) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773485263) (lf 6125057705276382412822) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 972878685320454292) (lf 5829873772398985314328) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12685107357) (lf 9298077857433082495048) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 9530408974) (lf 14564384969) (lf 14564384969)) (node (lf 17114833083) (lf 8781695098869074690074) (lf 17114833083) (lf 17114833083))) (node (node (lf 125905692598437) (lf 9371864809538799108124) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 17248321572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 115461874925636) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 7748542331546732412970) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 7896107275837910876200) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534031) (lf 891801247240732698) (lf 52232104534031) (lf 52232104534031)) (node (lf 16040943819) (lf 1044913186661007374) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331373585) (lf 878304192522305566) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1499303) (lf 9298113871936450363438) (lf 1499303) (lf 1499303)) (node (lf 64327135043605) (lf 1044942874347372612) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279994892218925104) (lf 7453250300183650320406) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 981886983818403978) (lf 9371864807339775852568) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8523341855) (lf 9298086866831360507980) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 107762206408726) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025498287898684) (lf 8781415881189735350308) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 100616656707719) (lf 6862963501421172195358) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211393151111) (lf 17248698450) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 127557442535506) (lf 2105567) (lf 2105567)) (node (lf 3326235) (lf 8560181070686570725444) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13624500363) (lf 3408225) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 9372080988917983051816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717199) (lf 882795697723179044) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307900154029) (lf 7748371182666264117268) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136316053) (lf 1144026468625399884) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 9371846808334429126708) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1157540566511796298) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 7748371185964799000602) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696870927) (lf 8043492070646436053020) (lf 34636696870927) (lf 34636696870927)) (node (lf 466993) (lf 9298239990318203011150) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 129752707727386) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 1044925281288912932) (lf 1056895) (lf 1056895))) (node (node (lf 101716168335525) (lf 7527109338470707314718) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906183) (lf 765700456868823054) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892547) (lf 666610817961197582) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 1071964471239229508) (lf 3309863) (lf 3309863)))) (node (node (node (lf 774704907479498884) (lf 3408241) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 16174686377) (lf 9298086849239174463532) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 909818394999078950) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 8560172037099036901396) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782161559) (lf 7379454313390888255504) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325083) (lf 9372026953419035902006) (lf 12819325083) (lf 12819325083)) (node (lf 14430134471) (lf 127554154299496) (lf 14430134471) (lf 14430134471)) (node (lf 15503909047) (lf 7305793443383040573466) (lf 15503909047) (lf 15503909047))) (node (node (lf 1318945) (lf 6863008536317934354460) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 9372063014101892137072) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 111061815083046) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 909818391979180070) (lf 3293443) (lf 3293443))) (node (node (lf 163831125213227) (lf 9150512888952648220702) (lf 163831125213227) (lf 163831125213227)) (node (lf 8634058124478226456770) (lf 88520216444942) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911015) (lf 8781388847497343172622) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 8781596046065551425610) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 8855220874082240544808) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432133) (lf 1157536164975558678) (lf 14027432133) (lf 14027432133)) (node (lf 132506789159081) (lf 8707754993589701623822) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (node (lf 846777897163456660) (lf 8855355985369596788782) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1522266157846528083) (lf 1157554858015686698) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140203773255855) (lf 7453223278585886048278) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50031738724379) (lf 9371648634557661675544) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 9371873840927309676616) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 91269397528596) (lf 16711885013) (lf 16711885013)) (node (lf 17114554555) (lf 1071941381495046170) (lf 17114554555) (lf 17114554555))) (node (node (lf 810742502202318980) (lf 8043744272225569259548) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1630279) (lf 17248370730) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 13154287684) (lf 17114587295) (lf 17114587295)) (node (lf 3326229) (lf 8560235099588448108586) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221903) (lf 9371846801737359360040) (lf 131403519221903) (lf 131403519221903)) (node (lf 61029271330831) (lf 945840589646340122) (lf 61029271330831) (lf 61029271330831)) (node (lf 15772246187) (lf 6124994653782087483412) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 954870334929666092) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 9371909855430677545006) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530389) (lf 107762944999492) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192074449) (lf 8781415873493153955862) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478020867438799962132) (lf 9372080980121890029592) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 17114325179) (lf 9298113888429124780108) (lf 17114325179) (lf 17114325179)) (node (lf 14832853147) (lf 127553416003606) (lf 14832853147) (lf 14832853147)) (node (lf 1153060608667254972) (lf 882795694703280164) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 819750800968704134) (lf 6862972508620426952734) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486466154191170060422) (lf 17248911468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105565) (lf 129757942218856) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 7748542345840383574084) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13758603403) (lf 3514795) (lf 13758603403) (lf 13758603403)) (node (lf 7583703085) (lf 9297942734051098345516) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491791) (lf 1157536165915082788) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104396091597) (lf 7305658332095684329492) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087250813060) (lf 9371630615761105649680) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622809) (lf 9150666023434607001652) (lf 16711622809) (lf 16711622809)) (node (lf 103366625961301253300994070) (lf 1157555959674814538) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867093) (lf 7231871359099246788634) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 52228882882575) (lf 9371657643955939688476) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564849) (lf 9298239993616737894484) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 93469494558756) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 7305676356389798494246) (lf 2105599) (lf 2105599))) (node (node (lf 128105521160357) (lf 8043618172535514284062) (lf 128105521160357) (lf 128105521160357)) (node (lf 972891882211819716) (lf 891801246435426318) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15638241477) (lf 6051225688587089690638) (lf 15638241477) (lf 15638241477)) (node (lf 3522857) (lf 8781560015069509140550) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918828892453683332) (lf 3506545) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 12483739828) (lf 8855419034664868462636) (lf 12483739828) (lf 12483739828)) (node (lf 7583965201) (lf 1157552658723962918) (lf 7583965201) (lf 7583965201)) (node (lf 62129856700463) (lf 8560181044298291658772) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782145159) (lf 7895990169053459496976) (lf 118209782145159) (lf 118209782145159)) (node (lf 12550758555) (lf 8043699252721969889338) (lf 12550758555) (lf 12550758555)) (node (lf 14430036119) (lf 141303217029230) (lf 14430036119) (lf 14430036119)) (node (lf 136354878636214) (lf 8781532969282489057306) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 270353) (lf 7527109337371195686940) (lf 270353) (lf 270353)) (node (lf 1728707) (lf 1319041) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 130853024677926) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 7305793452179133595690) (lf 3416479) (lf 3416479))) (node (node (lf 1053944579064430763) (lf 9371900839435329765406) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8634058124478159274122) (lf 1157516373631746068) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 8707610878401625505806) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 8781713139655863271498) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 4630683653) (lf 3424585) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 7379508369780556333096) (lf 15906218149) (lf 15906218149)) (node (lf 15906611405) (lf 88520753315862) (lf 15906611405) (lf 15906611405)) (node (lf 8855486620552901755048) (lf 8707773007988211138574) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1396149973036613654) (lf 7896134300734210031662) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 119860996235458) (lf 93467146354730) (lf 119860996235458) (lf 119860996235458)) (node (lf 9372026984762365821102) (lf 8781388851895389683734) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1270064576834289691) (lf 8043492068447412797464) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341815) (lf 9150666034429723279432) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 111060607123476) (lf 16711884953) (lf 16711884953)) (node (lf 139654889947322) (lf 7453232293481722200100) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1026919682631049348) (lf 9371927859933582409756) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 179226167279687) (lf 17248600134) (lf 179226167279687) (lf 179226167279687)) (node (lf 761945) (lf 129755660517446) (lf 761945) (lf 761945)) (node (lf 3408153) (lf 8707908131370195288106) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1269899) (lf 3342675) (lf 1269899) (lf 1269899)) (node (lf 131403384971407) (lf 8855364989270316662824) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858300559) (lf 1071945232335880218) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722466349) (lf 6125012668180596998164) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801155093) (lf 954870335869190202) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 9298239972726016966702) (lf 3825541145) (lf 3825541145)) (node (lf 119311307415701) (lf 1157540566243360838) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057660081) (lf 7748524306153106620438) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12684861595) (lf 6641539521041959993372) (lf 12684861595) (lf 12684861595)) (node (lf 12819226783) (lf 9150666036628746534988) (lf 12819226783) (lf 12819226783)) (node (lf 14967070923) (lf 90170288537626) (lf 14967070923) (lf 14967070923)) (node (lf 14093889002892771967038) (lf 8707755005684329529380) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1035927981531652230) (lf 7895990176750040891422) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 2105460) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 15838642284) (lf 1777825) (lf 1777825)) (node (lf 3178789) (lf 909834884653596740) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13758505093) (lf 3342697) (lf 13758505093) (lf 13758505093)) (node (lf 11879702701) (lf 7527172396562072010796) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297806) (lf 1157555957124677668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590573) (lf 7231889370199221420052) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836387863) (lf 8043483056850111528976) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414164371881811994) (lf 9372080995515052818484) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564384979) (lf 1157554860700041298) (lf 14564384979) (lf 14564384979)) (node (lf 17114800359) (lf 747682208323780634) (lf 17114800359) (lf 17114800359))) (node (node (lf 87421577519247) (lf 8043555121041219354652) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548449) (lf 9372026971011221946454) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 115459727441956) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 7748515307749944885286) (lf 3162371) (lf 3162371))) (node (node (lf 1044936279962468516) (lf 9371783745845017919518) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874766045380) (lf 945844441963970574) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15369543845) (lf 6125057700878335901710) (lf 15369543845) (lf 15369543845)) (node (lf 3260715) (lf 8781596043866528170054) (lf 3260715) (lf 3260715)))) (node (node (node (lf 43432789811215) (lf 3408249) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 9372026947921477763116) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 141298385190950) (lf 14027448465) (lf 14027448465)) (node (lf 1648379043718479918) (lf 8781596016378737475604) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 963870386017198214) (lf 7600959357463881646096) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107771) (lf 9150566947541339553850) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 93468018163726) (lf 5973401625) (lf 5973401625)) (node (lf 66528305946681) (lf 8707755000186771390490) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319057) (lf 8043618171436002656284) (lf 1319057) (lf 1319057)) (node (lf 1459212463857270853) (lf 10805690382) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 111062083518506) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 8781532978078582079530) (lf 3547567) (lf 3547567))) (node (node (lf 1417261) (lf 9298140884738121613342) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 1157532866306408468) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500509225) (lf 7748398200965493506062) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440961) (lf 8781695129655400267858) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1613957) (lf 3195211) (lf 1613957) (lf 1613957)) (node (lf 25841409253391) (lf 9371765736944066543656) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806795) (lf 765700457674129434) (lf 61028331806795) (lf 61028331806795)) (node (lf 1941739) (lf 8707809036785230168078) (lf 1941739) (lf 1941739))) (node (node (lf 1187857) (lf 878288799225069596) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 9298086850338686091310) (lf 12819292327) (lf 12819292327)) (node (lf 46734814781461) (lf 909834887673495620) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946281) (lf 7453232285785140805654) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120409073868939) (lf 7379508360984463310872) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228309023) (lf 9372062992111659581512) (lf 4228309023) (lf 4228309023)) (node (lf 52232909905947) (lf 130851816718356) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727329366109) (lf 7231889378995314442276) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 161631833489447) (lf 6346436652957855711262) (lf 161631833489447) (lf 161631833489447)) (node (lf 113812943986823) (lf 17248632906) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194915959185433296928) (lf 127556905664586) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195163) (lf 1062942978333311018) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11476787339) (lf 3473751) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 9150666016837537234984) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439695047) (lf 747687708901818404) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057873101) (lf 8559982885914686996500) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10182981059645553156100) (lf 963880284506996808) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639145) (lf 9372080992216517935150) (lf 12416639145) (lf 12416639145)) (node (lf 990910679573217428) (lf 1071965573770756166) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9445818463007429755056) (lf 8781695096670051434518) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302559) (lf 7526983236581629083676) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 9372062994310682837068) (lf 516153) (lf 516153)) (node (lf 14698569883) (lf 108861986488346) (lf 14698569883) (lf 14698569883)) (node (lf 17114718431) (lf 909817292467552292) (lf 17114718431) (lf 17114718431))) (node (node (lf 57727112241189) (lf 6863008537417445982238) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 1157509776159227918) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892581) (lf 7231790287708884205582) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 8781695121958818873412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11611119749) (lf 3244399) (lf 11611119749) (lf 11611119749)) (node (lf 11879686313) (lf 8043699245025388494892) (lf 11879686313) (lf 11879686313)) (node (lf 5436465225) (lf 882796797234806822) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167084) (lf 8781415872393642328084) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615985504407) (lf 7379409277394614468624) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107371) (lf 9371846809433940754486) (lf 12685107371) (lf 12685107371)) (node (lf 14564384919) (lf 115459526393938) (lf 14564384919) (lf 14564384919)) (node (lf 16711868599) (lf 8560054946807259938842) (lf 16711868599) (lf 16711868599))) (node (node (lf 8191075032088930599054) (lf 6862972507520915324956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105529) (lf 9372026973210245202010) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 11006804004) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 8707755006783841157158) (lf 3227907) (lf 3227907))) (node (node (lf 32438747504683) (lf 8043699237328807100446) (lf 32438747504683) (lf 32438747504683)) (node (lf 181425459003467) (lf 1062938032275816462) (lf 181425459003467) (lf 181425459003467)) (node (lf 15638257863) (lf 7453223274187839537166) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 1062958371496099910) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1216014783430656015) (lf 3539321) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11363716799950966136868) (lf 8043591159733843034158) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948553) (lf 1157533967294447658) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058031) (lf 8781713109969049321492) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330573028833030774806) (lf 8855364976076177129488) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107757) (lf 9372080998813587701818) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 115458251046926) (lf 8120901705) (lf 8120901705)) (node (lf 16712016089) (lf 8707809043382299934746) (lf 16712016089) (lf 16712016089))) (node (node (lf 1315075283132653572) (lf 9371783744745506291740) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 117111747322053) (lf 10805755926) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 130853293113386) (lf 14967070935) (lf 14967070935)) (node (lf 3293455) (lf 8560181056392919564330) (lf 3293455) (lf 3293455))) (node (node (lf 11068532865974057410602) (lf 9372080983420424912926) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 114912724082885) (lf 1157555956050935828) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 7453367389375915655182) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 1071984262448529512) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 130304812884139) (lf 7379481348182792060968) (lf 130304812884139) (lf 130304812884139)) (node (lf 14832738507) (lf 1157518572789252118) (lf 14832738507) (lf 14832738507)) (node (lf 128108474212521) (lf 882783600075374606) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685058213) (lf 9150485876150976970798) (lf 12685058213) (lf 12685058213)) (node (lf 5839167571) (lf 945849388893880362) (lf 5839167571) (lf 5839167571)) (node (lf 131407411798191) (lf 6272631657866327261206) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1269787) (lf 6862891440528599253016) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 9371864833728054919240) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 82473304375316) (lf 16711885015) (lf 16711885015)) (node (lf 16980336827) (lf 1044919783730774042) (lf 16980336827) (lf 16980336827))) (node (node (lf 99517145063557) (lf 8043708243428550230044) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 11141390374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 127556503011396) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 8560199070791429079082) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221931) (lf 8855337967672552390696) (lf 131403519221931) (lf 131403519221931)) (node (lf 61028197556239) (lf 1157533966220705818) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943787) (lf 8781713106670514438158) (lf 16040943787) (lf 16040943787))) (node (node (lf 11879456911) (lf 900827138461597726) (lf 11879456911) (lf 11879456911)) (node (lf 1499287) (lf 9371900848231422787630) (lf 1499287) (lf 1499287)) (node (lf 102762974726248130400632852) (lf 1157552660737228868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 7748398205363540017174) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 981886983952621706) (lf 9371927857734559154200) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325111) (lf 8043735291414593568844) (lf 12819325111) (lf 12819325111)) (node (lf 14832853203) (lf 108861718052886) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792886373586534460) (lf 765702104391434276) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 127005875314855) (lf 8043555122140730982430) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489772093634) (lf 15570575464) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826977) (lf 129756465823826) (lf 1826977) (lf 1826977)) (node (lf 3391773) (lf 8707755023276515573828) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11611021451) (lf 3440993) (lf 11611021451) (lf 11611021451)) (node (lf 3288719401) (lf 7527055302971760164908) (lf 3288719401) (lf 3288719401)) (node (lf 131406606491847) (lf 1157532867380150308) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104396091621) (lf 738671710534139924) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136348821) (lf 1144046259834699888) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 7822338320538517733428) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 1157552661139882058) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566549) (lf 8707601877799440515098) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915343) (lf 8855148809891132719132) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788214909369626001440) (lf 9372026966613175435342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 130852219371546) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 1062939679798427684) (lf 1056893) (lf 1056893))) (node (node (lf 128104447402149) (lf 7600896314765679738910) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 1157518572252381198) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 5682272792713718054926) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 7748542346939895201862) (lf 3326247) (lf 3326247)))) (node (node (node (lf 918820095555354756) (lf 3441009) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 16174686353) (lf 9371873825534146887724) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 1157536166049300518) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 8781532965983954173972) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 9371720687753653223440) (lf 100615985488007) (lf 100615985488007)) (node (lf 12550758555) (lf 9372062982216054931510) (lf 12550758555) (lf 12550758555)) (node (lf 118211661586583) (lf 141302814376040) (lf 118211661586583) (lf 118211661586583)) (node (lf 139654621610198) (lf 7748515301152875118618) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 270367) (lf 8043600157037493141532) (lf 270367) (lf 270367)) (node (lf 1614019) (lf 9372081028500401651824) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 115459861659686) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 945847188998209574) (lf 3318163) (lf 3318163))) (node (node (lf 163831125229611) (lf 9298086841542593069086) (lf 163831125229611) (lf 163831125229611)) (node (lf 8043708269824413548682) (lf 141296774578190) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892551) (lf 738668411999256590) (lf 1892551) (lf 1892551)) (node (lf 3359031) (lf 8707908148962381332554) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 106661890015364) (lf 3293511) (lf 106661890015364) (lf 106661890015364)) (node (lf 15906250925) (lf 9150368779262130241576) (lf 15906250925) (lf 15906250925)) (node (lf 15906513101) (lf 1157552657650221078) (lf 15906513101) (lf 15906513101)) (node (lf 136904835670185) (lf 891790799330131982) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198697607) (lf 3539325) (lf 113811198697607) (lf 113811198697607)) (node (lf 1499191) (lf 9150503890549486485550) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 1071950180607967274) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372026984762366017742) (lf 7748371183765775745046) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 50031738740763) (lf 6420178589958019465240) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 9371900862525073948744) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 93468420816916) (lf 14564368537) (lf 14564368537)) (node (lf 15772377275) (lf 6272640672762163413028) (lf 15772377275) (lf 15772377275))) (node (node (lf 1026919682631073957) (lf 8855419025868775440412) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 47834058006599) (lf 13154656324) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 111063962566726) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 8707809052178392956970) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 8855355982071061905448) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 945844442769276954) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 6272568606372032331796) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496389) (lf 927848737299611694) (lf 15944596496389) (lf 15944596496389)) (node (lf 8120639543) (lf 9150566940944269787182) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 141300398456900) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192074417) (lf 765694407810039830) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164998020239958042) (lf 6198817663272125448220) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292335) (lf 9371900864724097204300) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 129752439291926) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 7453376408669798318116) (lf 2089087) (lf 2089087))) (node (node (lf 1035927981531660455) (lf 7379481342685233922078) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489704943750) (lf 15973228654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810593) (lf 130857453863016) (lf 1810593) (lf 1810593)) (node (lf 3359007) (lf 8560199085085080240196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13758734475) (lf 3539297) (lf 13758734475) (lf 13758734475)) (node (lf 3288670225) (lf 9371729710346070769708) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297862) (lf 1157552658589745188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 7748380189865518874644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087519248516) (lf 5829873768000938803216) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1531963) (lf 9298239976024551850036) (lf 1531963) (lf 1531963)) (node (lf 12617996333166656897046) (lf 111061479882826) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 68727597867061) (lf 7305658335394219212826) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52231030431767) (lf 6862945485923151052828) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564833) (lf 9372026969911710318676) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 107763145932836) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 7453250308979743342630) (lf 2105597) (lf 2105597))) (node (node (lf 828759099802173604) (lf 8855274911780210950174) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1044949476249747652) (lf 1157533965415399438) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241445) (lf 7231817309306648477710) (lf 15638241445) (lf 15638241445)) (node (lf 3162411) (lf 909835984165224518) (lf 3162411) (lf 3162411)))) (node (node (node (lf 918828892453732484) (lf 3539313) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1491124) (lf 9298140892434703007788) (lf 1491124) (lf 1491124)) (node (lf 14027448525) (lf 1157554857747251238) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 8560199058696801173524) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 819742003801809030) (lf 8043564121643404345360) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094124085) (lf 8043708259921224646714) (lf 4094124085) (lf 4094124085)) (node (lf 8191327264458147414166) (lf 81373390077966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139653413519542) (lf 882790197145141274) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 1319071) (lf 7600896313666168111132) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 88520216551438) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 11141021734) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 7453367404769078444074) (lf 3449251) (lf 3449251))) (node (node (lf 1053937981860438154) (lf 8043744273325080887326) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 765700457271476244) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 7231889366900686536718) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 1062960570519355466) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 4630814725) (lf 3490121) (lf 4630814725) (lf 4630814725)) (node (lf 15906349229) (lf 7379517376979811090472) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898132676) (lf 141297311449110) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579047833768) (lf 8781559984283183562766) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7600842271574581174410) (lf 3506559) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639143) (lf 8043708253324154880046) (lf 12416639143) (lf 12416639143)) (node (lf 119861130453186) (lf 141298653626410) (lf 119861130453186) (lf 119861130453186)) (node (lf 9372026984762097385646) (lf 738672810045767702) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 102815008792731) (lf 9371657641756916432920) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 9298239987019668127816) (lf 4228341807) (lf 4228341807)) (node (lf 9150562459341049888920) (lf 115458653700116) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 138554170359994) (lf 7748380198661611896868) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 1368103) (lf 9372026939125384740892) (lf 1368103) (lf 1368103)) (node (lf 179226167328839) (lf 13556596769) (lf 179226167328839) (lf 179226167328839)) (node (lf 761937) (lf 130855172161606) (lf 761937) (lf 761937)) (node (lf 3424537) (lf 8781695107665167712298) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1400971) (lf 3391829) (lf 1400971) (lf 1400971)) (node (lf 105015105872015) (lf 9150512894450206359592) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 1157555956453589018) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792233005) (lf 6272586620770541846548) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190509573) (lf 981891933633462330) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120639529) (lf 9372026949020989390894) (lf 8120639529) (lf 8120639529)) (node (lf 121510330671253) (lf 1044943976006484038) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107210014896) (lf 8560181045397803286550) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14832345243) (lf 6715326497336932417564) (lf 14832345243) (lf 14832345243)) (node (lf 17114325167) (lf 9298239989218691383372) (lf 17114325167) (lf 17114325167)) (node (lf 14967070875) (lf 91269800181786) (lf 14967070875) (lf 14967070875)) (node (lf 2089199) (lf 8781541981979301953572) (lf 2089199) (lf 2089199))) (node (node (lf 1384489) (lf 8043564129339985739806) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 725160913396727822) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 15972860014) (lf 2105553) (lf 2105553)) (node (lf 3227941) (lf 8560235113882099269700) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11611119761) (lf 3178861) (lf 11611119761) (lf 11611119761)) (node (lf 11879702697) (lf 9150485875051465343020) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 141298250973220) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307497500845) (lf 7305676346494193844244) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1252047977422454807) (lf 9371648630159615164432) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107371) (lf 8043618185729653817398) (lf 12685107371) (lf 12685107371)) (node (lf 119311441748119) (lf 1071972170840522834) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114800343) (lf 7231889373497756303386) (lf 17114800343) (lf 17114800343))) (node (node (lf 122606218076311) (lf 8855211860285916020764) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105533) (lf 9372062999808240975958) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 127554355527716) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 8707745999584586399782) (lf 3187075) (lf 3187075))) (node (node (lf 1044936280432255142) (lf 7600959365160463040542) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1663051) (lf 1157540562485264398) (lf 1663051) (lf 1663051)) (node (lf 1062977070777794724) (lf 6272631653468280750094) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3309867) (lf 8707908146763358076998) (lf 3309867) (lf 3309867)))) (node (node (node (lf 43433863553039) (lf 3424633) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661720085) (lf 9372062976718496792620) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 882798996258062378) (lf 14027432137) (lf 14027432137)) (node (lf 1648386740299874350) (lf 8707908119275567382548) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 963870386419851398) (lf 9150485859658302554128) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074909) (lf 9298140900131284402234) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 107761669537806) (lf 5973385289) (lf 5973385289)) (node (lf 13872528070710125068344) (lf 8781541976481743814682) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1351717) (lf 8855274910680699322396) (lf 1351717) (lf 1351717)) (node (lf 1459208065542299652) (lf 17248141326) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604047) (lf 115460130095146) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 882798993238163498) (lf 3383707) (lf 3383707))) (node (node (lf 33538124898341) (lf 9371927861033094037534) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052440094493458500) (lf 891801246838079508) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1621357445551554600) (lf 8560054940210190172174) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473729) (lf 8781713144053909782610) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 8043618178033072422952) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232104534087) (lf 1157518573057687578) (lf 52232104534087) (lf 52232104534087)) (node (lf 15906726091) (lf 8781596013080202592270) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225005489071464462) (lf 878304192388087836) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 12819292311) (lf 9371873826633658515502) (lf 12819292311) (lf 12819292311)) (node (lf 64327135158293) (lf 1157536168062566468) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722499121) (lf 8707610882799672016918) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 837756402579759242) (lf 9371765728147973521432) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8523341879) (lf 9372081006510169096264) (lf 8523341879) (lf 8523341879)) (node (lf 52232909840411) (lf 9933062164) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727329366077) (lf 7305676355290286866468) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 161631833538599) (lf 6420223629252828135454) (lf 161631833538599) (lf 161631833538599)) (node (lf 127008023060679) (lf 14093533217) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827037) (lf 129755928952906) (lf 1827037) (lf 1827037)) (node (lf 3244315) (lf 1071950177588068394) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 9298239969427482083368) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532717255) (lf 1157516374705487908) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873069) (lf 8781343814799604269076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339658901) (lf 1080973874818842696) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639129) (lf 9371765743541136310324) (lf 12416639129) (lf 12416639129)) (node (lf 972894631594852500) (lf 1157555959406379078) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958547) (lf 6125057707475405668378) (lf 958547) (lf 958547))) (node (node (lf 17044242358287) (lf 7600770212876601507868) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 9372081008709192351820) (lf 516145) (lf 516145)) (node (lf 14698504347) (lf 111061009776666) (lf 14698504347) (lf 14698504347)) (node (lf 17114718399) (lf 8707809048879858073636) (lf 17114718399) (lf 17114718399))) (node (node (lf 10920940896786848227366) (lf 8043600158137004769310) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 119310502125765) (lf 738678859104550926) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 7748299121773691174926) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 1044942873474957380) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13758603397) (lf 3285391) (lf 13758603397) (lf 13758603397)) (node (lf 11879686289) (lf 9150503889449974857772) (lf 11879686289) (lf 11879686289)) (node (lf 7583965263) (lf 1157532867514368038) (lf 7583965263) (lf 7583965263)) (node (lf 8855504637150434525356) (lf 765693308298412052) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118208171548823) (lf 8043492064049366286352) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107355) (lf 9371864823832450269238) (lf 12685107355) (lf 12685107355)) (node (lf 122609976631495) (lf 141301337981010) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114652887) (lf 8707628899397204787226) (lf 17114652887) (lf 17114652887))) (node (node (lf 8191210140627843104918) (lf 7600842270470639566876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1450145) (lf 9372063002007264231514) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 93469628776486) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 7748542329347709157414) (lf 3252619) (lf 3252619))) (node (node (lf 1342104577880981547) (lf 9371864810638310735902) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459019851) (lf 1157554856136638478) (lf 181425459019851) (lf 181425459019851)) (node (lf 15638257831) (lf 7748371179367729233934) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 1071965570750857286) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1216014783430770703) (lf 3187075) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11363716799950966136852) (lf 7600878309163263246382) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027399313) (lf 909820594022334506) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735759) (lf 1062930883705405460) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330573028833030774804) (lf 9372026932528314974224) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107741) (lf 7600977402648716738632) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 127552879132686) (lf 5973286937) (lf 5973286937)) (node (lf 16712016057) (lf 8781596019677272358938) (lf 16712016057) (lf 16712016057))) (node (node (lf 1315079681179164676) (lf 8043681221830785957916) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 125907840344261) (lf 10805788698) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 11409457194) (lf 14967070927) (lf 14967070927)) (node (lf 3375377) (lf 8707755008982864412714) (lf 3375377) (lf 3375377))) (node (node (lf 11068532865974057410596) (lf 6420241649148895789096) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14027432139) (lf 141297177231380) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803301) (lf 7748515294555805351950) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 1071986461471785068) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p33942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74007505d816a2ffa82dc8810f7e067281fc5bd0ea61d442db85b30bba0f3430c502790fe1ed2807c3dd2017000440f8a0190e21d723ffc2cf06da14640cb87530e9e16dc2d9836106ae0d4411e87ff0b7a402c6488ccd201e196c6748a0103ea08640f2801b0fae1d9c41183dd07ea179c2ed8cab07a60e1a811c033012928061b685ad06c60d5c81181e50fae1d9c41183dd07ea2804655821d003a0e2c5f184b3006604ec03650238b5a0d8c1ab81f918aa006c0ca8191051606dc09d806d00662f8c10e8a11207d403e66685bd032e1d4c3a785b70b5a0d841ae83ef07ba208c3b387d703ca07d432e8ce9082e409c00e81910bb6075a805c7ff0b7a0b3c28c87530e9e402c32d865d07de1464167900b20461d7c3e0900f0a320fbc80a87d70ece208c1ee821f0bb6066c10a905aa01f0b3c811875f101a065c3a8874d19020f74412876b0bce31f42108397098a1bac1478269201d40f600b817ca0471f4c40f901507ba3202805c19706a20d8411e87530ea21d3c2db85a50bce176c227900b1902323463e8c971916108434e8b4320271b045a2500b843e40543eb87671046404c8058cb919762a8c6605013999233446638aa38d3a40ea526c0332085291e2108a1595720f7a500c7530e9e40f452647ff86a2065c1b0823d059e0db428c87530ea216dc2d685c9142a408c50085cf0b9a105c5518a47202641746468c43192e0ec41fa80170c2e0f740db881b0eae1ed43ff817f0d960dea523c35706c208643a9874f190233245238c4ca0bb404c6468c4307ea005c1ee9057a09a0dda809d01520ae311e3eb8ab99082208a551c35706c208643a9874f18f232a46238a47843e291a500d023032e0d441b0823d0a32280455c9013043e2a8c62b505b989a06f4663505787ba0f7c1fa9056957314642ea905b043e40543eb876710462a8c6688ceb195e2a961fa83dc95471d443a7874d15462ae436186e7091e2a92551c7510e9a1b0436386e7091e2a8a81dc7530ea21d3c81d505b8b5a16dc20b87530ea21d3c6408c8d1916325c63c869d07ea2b2659b8a138d822cd2500d02306da1d4c3a8874f0b6e16b450085d5082e284c6408c8d1916325c63c869d07ea2cdc59a8a2f0d9e06245644a13843e40543e88a118eb61efc0cd4a01832e0d441b0823d0ea61d3c3a6835d06ae08640e88a01043e40545068a11142627fc3eb86690c661d9c664882307bd28061ae8361032e07441ab821906a208f43a9874f0e9a16dc2d685a5191a322c34e8a41147e28045068637044a19bc5178bc7146a105c00e8033089e410e014800ea047065c1b087510e9a16dc2d985a506ba17442e985cb03a21ba4823828f089e0f2c8118c8118f2404c6458c7d08420edc5114c5798ae06f46734a3d8eb61efc0cc4a298ea61d443a68a43147a19ac5074a1586da17240cb836106ba410c2e885d30b9633b462a81d119c606f48238ce319561d443a7874d0b6e16cc65f83cb076e28a451586cf142a09a4374504399223334167836d0a321d443a68ce90dce1ba4823848f051e09a482183dd103a207c411875b0ebe1d9c3df875d0fae0674000902703ca06dc00881f50319410e2db85b307de0fd465585cd003a0f4c1c2418f8e9e1d3430e86290c56063c38a8b9d0b5a16942a085190b86410c6468ce9043e415c1ef881d20b31d6c3df9041a08209ca82bc421208e32ea821cb9d0b5a16942a085190b861d443a6904319221b9c82384c518fa4156210905387be0e5c828d0331039413e1ee837b209b206c825c87f0ffd410e5ce819706a20d8411e90431761412600a837aa08f1d443a684e50dcd41161478272a0871464139821f207e1d6c3df9041851e067a81fc7d1103a078c1ee903d8ea61d3c31a86371569291e0fc8a47149b29343188a4a831f18ac314861d0b861d443a6870f031e1ba281dcab30d822ad281cc025001d40de0bf9035800240be3da887f0ea9409e80a81e503f23152804c033001d30de1fa837a94fb004c0c0418f859e170c2df828f04d2063c60f8c37205d063e3a68751032e0d4437384c5051e0d8411e818f2012139481281e7192e3204644852114f94096147901ea013409c81287670fae079a0c7c74d0ea21b9c2629035043e33a480490270ece1f143eb819d03ca06dc0fa81f9031e3152804c21f0ea233b43a686e709ca1afc8045035898a325c81284e50d7e3222812cc910ea61d448138c7d0ece40943e28397033a202c0db875b0c261d6480980010022064a819c881101530de61b821f183d40c643887d2a05f407c0f34a7b8ea21d3c53d8a9b0d9e2a72816ccc119a21084676502b854e13ba814c4e7092d2abe5578cc4956318d431b8b5a94fb1d443a78a7c955f1afc6684a7d955e2ac43678a7ca04f409c63e9023197d409e4078397176240962108c812047087c810d015203f067c80ec7d1203722043df501988420e5a80bcc13043e301a80ac21f03cd403e2de85c30bb617848075011843e067a807c7d90f8e403c808819f033a404c10f8ce3037a3152809cc8b037a310a808c7530e9e316c61f81e503ea07e432e8c6ea01f1f643e38769201e316c0f2800103ea00440ca500f833a06dc00d8192a01b322c10f8ce2a01710841ef50098ea21d348019007854a40162f486e8a007336c10f8c6aa00316dc2d983990795) (ReplayFast.packedGroup 6 0x1d4c0db874f0d2e196c1f7865d03ea45a457488b306ba0d5c8b68abf03060a342e4916f0d9a2b842599173189e329c0bd87bb802e1eec83e837aa2e71d3c34b87530cba0d742ef9142a2e303fc3ca876d0f4e04c28b7c5db19cd45b63a6875115ce2b7427e87530e9e1a5c32d865d22d218bc57487430d9e0be415986fb10ea1db444287270aaa45ae0318968a2cf1a5c3a688b322ce17f42e451678e9a1a5c3a791690ea22b9c5748ce70d9e459c55f51698e9a1d4c572875115ce17bc56e85f1143a17b434b85b70b6609bc8b385d107a9459e3a9874f06c20d7488b865ca2cb013c007479b8eea1e6a34bc74d0ea21a5a843c215210d458e2aa8130a2c30a3413746978b861ba234ac6970b861a528afc5b306c60d74082515d85d609ca8adcc8d19d2087c63751598076049a8abc7530e9e186c32d4831800220c442f8760a2ab1784347515385d6047a8a8c5e3075d453e3a7874d0e2214f4044506f8f8e41bc1ca514d86c20d4401780290475452e1b083510056009411d514989ce0eba8a3c03b001d29f613d8a7ca28b182c380514384ba060c0e75141a2820bd41788958a283254c17e897a875f0da41d7512f88ee44ba89fd1050261443e2d2874d221d44f6238800f22220d9c1e6513b86a216940b046538ca6172289cc5cd071544de01a8068912300d409344a98b3a224425450ef8ea243ba89ac2c5057e09ba899c5d5032544c62e78192921f01dc03a890ea25f0df41e649d786ce11c42bf912713ae16ec1f0850b07151af63a9847d0d7944b60d181cea25716942d38364a2531d4c35e51278aae15641c5512587c21142489c91300e6246a891c7f3068d44861978272a23f1a7433a5115843a066a4ebc471222a16ea4d7c9d700ee01d44d749d793ae01cc541511d839e07642ef81b4a2370d9c1c450f98e6643e41a3511986620cac139511783060762854d0a90dd144561df8450a2270f84033511186d20e74007510f88a2115c3128690a21b00d4032510b8eea213a884c6f9220f1dbc43b51058b3a1e9c4438844a2070b0c15e826e9123211441bc887106d212e3b9884b0b39210e2ce88430eee224439951018b42114287fc39d006143f61be84c29057213441550fb868e1cd487cc7f121ef224c448479d8f3a1e3e440878ea1eb075c01783d28f3f21c43cf50f38b9a0e22878c5eb0b910a76171829d04e543be3078700a13f427c3ee50ed8c3a197a875c30304e143a63148416a1cf05cc86285b306c943961be84b8a1c704c414087a910f21f92870c62b0b91437e2ef85c8a1bb172c2e450db8ba6175420b410182e604020adc16f02b5436630e85c897db108c1c94beb97d62fb41b250d798b2316c1b250d5805e003a869c623217543461748272a19f1afc72f50cd87de0f72865c50f2189432614580c897e32fbc5f88364a18f0a940da50c582e6040a861c16f0656056a3bcc77911022072854c5c50bd242a2860d0b3101942fe31190b6a17b406c40e50bb8bc6172285cc627216f17842e450b580fe1f04859c8710ef542c6145826ea15f0e4c3adc80b0eb620741ed50ad8e6e178437750a78c56429a855c36909ca125a854c5e70062003a3f5c8930fd542561b69094a14f0ba40f950a58c461722851c62907d90e9e1b483a6a143188c347509f90d61eaa83dc28f20f51cd63a28734a13b221c3d3509b8e961a8c84cc34710d221ac3fb5097842a065284ac4b309291d8e08a87a10ec620841ef5093910e219241fc59d107e224c421509186ce0f041d3508f806e0804032485790fe215a623cc4707b9423610e908b94221f440f150878516065283dc2cf04e51f0e3e1879190be1e4205bc21f044a2f1a044c1970ea61d3c3a685ad0b4a0d841a880b70c461c443898519059e0ba483d868f0d22106410d823b0112023c222854106da003c0089086a11321044075087a1063204842d00b07bd420e83c81e68ebb1d740005081843a079a83fd0270f791ffe019905e8fb31d4c3a887fe8ed71dac3ec507d8ed6201a83dc5e1016d41e63eb876780021d963b38764a0ef0f7c83acc4703cd41ce3b587c6a0e31f1c1cb906f8ed62042801c8810ef12d4e273802d01ed2b8e3a987510c22184c1d881b70726066c40788410f89207e3a987510be617d457147ff8be617d45a9418f90e2207a05bc74f0e9a063c05b87108fa7005c0c040b7831e1d3c3a687ff016e1c4c174900320c91d7e3e9817d0ebe1eda832c7d519b540963b587baa0070b3c83281971912400c8125065859e2a8c10f90258ea21d34374902503cd32d635f8cea95471afc64b40b78b5a16943ff8541031e065c3a7874d06c20d442de8713059e0ba411e80b719b6322410f90150fa21d6c3df8cdf196a40ec66a85db1546334a81dc7530e9e419265ac7510b6e16cc651903b0bce176c65a83cb19a60edc0cd85f1150d41b61b5801d080a0e2a05bc18f0e9e1d3438982e9016d41ae0fc8c57830220be81387ce816f02dc3eac6bf19d902de16785bd0a321d443a686bf192e30ec2ed821f202a1f443e987d50eb61d7c3b187bf0eba20bc3d0819f03360004089828f036e315c00886eb03261314145848d016e2ffa817c001205e0602419c841106541a642f8830a0cf087c0f150658806196a831c4c50dcd4186112819e8fff063c3a7874d0a721c4c17487fea0bf)) (q (ReplayFast.packedGroup 6 0xae402986fb11f221f4129846d014a1dd63ba878885671d443a68b3d0ea62ce41598a3309fb17c45d442b384fa0a061b0835d03b109f648f874d0ea22cf43a78b3f0ea62ce400d827d146617c41408a61032218cc2e78ce085031d443a68b3d0e9e2cfc3608281031608043a8874d167a1d4c59c827d146617c46738ae50c26176456e42818ea21d3459e8753167209f451985f100361d3c59f8acb03261b3c2e78ce684fb05dc3a68751167a1d3c59f875316721d0c1408b0709fa11a42f787db14c2060c56586cf05f20acc37d827d10e91f6e126863305fa07fc35290930fb50a0648f874d0ea22cf43a78b3f0ea62ce414086cf1596060c530863317590a0600d81770ea21d3459e874f167e16dc2d9836306c20d7414088f9015600cc3f2898500da155417f818315960acc57480ad01622b9a574c16921c51f9648f874d0e9e2cfc3a98b3900ae2ba2140c91f0e9a1d3c59f875316720a040c18ae885031d4c3a68b3908da094c0b681770ea22cf43a78b3f0e8616cc1b1835d15960be415990fd124a041405682810fc61f943b6876f0f021fcc3d480a1068e45a48b18984a2d301c43a68363026644ec4ef8145187543f63a8874d167a0acc3a78b3f05f2006c0bb85ad06c60d5c28090fd015a02c44c2813b006a45a413ec76d0fc609f28b4c7510e9a2cf415988c50e8621d437d85ed21ea003a87ec7510e9a2cf428082b30e9e2cfc17c8753167211b4129816d02ee1d0c2d2836306a20a043f1876d0f021e543f980a101f60d1c03880d10296058c4ef50f58b6e16cc1b0835d21e940fe01781d695d329843198cea95cf04144924ae58b9e1d4c3a885df038e184a570c6c119cd2b7e013800e95bb33b464b874d06c20d4411e8c75043e2a4255fc37720fa05f2528c7510e9a2cf43a78b3f06ba0d5c36786cd15962cbc14680ad018e03144c2892502d2155417f81310a020ae407f87a7110e1e5248fc7510e9a2cf43a78b3f14a21b3c48f8aca94a31d3c3a98661042a1d443a68b3d16720d841ae8a5103b228cc2f88ce694a31d3c3a985cb1383187432d48698ee221a24b4c085001d247e3a6874f167e1d4459e86cd165e0d743a98661042a0d5c14680c7130a0bfc31785550e8605a405681310f5a1dcc44687248ccb009c05546618cca16fc330461986c20d5c01b82188c2f18642de861691e32e545c883b71751219610a865c8d2f0d841ae81d6829f1d343a98ae521fa2b74234875115ce17bc3a78ae911e229443198743049a1a94434877110921fdc433876f0f2e21943b687db0f4e1a5c67586cf157e0bf44e0891f057205ac57084fd06ba0d5c0ff8177051a02b406380fb029e25a2478c74d11e22b7c34b874d0ea62b943a7916915d122161b7888491e31d343a88ae71382247c15c816b21fa2b7427e875315ca11a4031805b12d223c4129917f0f021e0c3c2876d0ede1dc43d387970fee21240a780fc8f9b1dd43e649c195c21d343a88ae7207e45bc8af80c501822afc4b482b3138145be570874d0ea22b9c3a78ae90d9e2afc062915ea07f2b843a6875315ca1d4457386970e9e2ba42d9836306ba29443198ceb0d9e45bc55f49c18e9a1d4c572875115ce43f456e85ef09fa1d3c5748743207e270431888f100b62b7a8bec6cd19d527063a7874d15d20bfc2aa875315ca11b4129816d0ea22b9c3a183630df621d443b876d0ede1e9c3c18847025e02842ce8107028e01c489d89c0a2d70134007414f81a21d3c3a68ae90e8616941b183510aaa0bfc2ce812f068e053c083815f138143f63a6875315ca1d3c574917d0c6618c45288adf15c245ac02d806311e225a40b682530aaa0bfc8bf87810eda1e9c87e813095c31d343a88ae715c21d3c57491818d9a2ed28bfc05b11e220de0b68836a2fb1a5c5d6517b872a45e61bc9177a09620228b5c6970e9a1d4c572874f15d20df456f91698c622eb287ec5b30b5a221605684c2906f11b405246978e9a1d4434b85bd0dd11a5e34b874d0ea22b9c3a9874f0b6616b432d8837110a13e427e8ae121ca2b72442c74f22d218bc3a6875115ce2ba43a190fd22d61b343678ae1157e0314063891f12d2155417f91770eda221439251778e9a1d4457382b90e8621d437c516ba1fa02b4317874d0e9e2ba43a1916b12d205a42aa82ff0e4f1c9c44687730f5a04c28b5d0fd0ea61d3c34b865b0cba45a4317874d0ea22b9c572874322d61bec43b876f10ce016c478917584a611b4352517385f21c9a8b5c2b90566247c05f8abea1fb20dc3a9874f0d2e196c32e874d21fa45ac8b4862f0e9a1d44573874f15d21d0c2d9836306ba40fc15c8105123d43f63a6875115ce1d3c57485b30b5a1b3425e8ae0a07f0bfc2aa86fb0e4e287643a88b3910e221241bc7530e9e1a5c32d865d22d218bc3a6875115ce2b943a188b3143a0adc1289173207e20dc37d503fa07e02b43a9874f0d2e196c3a6875115ce16cc2d684f909fa2b8487e8adca2e71d3c3a6875115ce1b04574503f8e9a1d4457388b3143a0adc241874f22d22ba43a184a7207e2b828b7c0c5020940fe3a9875116f62ea4259903f0c2520de43b876f10ce1a94236805b11e1129e36684f90a9a1bec253883710e9459e00b916706f545b62ed8612a2cf201c8128180a0ff41fc0ce507d8f722016420880491671d343a88ae722ce) (ReplayFast.packedGroup 6 0xd8c1ae80190209277e1b0835d06ae0d44873499981c2038c37540c18e9e1d343a98b670ea22d942d6836306ae00d4026804b027609f43308a75018218dc8be8b4e925744140974865909a1e62061c0c30f6a0edc8068c6c8f6b318c63e821f197d02fe3a987510b6e16cc3da83cd017e172c1f140c398f232ac10f8c5e817f16cc2db87b5079a1d4c3a8874d11e22c6458e80bf09fa28b205fc7b511e216cc2db83cd0e9a1d4458e886519ce1b3c56287530e9e0d841ae81d90186174c05f865c90cb1ed42d9874d0b6e0f344788751163a1d4c3a7836106ba117c0ec85d3017e2192126c03f15bd02fe3a680bf0b6616dc3da83cd161e1d4458e85a50c36187c2278b0d049a2b14367902c849b05dc3a68753163202b40638183130229640b4855505fe09340ff909f0fc51ed62db85b306ce00842e887b507a6104c1c3491f8be62ea2480c7530e9a179411c869091931d443a686e8918b32e4663842119c51ed62e887530ea21ed41f147f395122a7c1c78aac81cb039486247e385fe04c23dac5d10ea61d3c2d98373225e2702393c7530e9a119422d8b4686e70d9c20983728c0f1b3c8b940bfa30202fa22fc7530e9a117c2f788c488bf1d4c3a687f316310f8e2ed861081870d841ae9116817f1ed4303854d09321d4c3a8874d0b6e16cc5b2891f017e24ac27d80c30006032c06683e30812018c02c813314ee24041268727004e117c1e687e30d2e16fc2e186108e4f1d443a687430b6e16941b1913b08a227ec5a4857900ea1b4e2ce80a108d2212222fc7530e9e0d7401387e30d2e450c2e5865c87c7102422f40db8b3a1e5c43c884681871d443a688c90c0e00648b58499019502fe48f87510e9a23243da86070a9a02b41b180bf13320bfc39386d315a6030c06d800f07c627ec0278049221a00cc89d44698ee21e121f1c74d0ea21d4c5b287430b6e16cc2d283cd163a13dc23483e3006644fc228857916910f8e02183e31701036e3a8874d13321d4c5b287430b6e16cc1b0835d06ae0d4406d89fb079a439c58e80e309ee11a45ab8575227d036e2d9835d01b51c9e3a8874d017e266417f891f0a9a02b43a1872687c7041c3a8874d06c60f8c01f8b5f2276042c4fd40bf8ea21d3405f8ad30da62ed248fc7510e9a05a40b58999125602fc5b986d315a51ed620986068eaf1ebc0a840db81b6431222fc74d0ea21d4c5b285b70b4a117c2368b491202021422846078932181c1b383728c0f181c13e874d0b6e16cc1b0835d0eae174c2e583cb0f6a1b346578ce706e217c40ec8a2c8f6b247c3638cae8eaf1d3c3a9827d0ea21d342db85a50cb6455c2e1861f089e1d5c3668b490f6a247c64d8cab0842327a3dac7530ea216dc2d983cd0c211d5e2db85a5089e1d342d98cc1195e33b4668837108420f34586460784fa12643a987510e9a16dc2d988c716ca1b341b98caf06e20f3458c43738ba22612128c74f0e9a1d445b48b5109f2119467587430b6e16cc654837109360dcc58f8cd5079617b43ab8607148a094415b86a52212219a3abc74f0e9a33ac3a88b6916a21b4456a88cb19761d4c1458c51092613141ca88090eae1ed40bf81b722d92616010838a924b008489c491f8ea21d342db85b306de0dc41e58b1c8fcb1d443a687e491f300d489d47e589da1b9a332c7530e9e1d3433287e516cd23162fa8a408fe717c451647e58c6a29e2332c7530e9a19923f1c7530ea216cc2db83cd0c2e1d344788b1c8fb71d4c3a886170e9a2d945208b190bea2ea2332c6310c6e29d2159c7530ea216dc2d9836106ba073c1e685df0c2109f613e891f0e9a1d4c59c874f167e1f943198a610c321f6c462800f15d21d4c3a68b390e9e2cfc3f2863314c2199402b88f908da094c0b68b07026602b415985ed0ea22cf43a185a506c60d443f18b2f09f21b3413f86fb18762b2c43b887b017e1dbc3b989250f061e6407d80a101a204fc0af89de8ccb1f6c13e891f0e9a1d4c59c874f167e1f943198a610c322314583800f015a1d4459e87430b6e0d8c1b0898500ce05a42aa82ff02621e9c332876d14661fcc12880ab0106020454889df06420adc1a34b07960e09f43a6874f167e1d4459e85b30b5a0d741ab828d22be12f45658925165e2dae367905c960f09f448f874d0ea62ce43a78b3f0fca18cc530835706c208643ed82b30bda23143a88b3d0e8616b41b1835d160e17341c584b322be0a344928acb04e2140415c82e704fe04ec0588984960f1f6c13e891f0e9a1d4c59c874f167e1f943198a610c32231400782b30ea22cf42db85b30b5a0d8c1b08b6b1466185c15b8b07165e130c3f18067015600a41e647e3815a0acc2f687510e9a2cf43a78b3f0e861f8a5b5c7db04fa247c3a6875316721d3c59f87e50c66298430c88c5001e0acc2f68751167a1d0c2d985ad15d22c1c59784c3015a199403387e38182031c4928acb0a0209fa332c5b706c60d841ae8665039d09fe36782f904fe1bec3f1888710e92c1e13e874d0e9e2cfc24182b30bda1d4459e874306ba0d5c25380ad22be0a3449280b515952ba63a8874d167a16cc1ae82b9055e24940a780e121892b9e15586ea95bb0dec528d07d02fd1f9648f8bac8fb70acc2f6827d123e1d443a68b3d0e9e2cfc3a98b390e8616cc1b1835d003229445d68b6b020a18cc4928a610a02))) (q (q (ReplayFast.packedGroup 6 0x231c00787530e9e1d341b1836106a200dc01980350aea08ec89d8ab713f201cc47f8049008e09f43308665191a0a4463740c18e9a1d4c06089290e9e2d9c3a88b650b6616b41ae83570036006400e84c3051a2d3c5b58ad08aeb00cc01a80891785129e2e6861085231d4c3a6836106a201c410e823b156d053e00d800e817f1d343a988c700120a442148029004a009c0418085156e2d1c34a80bf1816300c60990170842303431681ef00b60fa205fc74d0ea60a440608929085202044fc8085168e15e40418ab7064200a401385750bda01c405f875116ca0ae4280816b0e9e2d9c3a185ad06c60d5c069814f0df221cc43a87770eda1ebc3d38151020e04ec4cb855502121f8c57d80b104d22b42214c5b706c60d8405543e38ea61d342db910f0d290a46253874d0ea623fc06089290b6e0d841ae877305222c6423583e30bfa1c9c0eb88f1034606a488784288e4f1d4c3a8874d06c20d742ec86110b7e173c89686908bfb2ddc5ca87530e9a16dc2d28457176210ac5a343e38ea61d441b0835d004e1a5c17ec1cf0b9e0f8a148c4a70e4e1d343a988ff017e1d445b280c112520ae4280816b0e9e2d9c3a185ad06c60d741ab90f50bda0a44038802705fa2d1c230876f156e022c4fc85790bfa0cfc1258a7522862b4436780b10df6265c439813b0eee041c3ab45fd8e9a1d443a98b65018224a415c850102d61d0c2fe476f8e9a1d443a98b65018224a415c850102d61d0c12485fd814244243c142fd8522009c03884a721ea17b43a68753018224a447f816b011a023c4fc8ab70642092404f874d0ea21d4c5b282b90a0205ac3a78b670e860d743c187850ede1dc443b87f70df60d1c36782fd15a2450c53a42918e9a1d4c060892911fe129c3b985b30b6e0f3487a85fd0012000c2d2836106ba0d44148842908a2443c20281a3047601a410081ce8853129c3a6875311fe1d445b280c1125214040b5874f16ce1d0c5a387f5156e1a5403b824917c62f3c050842908421e145e98771080a212413e85510b391fd63a9874d06c20d440d1823b04861f6e313868e8ee7002400187530e9a1d442d2836306c20d741a8802d005200bc0b181d7039e27e42ee85cf146618445aa911101aa2d1c03a8bb8894f1d343a988ff0012000c060892902d6290412787db094e1dbc3c180a5013e11840388b4722220a42253c74d0ea21d4c5b282b90a0205ac3a185b70b661e5c43b80fd01a21dcc25383d28ee7002400187530e9a16941b18351222200a45a38b7702c601d44fc4727817e2dea253c5ed0df102fe3a687510ea62d940608929057214043a78b67015a02fc1a182ff05fa265c53a806300ae09f447f846707ed02fe056874d0ea21d4c5b280c112520ae4280874f16ce02fc2cb85550aa2265c13e806300b229d447f824b07ef05ac07f80a504ff1e5c43c8782817f1d343a8875316ca030449482b90a021d0c1fb80bf0052009c2ba85ed0df202b43a687510ea62d940608929057214040b5874f16ce1d0c2d985a506c60d4443a887b0eda1dcc3d387990fc603ec4cb813302be27e406a8b5509de120c253827f169e031c56845758b6e16cc1b0835d03ae0f4c3ed40bf87ee02b43a687510ea62d9406089290a0205ac3a185b70b6616b42d2836306a2058c4fc85750fea27ec06a8b55146611442778b47017e298424784b316ba105c13e83d90e4e33245e9913f0cca01d44cb805711fd298600180c10e9e1d343a98b670ea22d945a780cb0d9a04cc61d813f17cd02fe3a687530e9e2d9c31780be8feb1d343a985a507ee0d441b1816313f2030449487f516aa03544fd47f58b4a1d343a980c112520d441b1816313f228cc00485b713f6034c0a787f50dca298488781ab006129863a68753118e428a519c7530e9a16dc1b18361074a2d1c05588ff145b01d45bb49fb815a1d343a8875316ca030449482b90a0205ac3a78b67182e03ec36686cf0f2a2d3c568876d018e1e9c3f189968feb1d343a985a506a20d8c0b189f90e9e2d9c3a88b650b6613bc247853b169e1b3461d8be7027e305a2bac74d0ea616941a8836302c627e43a78b670ea22d942db85b30ade15e42ba8b5d168e2d541d284ef08a2123c29d8b4f0d9a30ec0a38be687ef02b43a687510ea62d940608929057214040b5874f16ce1d0c2db85b30b4a0d8c1b0835d01a200ac012802d01f602ac3ca879711fe1db43b787a7104e1fd442387e3132e04cc89d89f9052216742b785790aea2d745a38b5508a2115c1f080ed07ae09f40a783f7063a0dbc1a383cd04922c643ed8ab711e2073c34589998b9e1842148c74d0ea616dc1b08363015623fc2d985a508c211ac2338b47163209f42288405079903063a6875113be26644ef89fb0ea61d34463800f145a00cc01a80c1132e0a443a7874d0ea62d9c3a88b650d9a1b3c5a780c515a128b64fd89df0ea61d34463800f006600d401c80c1132e28b414847e7844231ca157c8930fcd0a463a7874d0ea62d9c17f855506c644ec4fc80d10ea22d943a18c3b17ce0514044872318ea220c1518777029e1f9c1578290945b1d343a98363227627e43a78b670ea22d942d985ad0d9a1b3c5a78ad1097a28b407b82a304d22bec0448109183528b63a6875306c644ec4fc85b70b4a123c2738b5d08a2042c5a38bbd1856108c61349fb8b66) (ReplayFast.packedGroup 6 0x9c1e68b1f11e20bf430b425184a2012c0198784907300942fe425181be006c00c82508f0b1d3c3a688cb001d0a46671821f18d9037e025801d00661d3c3a688cb001e012c01380df055617343a9875105220a3c2ed86130c221e140db83b10e4f1314266cb951712129e837819c8523037c3a8874d0bb61ba206fcba901be1d3c3a6875116d202fc2db85b30bde0f4c58f4103854609ba06fc04b0052012c3a7874d11961ffa025c74f0e9a1d445b480bf06c20d74025829101be040c1558bdb0be2076452242ab8ea61d442ee83c1094d040e02586d101be2f2c5f3874f0e9a16cc2d688f917ad037e3a6875106c616cc1ae84cd02060aac06f8726873b00642fe42ab8522012c4638929078209441b1874d0e9e16dc1b080ab12060e74465835113fa01cc55e82ab047600643ccc037001d0aae3a7874d13fa231c02585b706c20d8c055890300ea2d2c1cc835d0b661334081839d0555133602588c712520f04266891e8f271d5c0e744cd8e9e1d343a88b69125a140415c82910096231c49483c104a202b405f85b706c20d8c055890308da094c0b685dd0bda0e341ce87430b4a0d44241899701a2139c8a480fb16b203c43c9879902c2224c426883910da133435185690cce2d8429d8454932f1d343a785b706c20d8c02588c7125202ac48185a506a2058c4fe807516960e643c2497d80320332494c74f0e9a1d445b480bf175217c452282910501231e05f874f0e9a1d445b48b1f0bde2ea43a887530096177430885cd073a1d3c3a688cb075a139448f472781ba1baa155c2ab01ed0a46025874f0e9a1d445b483630b660d743938103125a140415c82908e4f231c49483c10e4d24a6463891f09ce1e1248fcb91176a1d3c3a685b30b5a2e9447cc4b909362d42463c74f0e9a1d445b480bf06c20d745d485f1148a075c2768ae6852302fc3a6874f0b6e0d841b180ab120611b41298291015a0fda3cbc2b703811c9e3a987510e4d0a463a7874d06c616dc1b082910156240a393c5dd13311b462f390468523006c1488b7a89fb1d5c0eb42918e9e1d341488b1f06c60d742d98105125a0274025839d0ea22da405f85ad11f2266c0598b5109860f0446384fc85231d343a7836306ba16cc082892d0ea22da405f8789176a1c9c5bd404b873a1d3c3a688cb06c616941a8804b13fa058406085fd05221b42025c39d0e9e1d3446587970032012c096c039001d012e3cb80ad0e9e1d34025899b017e16dc1b083630156240c23682530ea616942288b4b00ea04b45e98107021604245b08afd179e1084044870f17c62f0c2f2868e903310143d7c03900cd1e5e3a6874f0b6e0d841b180ab1206012c4cd87970b6602fc3a88b6906ba0414496836f0f122c7c1e985cd0da21d4c5bb8b9516f601cc03a87af118e2af45a58bb10d16184a3c4c50108da094c0b685ef014a0eec3c487fd10311e5e3a6874f06c60d742d98105125a16b42618b5101662dea368c01d003609463688bb480970e743a7874d119616cc2d6879713fa012c007801d003209423cbc39d0e9e1d3446583630b6616b42d2835102c203042fe8291003a094602f805d0986094453c404b8e9a1d3c2db836106c602ac48180bf0ea6169401c804b009a114453c8661167e2d2c31a879691f31d3c3a688cb06c616b41ab80ad0bfa04ea463c0ad0e9e1d341ae8357133602cc0588b5115aa0df4146818300dd09463a6874f167e02fc3a981f50c6a19846758ca904a21c9c5fd47db8092003a3d7c74f0e9a16dc2d286670856115c5a547278e9e1d342d985ad06de129439346d18e9e1d343a88b690b6616b41ae8357051a130c56a86d116a11c9e2618b50873b02fc3a7874d0ea22da41ce8b1f0bde0d8c2db85a506c20d4405589030f5e00bc016816313fa2ddc5d480730e4e090c55e47af817e1d3c3a6875116d20e7458f85ef0b6e16943ed8bdb19721ebc663845108462d2a3edc74d0e9e16dc1b083630156240c1ce87530ea216941a886170e4e115c3ed81a304851f6e3a7874d169602fc55e866d12511ebe3a6874f073a2c7c00188cb118e23c42ea8405070d1c9e3a987510e4e185a1cec7530b6e16cc2d287db073a11443d783d30bb2443c21487530ea216dc2d9836106ba0d441e983cd0b9a184c0d181cf0476000c0048201080a01a23edc74d0e9e10a448187530b6e16cc1b08351169623e448f802d00560f4c4948243229617643ed49298e9e1d345a58753157a1a5403b8be2923f1d3c3a68b4b0852240c1b185a506a2058c51689fc91ff21b43c3c84d0f0d23e600180090e9e1d3405f875106c20d44333866d157a090c0d5802b21511ebe2db85a5073a115a050c25308da02823c2c7510e9a176c37344fd89fa2912096c16d00ea15e4050877f0f0a224c43587af0f56054419d812c918f02fc3a7874d0b6e16cc1b0835d03b20f4c522891f163d21de0fc8c4e8f5b21343d648758ea61d442ee86128fc71f8c4ca897d021e25323f1c7e313aa042c57c487386d240a23fad0990d491f8e086810913ed1e9e01d90428f2f01d45ef477785fe15543918a1d0ded1dce2e787718bb617221c4c5d507111dbe27482a70dd51db60b5855501621f8a05fc0bf0eaf1d443a690068ccb05ac8b845fd806a003a2bac8790f2d0a4600c800e81830d8c01988f8817f1d343a980c1017e)) (q (ReplayFast.packedGroup 6 0x6a40d3800f04de061c0ec4363852a0d841ae83630bda075a14ac5e9052a0d8e2ed8a0f18d90a562f6836106a21dbc14a807104761efc02485c50b6e16cc1b185e30fce0e021b1c7bf06c20d443b7829500e208ec02485c50b8616dc2d283630bc2115c3f3853b13690d8e2f6836106a21dbc14a8071047617843f3836287031fa41d1839f001e124c1c083d4903f32fc34e8cba8edf17a414a807106a20d843b785e10485203e416886b107917ce3a988810be617d42f88b088be71d4c3a88b430be62c2a3b7c5e70b86203c02481f305ce17842ed83638b4a16dc14a807108ae0d8c89d87bf0ea21d3450e87e919c6207c61989e3027e1dbc607480f852a16dc2d98a0f0bc2176c1e9880e941f1efc2e1914e8a771fcc29d83ec94131d3c3a685390e21281e00b837a8f7f179c3df49b58ea61d445048a9b0be22a62476c53f01111efe2f487be903f32e42158ce28fd31d443f4480f80e20d441b082430b4a16dc22b87530ea231cc636880f13ee117c440866b103d22063a987511445202e29f87108f7f0a542f085db14ea1efc26286e504e61a5c167880b146e203e631842b18e5202e14a87e700e20d441b082430b4a16dc22b87530ea22a6454d8a090be2202c64547bf852a178453a87e700e20d441b082430b4a16dc22b85c30ea21d3c3a683630dd60a3c153816311da203c0cf87bf11021f4438982950bc216942db807108ae0d8c1a8874d0ea21bac153816311da0b3c13489b514f6281c8408c7c940f10ac51a49b5a102325a407c80f18c523b603883630b6e0d8454a89b500ea02ac47647f38fe629e465f47e98fd227f450785ef140d28963a9874f153218cc54e47e78fce08741128c908fcf1f9c62d47d98ea21f645124a83872e28ee81987d08fe7109c2158cb28fb31d443f987d9147529e62118ccc94ef1d4c13e866b160128963f98b130be2289214ac29514eb170c530c74f0e9a27e252dc3f5194d292e42e880c93ef1d4c3a689f6946b336c2658c1290bb21c442e4a0da036200240fc5f516851fa63a9875114191f1e0cf876580021d943e2431f96922a6c3358b42852b0a542f4874d0b861d3c389836106ba0d5c1a88a3721ad0a563a685c30e9e1c4c1b083510bc217a411e82eb01122f0c2f085db0bd2179c51a874d0b861d3c38982eb011231cc6318c6d052a0a3c15386e5101e1f1a14ac5db0bce28742f48c6d0b8a012434b845f18c61d343a887430b661694375881f098a13bc18f80d1004a0a5400787e900221ff444c87330aee286251ac74d0b861d3c38982eb011231cc6318c6d0e22146416787530ea216dc2d28539089e319c34b8a1d0842117c51a90768fe71d4c3f94a49998e231483b4a438996286251ccc73146f0bac04447c78ea6287434b87c708be19ac3f94a2d8ea61d443a78a2c8fe728e43ec8b1088bf1d443a680bf08be290c2f98b1c8f8f282c3a9874d101e1f1c20c838f0fe619a4542480f9806132c63547c7833e1f143e388410fde203c43183930cea17bc2f98a2894171d4c3a88a0a93fb17c42f98a869017170c2de87530e9e32e41cb880b11021f440f081f50cba27f2506cab3141a17d45424a1b8812196a505caab141617c45544a19872e285e000880b11021d6240fc7530ea2285c40f8ad90be22b6a50bc7530ea2286450d85ef142d28d63358a35168617d45844a23946a28dc2f78a2294871d443a6845f1485291640e867710b7220442d4a4188320f7a51fd071033d28ee2f78a3a946713141cb4a2d96c628fc2fa8b16943b16dc2d983d293fb07d42de8ce103f2313c4fdc01b0321266667484211975208e2e285bd003a0e1a08ec3f51845012601c811d01121d342e1874f0e260b3c1b089fb00e20d4401b89990482208c02487530ea227f46668c670442177c2f581e7198e32cc3e8842b11022a6454d880b0bde0e4a500ca4b0cd229224ccc9fb00e200dc01c8998904700d44fd8071006e0f5c4cc80490b861d3c3a680890e261c44167851914020f7c41188410fae079c11085e918e52806213842318e617ac65f49fd8b6e16944cc845493f700cc01a808913f519be62381e48cdb19bc33680be93f717a45e149f985d21c4a4f4c5e9048523be03b88df00f223ba03bc07500ee26da4f1c7530e9a27a44f1866b136104762e1874f0e9a1c4c08e871091fb2ccc598863314b9030613e87530e9e2c843348a5b0c662c92024c9f90b6e16941b08351007200cc6408bc71332324422a8241084e27ec64680470d3a176c645404781821d4c3a78a9913c62d1403988fd0092011c590863714c527ee2e185bd0ea61d3c209865a9333170c2db85a5133127e62e185b70b4a00e401989f9133326642f1845093f300cc5e380391902176c6458c790ea61d342db85b30b4a0d841a88c9108aa090421385e718fa0f2c1db89f795062c343358b0893ab17ac11e48f5935e23d24cdc13f0ef701fc0008a010ef526663a9874d06c20d4434a868f0bca08ea4cbc16901660ad407f492da03a07821e8c48104ce02aa1e7c3cf0b620f42494c46f2249247e23b85590b751a8e3a586a292070bfc39248f98ba20e1a465c5d10715231e282858508e216ea449c37108c60fea3c2c02501210bf600f913084a305b42a9813081bf05a417d81308097037c02587530ea21d3c3a685b70b660d841ae82510052) (q (ReplayFast.packedGroup 6 0xf2c23285a50f02115c30f836b143a012401388f1188625a4892c5d30b91310e4728ba988122882232c5a50b6e1e0422b861f143a1d4c3a785b307de196c2e985d1079611941408c3f004e2ea261fc04903622ea64728969987e313c62a8c43043e1fa2472cba9037a2e223c0c0490ea61d3430d869088cb1d4c3a783ef0cc218bc1b583d7007e187c32d85d305021194029896888cb16cc2db83cb00e223c43a9874f144e28ac47284650aa202841fc88270f01445e1468270a223186c347510f8c3e0fa243ac5cb10e9442e0118386a21300bc0da51058a16140c1d350fd803a446a87ac53d092943ce50b8392a1cf0ec430a502184e209bc167828f2041438e21083daa19b108450c50b587ea0dec854c3dd0932146424a50a3851609c284fc499092542662ec85c8a12714f424b4b1f83ea2c7a847c36d0bf941f61b6914682231d843d08110a0bf0c2412a8364a0bb178c1d550578e321c4c2ad8c50a09341e40f1504788f244a2729c49b1ca5410e1438b12a07700048258c36a05b098435c502b8bbe40aa41fc7d103c9148e41f85228e3f1c7c2a387faa057071c0d85029831e0f7280fc2c303ad2cc600a8b3115f9405e00d900896bb2d74412500d87b618d433a50078b7a0eaa654d11d03592af62738abd075a11c41d68497078a2ef264dc75d16d6063c489406f9a9e0054685406b80de00140354c7d8436266a63cc4950926134c5de4c5b886e2d62183c7190e220c1c3964c51861a1cb2443c423110e0e4a623c519219930ce087807e984f17341e083869847126460bcb3106f530362588494981712cc2498495070a134c1de8bbc92270ec44894bfb8a32131424b4bcb87620e1a5dec5270a6216ea5d2c0131c952e0600e838696f7029c0324b6b96620dda5b4c135023d2d9e17588788bef1a742fb4b65824205c409b85ba96c3069c3eb4b5fa0ae0f6a5aec76b03c52d661de83aa96af17741e083aa96ab08840f14b5188de0e1a59fc5dd167d2d3e21083908f671ecc1a34b4b8a320f7a5a4c21d033d2d1e80f81e2905b20b44224b3f87820eb259ec82f03c52ce61b385cd0b912cce00b8d609663412c0004b2f843a078a58fc1b703212c6641283da96270b6c13842e585be0b92588c5d512052c3e23d80aa85cb0b941b24b0d8a2a0332585c41107152c1e19881629227244c1d54afd87ea12748244afb851e457257cc419075d2ba63ae80012062409c573c1e503022b8e167887095bf00d482f4add847206c2188c3110e591d7e0da81b3043606dc3af4adb8436078a3afc75f03c52b6601a801d06ce003a56ac84b112d2b4e2ea838a932f1754011838a922710641ed490f85d609c2481c0230329224e211875b0729221e1ed83b107de0e1a43fc75920660e5243cc03502660492438c27504e121ae211839690bf1a8442cc869108921460b4913e8eef1d1c3bb40c3943a030a427c90f122521360248ae289f713ec4cb48418a96224a40bc7471205181e3a486068f6b28743da47fd8ea2451237dc7490df51be63a486f8825f05a4097413182d204c2399c7450e651cc63a28730813f05b404f46f78e921bda390c7470e4102960b680a48d4b1d2c35240ff82d603fa07dc16b01f503e60b580f881fb05ac07e47238e8e1c8a392c7470e491a863a586a08fc31ff43f047ef909a205a3d9c84d0f651da63f787688f4b1fbc3d2478d8fde1e323d1c8410f4520b6435882c905321ac41447dd90d61f7241dc8791075205643c8814904f221c41347a190be1e823c5c85f0f1521264388858908f21fc428459d909e1672422c8490b391fe6423859c8fef21142ce43478ff20d1a3aac7f7068d00063aa80008ed31da400047598eb20002568c75300921d3434747ff86ce1ffa0a8c16702a1028e0b680a282a7059c0a9453b8c5614ea565c629070124a62bf89289033007440c438980460e2247cc36711f1232e1b388ca814305b40504ac58e9645d24c2c36713092af6016914887c701241f1492586ce24923f2c0490fc92ade1b39126955b006c8474aab86ce43ca055c175015504ee0b8813a870f0d9c1c343e986d60fa20b1c16f02c5057e0b7815e8d771d4c35d46b98ea61ae235bc7530d6d0e161b3838487170d9c1c5449386da124a248c36d09210eb61b483ac87530da41d443ab86d20eaa24ac36d0929125e1b6849687cb0dac1f243ed86d60fb2082c17302090f9e1b583e687d70dac1f54aa98c3e40ea396c74f0e591c063a8870082bb05bc0ae416182de0582507c037141d0f460ba83d0919301244644a9f943a31f23e4c8790f911fee1a3859d22161fea3f8c34705aa1fac3f84a958fe20d1a548c3470ffa1fea543c155012529ee2f1844b00520eba22cc15522b1114e11282211e99091622c85a308a508fe11f834d04890ace57280490ea61d44159861294f304fc4d84a7587ea326a530c021001d28d602082e703e5288e02487510e9a1b9a50ec62b14c1283e310820903e126d61cb8519110341441ef47618ec2000241ec1bd02f5202e36086c915991efe3a8874d00921b9c37485b30b4a40aa3bed17907251dbe00b83788a77022417683a38e9e1d34389439f809217221c0c74f0e9a202a1b1c0490ea21d3437486e7052b0a3c2628a3e835342d40cf41a790821df20c3c01715b9012614a80490b8a0d841ae83630bbe) (ReplayFast.packedGroup 6 0x86c10f869519992a8e0298cc90d2e17b43a985b70b661694551844f199a1a741e98b08954716dc2d28aa308a22d6e3118ad09547188c4808c671473453c55946c397fe2a7a34bc697143a1b0c02487510e9e1d342db85a506c20d445ad836d0b92188c22787570dce2a8c11e8715063e28e25adc6970f7d2ace3a7874d0b5a169489749fb805e0eb234bca290d2d208610089fa8d2f1b4483286c30d2e1b441b48bb50eae1a743a9875106c20d4411e8ab316b6087c4104b5b98d61afc63a4a2980920da485249fd8fce2f8a34bc75706d21b0c1d8804921c2014c2f6875106c20d445d6823d19d2456c5ad89fd0d2e28a25d6c0490ea61d343118bad0d1d2d6e02987530ea20d841a8823d22b62aca361c75716b61b0c28c874f0e9a1c5451b86d105d6022460d852118d528de51b8c66976b01248704bad80921d4c3a6836106a2112c311823b0d212e56010838696b72ed45ca85b70b4a1d343a786c30a321c44311844f0bde2e745d88421155f1d4c3a790128d8701243a687510dce1b0c2f787530e9e1efc3ab8aa30e2a2d6c17586c1011231d2551c3b1091e14f487e808918be0edc63146c38d8624ae3688aae90432a8c64446c386d201242fa85c907621b0c3a880490e9a1ba4147836906c20d741ab835121c2188c648882108321d5c1ef90d720b62072410c5ed009224ac1d5914d13ed1b0e1b485ef175a0ec402980490ea61d3c2db85ad104243f420b87570b92188c54686c10d862d32546c36103b60d4411e8753195e31d467683f5043e2a32410c0490e9a1d4437384c50da217bc5d683b10b6616b424c8cb5097200841c383ef07ba206c410885720d218e4360848d19bd32d636885b30b5a12f2615c6d1196a3352495c04906c20d7481f83aa823b0474615416982d20bec4954bad80a62eb28a2c6d119a944ee0c1821898bf022462f4bff8e9e1d345ff5075a0ea0f6a89cc1bd0335315615180ee97ff1c443898519059e41da5fcc41317fd2fd613d817e957f02dc6734aa7802e2afa05bc6d1016d014e50e805287472fe46578363954e328c24f8bf480a744ec1d182cf06c6014c10d874f0e9a0d841ae835706a21c4428c875718aa08f48a7913918ce435c8a1c41920ed0e8e89d83a2a27f106451f513b80a60d841a8861b0eae08f262ac75718aa1efa42ad07310a944e602487530e9a4442898c28f04ea09ba897c7130e2244b61758540997f186c2e44b5d96ba0f6a62ac05300921d4c3a6836106a208f411d861b08961a3a5ffc01d11f121d602487530e9a0d841a8823d0476111434743638c3e21d41b14acb827e01fa1b1c05306c20d4450d8363087e1104565436394361064660805304361d5c1b18c7495971d5c1214aa186c20d44014802f0485014e0298aa10eae31d456580889543014c30f88758e9e1d3435f87110a7223b43ab8c6a8f031afc65145fd837a0672061c2250335014e0298621041200dc0f740b78d7e334a029c0c30f0216dc2d985ad0b4a0d841ae8c55197e44b48979131039e21d41ea84b900a6115405b89f715422ffc653405381861d343a7861d0e261c442d685a52262150408d803506d200a404880530bf944c636880c2a25f187489680c306d201241b0835d005e06c42e485cb03b144b606183690092421e2e990d8997f1e045d840538ea61d3c02980550cc1117e50a87d6863f117c3a987510e9a0c7a62ac0c306d2174402490d8988719a455a4bff99a6126c6734bf9954e337c24e8bfe954f126c2528bf895431d4c3a68aa7154219a454940b786c20d741ab8351016e0acc86b4c3f992e08845f34bfd86de005c0374bcf805e073a5d4c7650339270650e87f313812aee21090ae94ef109c2108bce93831f9c42642b38442087c5e140c38ea21d4c02480c30b96184c30882b30ea61d3c2db85b306c20d741e681cf082629da159c7530186172c3a782b3082627020d2c1a50dd128ee51d81e29553009c3ff4a018ea61d3450040c3818617442db85b3003a104c544c3d3070d2a1681881e688bf19b43a987510e9a2acc3348aba8187117c2d985b707961e042d280c3089e23c44b4445f81861e046558ccd197e338c1db845f18aa174c5428a8906ee004400a908717f92a263a7874d1006063c1ee85190c3a1c42542c7530e9e0fbc53bc2150cc1117e3c08cab197e0edc50e8c910186333422f8ced00921afc66d836d21b1117e00b87530e9e16fc676845f07de19840fa8a7706f2126424d8cdb09261314542908907292a163dc86cb030129de3a7874d100640c40f28a4f859e1c4a22fc74f0e9a0ddc401818f07ba146438840c388be030c50d4a01944e28045274a278cda1d4c3a68a630cd6299a50dc61f007210241f449f78fd219b42f949698ea61d344fb866d150a19a4544445f8c3e1d4c3a785cb1435030e22f80c312d2174c1404391a066418c1c8496986d6187c1cf4465804e1a5a22fc5d11551030e2328781143a01244b481b1187e2ea453b8c430b6616dc1e587530fd2117c061866b144d2ea62d985b7079632ac65f8ce3076e2ea261fc9690b6616dc1e5861f143a102461f5127876e0ddc8bb83929887322c65c8291188530fe3c087530e9e196c2e98c3e988710641b14a77809225a40d885b30b6e0f2c232861f0e9e1d3462f8c6d18c61fa41db8a7707c21c424b4c5b30b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x334481e87b720620adc04d8ccd0b7e1d3c3a685b70b4a113c5138a4f03c102de05b85cf01820d841ae8792816f014c14085d50c6e02dc67046c58ea21d3c59d863314bd18de0608281031216dc04d85ad21b617542df8053155e1d5c31b8ceb0d3a2a3450e8c968c6f014c35f86350d3a33548a78c6e8c6b1d4c3a8874f0c6a2b3c3628b6285030a04060441d80262fd2060c41d018118d63a98751101517d601487fe8be7005c1bb44f9a20e1fe21bfc04907562a844fb42b78d7e1b4466240c189f20adc029809b155e16fc3a7874d06c20d5c50e82190e221c4c28c82cf018219b41bf85f303f217d40f087d70f9e2ae481386350c6e327c00b81810d92334231bc74d0e9e16fc38982cf155e03043368053013617cc27c82b706fe07e40f087110a321f5c55c863506ae0d8450e82190bea1d4c3a885cd118a334434e88f68c6b0d5c1b08053143a086404d837f0be607e42fa842107ba18c45108cc08be728746408421153d0dfe62684211895030615b835706c2014c50e8219013616dc2d2844f09f22abc3a9874f0b5a03045328b450d3a18d459284170b9a284a060c2b706ae0d840298a1d0432026c2db85a5089e13e455785ad103e18dc060841706fe17342f98a1390ee322a40fc74d0e9e16fc38982cf0e22146415b835706c2014c50e8219013616dc2d2844f09f22abc3a985ad144e298c34e86310182105c2e68a49191517d63a9874f009619a453944f980a6026c55785bf199213e450e8999191a2ffc0298c8d0092086c110915b17be009c0d8457789360de227ec21b228513e60298c2a856f014c04d85d50b9e0adc675881f00a6338466485b70b66169422783cb133217ca15bc5b7013616b486d85cf0baa2abc3a98751056e3344663869d09f213f431b86c10d9229c40c58acc89fb331c6688c9f0ea61d3c2db85b30b5a28b41e586d1198a12e424d8b4c89f31d4c3a88a1314610ade2e785d5155e0adc05bcce7194e0fd405b85b7013616b486d85cf19ce1d443a785a5089e231459286c116450ade2ea82b707ea32bc27e841d8b7e026c3688ab2856f1a7405f85b7013616b486d85cf0baa01243a987510e9a1d0c2d98a31166a28bc15b85f516020f2c5648b7315aa2ca427c854d0dee1b9c43d9001164215dc20e884a95ab16cc2d686d109712b263a98751142528c63a987510e9e2cdc51885f116752b0e01a813300d92abe2df8ced0d7e336c3ab914f18e528261b0835d179d21de029887719c123b602587530e9e310c54e4875803204cc0674381817e18c4025409b8e9a1d3c2df87110ea201243a686e9051e1b9c2628519141216fc3a785b30b4a0d4438988ed07020b3c55784ef02be28743ab88751836300c3ce8bc3088200fc014809a8f3b04fc08a879d01b12abe02487510e9a0a9c37443818b7e0e02551c1a700fd2a2601c83ea94eb2d8403f4a098b7e282252bc04503e1295602281f2945700e420283e89127086403244fd8d3a199c2db85ad07ae13f444984211442436c2ea8a7514a9288654f8a1d00a61d4c3a8874f06c20d5c10c8c4b03f229cc47bc6c114e1224e33383d70b6e1694227869d1441207e02986bf22891efe2db85a508aa014c5ef869d14422f9a379c5b707de169422a83db103a216c379869d223e1cc65108c3e8de716dc2d68053082e0d841a882410b4a11541ab86f30b9a17546458c4f043207e450046f38b6e16b4029841707de0d841a882410b4a115402487530ea21bcc512822119160aac3088a9f07620e42379c5b70b5a014c20b83ef06c20d4412085a508aa0d741ab8a0104321bcc5ae8c8b05562b9454f89c121ad1bce3f3822115ca322a361c3ef19222f8c5ae87570fcd1a5e3688cda829f13f40a78b5a8723108c857414f8d86053c55186970bda106437983ef07211bce00e85b70b662a22361c4fd00921d4c3a690a109fa2a8c20c80490ea61d34311869104361b0a27ec5b70b4a113c3df814f1546322434b85ed0ea61d443a7874d0b6600741e9838707de207c4498b710722106c211841f0de613f458e8b1b0c66295c02d88f701421dfc87b873089fb17b42db85b307a62dc400e838707de0e4420d841f0de61d3c1b0835d0be21b0427e8a2a8de71d4c3a8874f0e8602fc58b8b150e3a1bcc56a8730903f014c3a987510e9e207c58b86c11629295602987530ea21d3c40f8ac894431d4c3a88a20872301243a8874d072128865578b428f7f17b42db85b307a6053c5518c890d2e28843df83ef1701288666087530b6e16942278ced11271a742108b088f7f330402487510e9a2d6c20c839187b60e4440e414f98ea1a5c64485b70b5a014c20b85b30bda0f2c5518a1d0f7e0db40a7889307ea287402485b70b4a0d841a885c90c461d5c227823d12d232aa449c0530ea61d443a7836106ae2c045828b0318ce1b3c2f88a55175a2b0a0a7c36d0b6616dc2f683cb143a014c3a9875106c20d5c6608caf07ea2c045818c67112617c452a8be7144208640198465029d322634b8c750f7e28740298cbb00921d443a6836d0dd20a3c1ca881120e61d5c2e48c6f0c46456c0cf4c7580921d443a6906298d70fd4633c7530e9e2c043198b04975b44ec5104aa3954610646598697175a01243a8874d0dce13141ca4bad943a320402487530ea21d3440890730dd20a3c3ab8c67033e) (ReplayFast.packedGroup 6 0x28e2076c291039e06940cb809b029e28741b08351047a03b464588770f690a460d28197143a2e7404d85b70b4a11445ad829106fe0acc54f89c1178d0ace50e819706c20d4411d809b00a61d4c3a782b3109a2a6454e8cbb0c661b0a1bfcb9d14ee1fcc5f14291943a06940cb836106a208ec2db85a508a2026c0a78b9d00a6322c67088c5052228941f141cf834a022401d808f0036003c83e85c71565069604d875300921d441bf86110b6e16940d281cf08a10dfe04d814f0eae31b20d2c09b029e0dfc6368429034a0e921f1cce300a63384645836106a22f6c120822111910e96029809b029e33845ce85b70b6616b420b83cb194e0fd44788afe834b10a41d280530136053c6708a1d1916023c5ce87530e9e0d841ab81a504322994531863116ba086c51387ff07c6338a214c09b029e32e45ce87530e9a2314211869504722f6a0d2c3a50046026c0a78cb9143a322c0478b9d0b6e16cc1e9838707de1ffc5ed81a50846086c5ae43a58136053c50e8c8b011e0d841a88877074a1ffc0d28b5b04810e962db85b307a6014c04d814f19c22e742d68417194e23c4635437f811e2e7404d80490ea61d442db85b30c221d5c1e6837f0ffe318c0298c6f143a0d841a8823b17860f8c21187e714490dfe3ab8c6300a631bc1a8835d06ae0d8450e90d7173a0dfc11d8bc307c6108c3f388c886ff1d443a98049013616dc30881cf8b660f340d1c08f0ffd03b604d875300921d44309836106ba073a047cb9d0136014c02487530ea20d841ae835706a20024001808f06fe03b450e814f153e323486b8c8b004e184c5728429178e068c10c842307c63244379806881db0dfc047809b00921d4c3a8836106ba0d5c1a8802f21ae288c1d283a10c2231b423280ec86ff026c02487530ea20dfc30884cd01361d4c024875106fe18441d88613036e023c4808a9e86ff023c04d837f143a053c645437f86fe13361d08a2288cb189c568437f811e0dfc29d8c8a86ff065c51183a506c200a4005809b00921d4c3a683510b9203b434a8627047503b61b0835d03ae0dfc5d8408f8ea61d340ed8465011e453401480ed05661a541d28a2281db11945c4808f03b64534232836106ba03b40eb8abf18ea1332076c0ed03ea078c3e8901b013601243a9875111c9023e23281db06c20d4431b87e9047a023c5ad48e58c2606dc0cd47e988ca03b40fa80490ea61d3439387b48fb30ec41c947b58fd22e7404d814f0fb201243a987510e9e1d342db85a5089e232414887b50c220ec41c9880d2062063c0f283df059e146438a48c98ea61d3c3618a9c8fd3026c0a78b9d00921d4c3a8874d08321a5446286130c2206dc1d887e918c61ed484547e9884224aa3ecc0530ea61d346708cbb0fb2106434a89988fb3026c3a9804900a631bc0ed874d109a456c393c6230d2118de23280ed03ea2e740ed80030136014c02487530ea216dc2d2836106a208ec22883e30566078c3e887d72066406c55c86370c2618440db83b111fa23b453b86c3072632ea361cb5d0c622a6231bc09b029e2e740298cb917b63384462888714b60f6a232c1db06ae0d8402980ed043207d45ce809b0b6e16cc017802715ca053c65c83d317b6338421181a504362d741f783f52216329a0d2c09b029e32e45ce8bdb0846014c67085b70b660f4c2d2845107c6338c4b486f3221623c2076c0030136014c2db85a50c6e1194076802f029e11440d2819115ca068c5ed8ce107c61fcc67182211449069604d80ed005e053c31b80490ea61d443a68877034a184a076cc7501da119431b809b0e4e053c361472783b60d841a8823b0ea61d340168a090d8613341598695074a43fc3ec44cd8fd20e8450542b383b60acc4fe40ed88ca0d8400180090136014c2db85ad06ba064447280490ea21d343738465006203b446444658c6e000c04d80490ea61d443a680270052053c3618191036e119463a861107621ba414784cc8d87026c02487530ea20d841ae8877039e184a31bc6370052026c3a980490ea2000c361819108ca18441d88027036e1d3437486e7051e1c9a495cc73120331d4253828f119123f60cd8c728c6f026c00186c30322002402985b70b5a0d841ae8637005e239605581d70556238e20b80688d872e1404d80490ea61d443a7836106ba1b0c0138029029e073c30988e5140a2b8450146c383b6026c02487530ea216dc2d2836106a218dc017802d229a28240b180ab0c2623944ce88e313fe01cc5bb463783b601243a8874d06c20d4431b83e3047606ac3744637800600245ce863717c61fcc21486c300d123de04d8a28903f0da404d8bb4901700ec54342b78c5628d205bcaf70212264a04dc74d0e9e16fc38982b70b7e02dc04d880b17a6240451b480b856e026c2db874d0b7e01243a980b70d1e1694038892b08a11e4e0fc8ae88c6b04ec03542b7943a16fc3a9874d009202dc348821b0d1e10645ff8b8c850317040074189897a0e12060c7530e9e23f205bc0c100a60d841ab80b7030a287410c40b7943a026c02980b71992333406082810b9e06246688cc70d3a18d2140c09b016e3204029809b016e332462681f9199a1d4c3a8874f0502331c34e8a73056e29c231bc5b70b4a0d841a884550482280215bc09b0d823342140c053013602dc6648c4d03f203040db85cd193e)) (q (ReplayFast.packedGroup 6 0x177c0c8800303651e0601783ae8ef31ba437785070e011d5e2f591088d2f1a5c2fc47538afe161424b47518a72125a05fc505017d1d3e21383de8e9b0b043804207840e0b7616e81f081d70cc407587438b12058a398c4270deb0f7c3bc807e8de718b452b430384ba0c0c02d46eb894a0de2117c027045d1b6e0b7817105ce047a368c01f02e205cc864422f845e0242362c49d06f51b0e01080ca8d3f05c40b980ca8d2f4224429467b8b8616f4331865d08f21aea336c58902b918de28186318b0a0222313c5e10e6e1b9a30cc2a70c271bac2e3c70d04e516ee29c83ea8b6f0fd41ed45b3861e04ea2d6c03f0c520faa2d2c2c10e021b6c155453b89d2124a28ac2cb21dd13362aa84b191661c921f1c403221d0e8e28a82cd02090e7e31f867b0d710dfe00c80c886cb145438043638a7212521b0c03703de0ca40f8435d8bb21a9c34943578ab2157c24a435180da019c12f80aa863f16a409c84b105cb033c06582c521890ace353865e8557187486e4047808e417a148c047181509f60238abc829f011c5b2411d808e31e2076c0471779030602382e4817f011c48f409b808e231a047c04713ad022602385ba80b70d94023c0470c520dac04d839e80b30fbc20c83e880a702dc4fa404d821625ea025c017009329441bc404781da011c02586d10091012e02985b70b5a007420b4049808e2e742d685a5003a006400d804b0a82012402685b30b5a12ec1d18cdf18761484593404d8b6616b425d87510e9e0d741ab8363051a2cb402c8b2a809316b42d2804b0a82011c00d801d04fa03b41b48b9d0136014c024836106ae04740a785210182438410c404b817e011e02387e501d9011e025827d173a0acc1f1837f1826011c02d804d01122ee2023c04b07c60dfc609827d01da2e741b0835107ea302401982ab099a2ee41208c0f084e1a74023405b80960acc1f1837f1826301c5ce85b70b4a0d841a8803317721154120842704422a2a025c0ed00b609f404d8a29173a0fd40478b9100962ec20e7c57b064a210a02dc05b039e03b404d848314520a420e7c05b06fe419202dc5b70b5a014c02d8417011e012e3ff8667009603b41b4809b009216dc2d2836106a2115418f90e10481022621386f280b72e7413e81cf00961d4c3a88b350e9e2cec319805b07c6026c0768a29011214ec3ea82908a7719a43358b5c81131d4c3a88b35039e0d841a88c910d3a19ac6458a8f15ca08f202dc5b70b5a014c02d841701da023c02480890756133604785b70b4a14ea044c35d01da16dc2d6805300b6105c155836103b2012c26685c707322d6c0768369011e01241b083510ffe2b7c1208089063e06c463945c781da023c02485b70b4a0ebc29dc7ff06fe1152266c5b70b5a014c20b801d01da0da4047879880b7012c13e80530ea61d441b08357166a1b141f182188097012c00e804b04fa2e741ae83570eae13341fa8c5f0032006c02d44cd8096004407686d100922e740478c9b0f0232ba025c04b056511964c189dd02122bb2214c53d02410f8e40f80ec80970dfc02543819262269c08689a486ff23dc076404b806600d4076837f00961a5a1bfc08901da023c02485b70b4a11541d784c5173a1d443a7874d0b5a120c2a087150dd20b3c147875718362f0c290879c809700d4044804a8297123c2a0404b80660d841a88037048216dc2d28455006a052c025827d173a014c1bf81f50c320e044f183e3027e011c60f866b11910f8e3df8bc315ca2f6a1c0cb9d0ea61d3c33684270cd22ad43608be686ff0d841a882410b6e169422a80ed173a28041bf84270da22f5a1bfc36106a209042db85a508aa09f4512866b0e610a4634b80ec834718ac17681f0829b18c44ab414b81a216941a8816302be00ec15980bf8032006c1ae835700b70a3448740598d9e2b1a026c5b70b5a014c026404b81a216941a889df0096058c02985b70b5a09f40e7804d8346105a025c27d039e02fc02586330e9a1d0c148804d00b2245c486891902ce0bfc2aa812f00b61eac3d6909d119a11a4446825308da0284391814b029a0d1c37a87f680b3013414880530b6e16b413e81cf082e02fc02586330e9a1d0c0b582b90a0201641bf814b029a0e041f182ff0aaa04bc3d6909d068e1a7c3fb43e392b6016c46b4381829a14040b585b70b5a014c13e81cf082e0dbc02580bf0e9a1d0c129846d0f120e041d2c84508d202921c0c5550a9a26041be898a86ff0dbc4d4894d00b60bfc2aa88e1025e1e243d689db111a0df439186cd13d90166026829104fa073c02c804f0b6e16b4029827d039e105c00e82b381da0da4047800e80b316dc2d6805304fa073c20b801d017e012c31980ed06d2023c3a6895b05fe155409787ab08d202843ed88e6809b16dc2d6805304fa073c20b836f017e012c31980ed011e1d34026806300b226a448c88e701aa1e245358a5907320df4533809314d201d43668be6852316dc2d6805304fa073c20b801d01da0da4047916b020e16b402580ed173a1d342d286c10da215041488521132a249c15c85010eed0a4607685b70b5a014c13e81cf082e0aac05f809b19a628a434e8cda84fb014c61580ec839f0e0413e40c18ea61d3c0608a5d14de18c453640c183ea1d4c3a78ab1018106960118190829f014c66a83f5194503b60d280ed0c46) (ReplayFast.packedGroup 6 0x2a44127825313461c744f845738b6a05bc15a851513450b4e44c8732816305bc0b88315063626fc36c87e280ef05bc157810902ea237c17987bf06b605940b8835505a6268c12782b50ae61f8c03b89f10e9611b43bb8315137e1b644f985f107ee029405680b10f0626ec3e4879702ee0a323bbc2b5049e0d1c37dc787014901de0ba816f11be05942dc835f0d7219fc1cf89e1012e26dc2308077062e2dbc30245738f7e0ad40ba816f0212237c12782f302ca16e41af874506362a441a388990f0e02942c9846d0e6a27c433386b885a705bc157810902ea237c3df816502e20d542d786fb05a60cf415682b9137e27cc3d989f108da1b643f186dd13de15cc399889710961cb448a42d3855e04240b7817105a60c5418d89bf0fc61c844fa816f0db227cc36087768c670d7c1a786328e430d542d7872c8c6708f43158716873f16e41af86810d710b4e157810902ea05bc46f81710b720d7c169824b0492094c1c089b713e20e7c35c86810e310b4e15781090df605d40b788df05e616d40b283470f0e1c6c4ec82d30a2a27ca169c2af021205bc0ba88df02ca1bec17983470f0e1c6c4ec871d13e22a543f58a91111e0d542d7872d055e0bcc084816f02e20d541af891513ea205c39186cf0c6626ec1c081830432076c169471d8b720d7c30691288e3711ac05246fb82de1d2c3a489f10f6627ca366c6290b910abe0b883550b5e0abc3968992855f05bc0b88945063205d446a87bf0b721c6c17a82af13221c5436685ed0df6092c124825312aa25844c7868120591bee28082b90e8e0594548887d0d821bea366c2b90a021d1c0b8817511aa05942dc835f2252263c1298a9110fa1be4447817106be16e4894898f0e3605bc2d785ef12fe1c7439087250d9a15444c4846506fa43a438b471d911e21f438e86c10e451c76280871d11e120ee13986e3092d0abe38d82af0e291fe63118716855f0bd43a3816f02e2251418c817511aa1efc0b285b906be1b644b380d3055a1cdc35c898f04a62a54149c2af0525133e3fc883b099d29260ba816f11b6094c4e74a3982de05c44e8810b12f101360b781710099241e0b7817102e6241c0858910946f264408489f2922b04242aa89f48f7f05bc0b88173122a042448544f98e920ae428084f90df11ece2dc835f0c1644a2302c0a308d21d520a9c0d3055a1ecc0a9404d809a274a136c5a70b7200f4022845483930a9413782a50c461cdc13685e50dd242b4163860513d21c4417181c90afa0b1c28385e5036606bc001800b005e00ac11585c909de016c24787010d3e173c14646058bca188c39b82a5215a27a4171826d0dd2141c38081c9036606bc005822b0556016c2d78c508393179415287370dd242b428387010c4627a4171826d0f7e18143fe81c90b92455402d912b06d60da42dc845093d30a94139426d85b6247c186826c8eb7108488d838b07620fbc3ad8b4e91270d7c1aa817102ea224a344c3370d1227a22aec55d027528d651a8e47093a3cb22d9c55d0b6528d624d849f1c850b6616c827094633554517c6bf1ab91f6e50987da945b0b14062850f020928a61108674944f005c1fd4a25858e1c02511c50f0971288620183ea943b454405f905c8deb109c11286f494270eb423883ae9417315c0f24a098c3a1c62502ca7503cd280e1f5846f07d92806143827093ff109c84249fd803a2c2a4fbc27113db0aec13949e3880a0f9a4efc629060d18de2378357092e18dc24a49db89562aaa1c4c3670711275e17189c1854209ca4d4c3e30afe0faa4d3c5db167126960148092933b05d40b883550b7216bc1af841700d6265410c4999847a02424cac17502e2006c033498b8e6e45524c0c17502de0d7c1a780970126009c11e496982de05cc0158c548fb342243ec495b82ea05bc01484410125255e00c806692471394249491d801642da484c17502de05c404880970006444a05cc35b06be076205ac01916f202d400e801b003205cc0b889090b6a16bc48e80b90986248a48ec35b06aa05cc146891c816b007405a8b8e929b0d6c1aa9160816b004400d8b8302ea05c43b4800116d6201c81383ef06f201ac05a81f5030124c60698b7c809302cc058804892570a940d94927876e2e4a48fc2db0e250b0e16182bb03650bf600d909682970a2c17e40998aae15f40a54097812e002404c491984de245e1808272921b172c84c49018846286247ec00b001a098c12b809484ff0ae428080fd04fe028a47bc36906d611c422848f185721bda476c58d02c50586478827321860cac0b084e311d923c619880eb02c223b62c184969047101441148e78a16140c1d648e58dde1ba426c87008427084c106805a8423082c108805a91c300fc22083e891af009c2f28adc919b17a42e448c98c4a11141f448c788ea15fc22b48c58036102410a806890ef06cc19782bb008d214e5518860909b00dc10081f08fb70f541d64361840207bc0f883610fb52086288850d0711207e316832f064e29523fbc68f0d321fce12d91288fcf008c2ea8ad307d6442c285857f0aae11c404440bf8afa02fa3edc01b040220843ed87e703291fa610d81ee8fcf0c0412b805a8fcb065416181908fb7080400d8821058606523d2c7a510491f5623e86ba8f7f009c2f2823903691ed62af80888f3b13b407a4789838e))) (q (q (ReplayFast.packedGroup 6 0x1eb43f58346826305d447980a114a6092c0b989210262165c1fb413182e62484095866481f705c403540a1825605d44798173124205bc4e683a500ee16d41ad83550142014c3a3855502920d141278253143e2bcc3fe86510e422bb4367850108ce2b040c1828d015a04c442887a9028615d407d41498142014c2aa817511e605bc4e680770c5e169c2dc814915e61944576846704a211a441480a307f201c4039807507ae2a04577868308a909460ba88f300ee0284029814915e61944576812b02e624841ad83550f5609443b680ad1582085414641498e8e05d44798173124205bc4e683a500ee18bc2da835b02ca052423687210e0217b417bcac50df621b2050c12b02e6248403b864f0c8619645798aed0aa602843d58131015a02cc57885af0b6a12f441d8718814305d4479846d04a601dc31785a70b7211a4414886901420fe43508071084e0f5c333845515dd04ae1d2807706820d0c17d82f702560bfc5298ac115ee193c579817511e611b40b9892100ee18bc2da80a507ee1e1c280886d0e421a942f68a248feb094c23687f4906f05c40ba88d512ea0e9403b824b04a6255432787c88ff311b442c8ac48f9305bc0b8898f021227c23d9c61b216d1c861d2872115e9014e1d2816f02e2014a3cbc35f069e07c40f6803d04851cd610181ec8e4305bc0b88a368e3f0e940b7817115ae26f408589648e3b01dc30e87170bd2194e30e86528e37176459c46f782ea05bc4f088fb00e62a5a35cc61b0d4e176434846a38c362432342c35f069e08ec2f282408cfb16e41af834f0cfa1aec2ef823c8cd3094c350460f84a611b442f45798c3e00e420483ea89f316e42d7836b06ce105a17cc73705f10e960b7817102462dfa03bc16f02e2048c03b8b7e873f0f3405a4399a0160f6a191c423043a2d72157c42704422d7203bc3550b5e1cb403b8714816f0594421407782e201dc05b810f02de04342d783550e5a252c2a3832302ea233c157894708da094c3a58165074a05c40b78173120a13d428089430dae2522191c077016e043c0b8816f021a0d542d785690a3e14742b58943127e19a40b88077016e0434087816f06aa16bc19182f50e5a252a191c0b700ee043c086816f02e215b43f1856b127e1a3449983170cce05cc482856912861b5c4a482b902ea233c157894708da094c2da81650b72426c2f685ef12760e641e942af8b720d7c35c87210ff102de03b817502de05940b883550b7216bc1af8907016e24e446d839f09f228e415c82af0b2611b423089cf138e1ae42bc86830e5a199c3f189ad009a0c8c12482ff21f50abe1578077120e13e451c850105720e7c0b78171016e24e42a4816506aa16bc307884b10f61bdc39686c1009919ae3ba80a48c1f01dc0b780b70ad2147c28e856b1396271c335868506aa16bc307466b86aa16bc334c6690b4e16e422784e5198519a6314860f8e5a1c5a2bcc5b906be19fc35c44f9873e05bc05b807702e21c6c2bc84f90ad215b44e586d70fc50e7e0b780b706aa16bc3a3839e8af305bc05b817100ee241c2da835b09ea13fc4e589c30dae1f8c3808579149205bc4e786d70e3605d446d85a70b720d7c1a785ed0c1e268415a80a50f061e1c3e4886d037e1a8c0cb86670cd619a44d689c7047a0e64227862d0e3115e62dc835f0af11c6e0b7817511b616e41af846d08d6273c4e185798c1244a227cc07702de05c405b89390a9205d446d81650b720d7c2ce877509f2273c89487b30c1226844e1824f0e3513e60b780b702ea236c129816f02ea029446d439f8e5a274a17cc6230e3102de05b82af8e421c5205bc17100ee042c2dc835f016e25dc39b86b8816f02dc03b810b02e20d542d7839f14720abc03b89070a020ae40ba81710216234c23682530e9602dc2b7816506aa16bc1af84f90ff617c44a7872d009a1c5c8a082f90c5644ec4b1439f82ea05c408588d308da094c3a5856f120e05bc0b283550b5e05cc36c86d712ca03cc4b980d3055a304427a872d182a1c7c02642af8a8e1cb44bd40b782ea05c403b810b11a6241c0b7833f064a05140a08321063a1f8c4ae8965073e1b644bb8a3908da09fa03bc16f02e201dc4e6871d15e602dc19283210fc60e7c54040b782e201dc4ba816f139a16e41af871d15e61ae439080b705fe1554333817312420abc57a850105721e5c0ba88f302ca15e43f1857b0e6a225c44c884b152211841248aef0d062a022bcc5b906be1ae40ba88f302de27340b2839f0cfe2a0457782490af211843fd471d82e601dc49082af15ea1e5c0b8897502ea23cc0b789cd02ca0d542d7871d0293094c15c82ff106e05240a383470f0e028241bc2ff0aaa11b4129850105721fec2ce81450eea0282157c79700ee05cc490817112ea05d4479816f139a16d40b283550b5e0abc15a82ad143e2b5c3d986d915e61f8c236872d0a2a02dc575855509fe073a3cbc07702de27340b883550b5e1d1c38e42af80ee1fac3cb82af02ea23cc2da835b02ca0d1c3c382d315d61c04304883715e51fae0b789cd02e20c9418e87e30db22b5a3cbc17100ee25d40b789cd06aa16bc17f871d8e5a02da169c7870e350abe0ba88f3049e094c50f87b315e501de0ba816f02ca05c43df82af02120bcc46f80770b22166427a84ff0a0227bc4ec89f301621b5c3f182d30ae6) (ReplayFast.packedGroup 6 0xe9403b862f0b6a0d6c0ba816f00a6042c08688db13a2027c38087fd0bda273c52480d2813f01241d28053021605bc08689a1074a0124029810d02de042c0ba88db049e274403b862f0b6a0d6c380809f014a05bc0ba88db06b616d4380809f0bda05cc488824f056a16bc3c187870aea205443684fb0d4a27244e78609138613fc1dd888501fd027e236846b139e18244e1405380920e9403b862f0b6a0d6c0ba8171013e1c0402980db120e234c07c812b08da11ac4bb860912d504ae0ba817111a6253c127812b014503e60ba817111a6253c12782b502de24e41ad85b50e0217b4317816506aa01c409f807300ea05144ae896f026225dc3a58ac50fea21b443788650f9a03e40e080ad02ee09dc14689628263176c2d385b906be0d3c30486a70486115c5be84ed13f504ae0ba817111a6253c12782b502de24e42b7835b0b6a1c042f681650b5e1e0c3c387750aea205443686a512ee18244b58b6d09fe0eec2ce80ff06de150c05684c312e1036e1ad85b500921c042f683a500ee05d40b7817106aa05cc08788cf120a24bc15a824f01b6251c30486a712762ebc5d984ff08d604ac3e581c1037e05dc09880a30f0615d407f80ad04f60a3449a4131832e05bc0b8835f069e01c41128243126504ae0b8817502de233c2358173120a13fc2d385b90f0e1fbc05183b900e20e342158457127d036e0b78171074a01240878175119e093c03b862f01a5014e1d28049013e0d6c2da87010bda01dc3178053025605d40b888d301b625da095c35b0b6a012438085ed074a01dc317817502de05c408788cf128e036e12980d388da0bda04fc16f02e228e4087894880a716d41ad817100a61ff44bc405380920e942da835b02de05c408787fd129101261d285b506b605d40b8804912ea235404f824f04a625443e480530ffa1c82029c0770092027c1d2817112ea05d446a82530f92092c4aa864b0c7e0d140b7894502e6242c451850100a603f406980d512ce04ac4c640538092027c41b805302e205d446a824b12aa01dc1d2897504a61f2432889830aa20d0c31784b10f29028609f814701b603f204fc07702e2012445180a1013e01c40b7894502ea2354039896100ea261c06f81098b4e16e41af834f0d1a1a2412084550ca6187413683ea81630f4c0eb81d90bd6449204fc17102ea012446a809f01461dfc87b878712ea05bc4a2831902e6242c1d280b10e4209fc06980d50286259c4c687330dc61f8a058c0a102e201244ba816f128a0c64451807702ca02c4098834705e2255432186550212037a098c171009225d445183a500ee05bc3a587450f921f8c30e864702131b542e440b182e605c4024890b055a04c44b340a18e2a05c40b783a500a602842a88465009225140ba88d5114604244c380b100e62584346871d0c6502c6024817100a602840b7858f12ea0bd43a3809f128a0c640b9890b02ea23540b280b0821305c40248053014205bc2c7897505ea1d1c04f8945063205cc485817511aa059403a80b182a6259c36c872105721812050c05302e201244ba82f50e8e05bc4a2831902e6242c1d280770c5e05943928883111e43dc54882ad0572259c39086d90fc615ec399409f82e201244ba816f128a0c640b9890b02ea23541d280770c5e16d40b2859b0b2e119c23684650f921944326805322821c944478a91056a0ab415c895112ce1c84305874c80930e9403b862f02ea05bc05087bf0212237c0a4825100920cf418b80b10e4214040ff8053122a205c444888b111e15d423480ff0cd603f405784611336027a0ffc3a501421efc084814904a2012405887210a0205bc0b8831b0fc60c5c4db8315137e0b440ba88df05e601dc31785a702ca16e40ff87c908da0b4c1c086590caa27742a982ff10da1e1c415884b01460fe4212807107ae2784346845485ff05d40b788df08da22a41af834f0d4a19a42f8866713460bee0d086e121c208f2169c46d03fa1bec3ef41ff82ea05c40ff425182ea05bc1d280a1021201dc0b8874b0e8e1f244fa81ff8c9a193c035414982ea05bc1d280a10212237c12987c900ee05c412583810c9618fc12489b71152283c33e85c8809305bc1d280a102120bcc3df816502e201242c884f50a0213fc4f7872113b21b5c2b990f90fc501260b783a5014204243df8049055a0ae44df872102631b6406fca0900ed01260ba816f074a028408488df05e61efc03b862f0b6a05940b885b90eaa2a4489183470fba20a4434888f213a0b4c4ec81310eee052402487fb122a154c2a7846513d619341be87c907aa17b43fa4049874a0284084816f13b20bcc03b862f0b1e094435087c900921c94029404982de0e94050810905e61efc03b862f02e2193c326838113ba07fc06f83fb144e0122128c58f00e205bc1d280a1021222a403b862f0b4e16e4333842d13c2115422b83d70c3e0e6c38b865307f227720a4c16501420bcc891813102ea05bc1d281090c0a237a098c17502de0e94050810911be0bcc03b862f02e2119c23684650f92193426680528167176c15540a1976605cc49088b700ee16d405082ad05721c7c2d28720814301dc2d7861d02e6248445b85b5014202b40598af1098612f42e88273092e04ae37285c8814305d447980a114a6092c095817312420e940b281310b32165428080df0e42)) (q (ReplayFast.packedGroup 6 0xd1630186ec86870a941374341843e44e219fc2e9141d0cf601683c509b60eb219dc5570abe0faa19cc5bf0b7a0f1430080890b021a3a18fc3b707290c661748270862b07d43f441d18a72074431b83ec85ff155c04442fd9696125a17dc6f10c4d0bde290900e85cf0b9c13842f589da00b41d642f3898216a425f42f1941a0de2177c1bd076e012a102c5bf0b7a1a3c2ff86e881f3081407c42dd880e0222169c0bf07d90b4606490cb019d0b3610f902085731d2c3fc42b582da1fd2156c5e711c9073e0b381ce82d3154c0b4427d8bba09f20a7c035029d0a4600c831e84ff1f9c1f4427780420a4206dc46f01b5028e12980a284db100c4d4425580722422128c6210e69075630f8a2083a707541ac81d2849f188c4c5424b8792276a117c0191585081e01c89e283ff00e446241fd8c360d720ecc62b040d074631485ba8383173c3c441bf807a08ba04fc5d3013d068e2868a24831300fc4ad41658ba60bf20a9c33911d9052602086da828f144428a4143859a0d920a0c367104104c602081a2825718b452a41098baa442a07fc191000a07c207ec36921e103e631582dc81bf0edc2f940db8b5616c4238818881a710ac1128a3e814711b405188ff0cd102e611290610cee02de42e87c081630a9c13740a184aa08ea04fc01b042a064203bce0b1c46108470940738b8616f41fe838708e20fa2029c5e70f0101362f486ec809301dc024861d0e2d01260b78171074a027c3f18049009a043c086807700a615a44a186df02ea227430e86530b921954035405382de05c41d2809f0fc6014c024804d021a05cc08789050a0205d4467874900ee18bc0b280a106760c5449b80b100e6252c392888d1096119c236893d128e18f438b407380ee014c3a483a500920134086810f02de05cc0b889050a02028419d809f0fc60c5449b8317126602c405b87e105a20cfc0ba88cf113a18bc0b2835f069e01cc422886903fa0e043278655128e183c05c866705f624ba058c16f02e222742a38545129624f43708652814305bc0b883a500a60124026810d02e6043c48282b90a0205d4467889d0e9201dc31785b502ca16e405080b107020bc405b85470a8a150c4a5893d128219344a387f50bda17bc49d837d0ca6179c1e540b7911e18bc0b7816502e216743928073129502c60b8817502de233c0b280b10b3a119c236893d0ca2251a058c16f02e202da050c053074a0124026810d02de05cc0b8810f120a0ae40ba88cf0e9201dc0b280b10702028405bc5470a8a252c32c893c81430e940b8816f00920134087816500a61d240868175119e05cc48282b901620e04280889d00ee18bc1ad835f0142252c039884510d2190c3278655128e094c3fc80b90ff617b449782ef126a060c2e485e903a102c6178824b1521028602983a500920134086816f02e605c40878905057214040ba88cf0e9201dc317816505ea1c94548888d04a6092c42589470702119c328893c813f014c1d28049009a04340b7817302e2043c48282b90a0205d4467874900ee18bc0b2856d0636027c4a5854705ea1c94446888f10962a44233846d049624f44a386510701027e026831b009215b402983a5021a05bc0b98171021e241415c8175119e1d2403b8165013e151449e864d0cb2251c1c0825305e243e204fc077074a0124026810d021e01cc18d856d00a605bc0b98171120a14043a480b680e705c40ba816f119e119c236893d0c9a251a026c077074a01240508547009a027c08581710a8a25b4320854312e205d446980d312ee227c02989070c5e02c4038807300ea25744b781090e3102c60ba817111a611b412982b90a0216d42d780a30f061e1c2ba886d01fe2b1405685ef09860df44b540a182ea05c402483a5013e042c46980d312ee11b444f856f00a6241c15c85010e9201dc31785b506b605942dc835f01421fe44a785ed0bde25ac30e80b081a705c402483a5013e042c2b78053120e14043a4807702ca037c07c894f01a6167442587750f36223407e80db12a503f606f8171120e0ae4280862f06b60d54327804d0c0e258c0c1828d015a03fa06dc17502e2234c12580a481a701241d2809f021605c407c894f02ea234c029890705721d2403b816f08ce1184235896d12de25ac328860d12a6036c12587e3064a034a07cc077074a01240298907057214043a4810b02e205d44698165120e15bc06f80a108ce25b4326804d0ca24504127862f01a61c940a088890aea03f206fc1710a8e1514026864d12d9028612780a10da5034e0ba817111a618bc0b2859708ce25b4328864d22820134548888f0e49027e06f816f013e26840ba88db00a601241d2807701a6119c23689c5139e18f4326871681a7241c0b7817511b6093c0b889390a92229428087490c5e0594335886f0b3a15ac4e380b9139e02cc06d40b98be22b1204fc16f114a05d446d80770b720d7c04f8a49049226b406f80d30d021aea04fc0df009205bc0b889390a9222940ba88db00a60e9448385010e9201dc3178165013e02e42f680d30ff2273a05cc16f114a0d6c1af861d03ae07642f49124813f05bc45283a50092014c03b85691396027c36f861d224a02e206dc5b906be19fc35d409f82de164c452862f0bda027c35289cf01a717ec155409f8bda241c15c850110ce441c37c40538092) (q (ReplayFast.packedGroup 6 0x39615f80e49297005c190c3b721e504e601c84bf01120b7409c4151864205424a4c21f0335101e15d8605080e429a4a3c299050a09ba4a2c2cf04e1250e2ee85c8928317341e38614927f155c2c08088844f08cc113493d8962125249dc023226524e6270849687ef0cec1fb493785060a6413749358ba61972497c2a70ddd14ee29d84e9054e02c451680f290d30a942f486ee8fdb21a43f6492d925a3d547ad849f1c9524b64968e531c9d24b6252849d1ecd248634c86950bb244a248ac11f066209ca35dc4810d75244e2b1813a835b00ac15181ac92230cbc12d805a921b019c23a808506a1242e31390bf215a0b042e6870087ef140c1fb43a58c460e92484c5570a0615f40444907a2360e2c05f84948f6b446c1c385030f6924167ba82251e951ff624d87fc91ff1afc715474b8b9623ea046c08d024d0ae60b682b8856b1d2c15a41cf8e8a073a13ec02d04f90d8601b836091f70dac36643fb80520fea0e8c62903a121b62e7886c846f17a411b461f86da4382302c62b0c0909b630f826c8fbf010c3ef467d808619f219ec5dd06790bd62f382f491e704cc08f48f180fe1464167813d024d23b61b48a4c868f00e41a34227844e016a3f1c7e30e2521be10d886e91cb003487047ef87621fba470c03d03e121b6003800b10d90b4e01f844100520b4a126c36b04992236446888e91bf447c525839291b71afc75748d584ea40ba1b0c62b06c1223e819901b0726223c0cd47df8c521f7a33ec6290cf9234e35f8f98919f064c0ca81b703ea24b40cd4237855208dc0da48c5836e1852436c5df10d922de21385ba915328443ac48a58a420f7a451c475113f098c055489d88fe0f5244bc6a70c29223e0db90e6911b1a6c33a488b8eca4182444c765169111960e38190822b04fc08a44478bce111a0bec46502f9221635f8f8a9107087c40b4867900e20944334881827e1e463c8876085a70eac16983ae8f5704fc3d587608f231e4406c487d8c520fb2169c18908820b4c470487b8d7e3a0243bc21f03c62c7c0cd486f8c5607ca433c3f510cd21b681581c7032621dc0c8436186c2080425f443d8c5210f21a3c625068d219e489837690cb109c3fd485fa0f2405242ccf7f0b963df2429c49d10a31484425c3f5209d21260de87e8908716f427686ec906f089403f47ad827e109c3d64831876212641bc482b844228122a1c40f0a8520861ea83aa902f07e40f148158b6e413461b47fd894a39623d4c8150f511fee110899a8ff312641bd47f59c52172c71247e787ea1f9a3f7c3ef0be51fae11081e68fd31d940614449889210e404447e7900a2ae448985f28fc7156c2a047a587ba1e9408a47e18ed215b441284c515f20f7a275c6bf1e15111e2758447075d1f7e29f83ea8e5316fc39b839b0e22111c21b872901111f7635f8ee28f9b1afc70c47cb8eca44e23e4c6bf1b891eb611287ac89f707e43df443d887a14d429584fa8f7f088482447ad90a6447a3d5c7a1022910f61f6843d07d51e6e197823a8f2b1afc73447898a422a923c3c6071e751e0e1fa8781802a129460b464b8d7e192a3bbc6bf1fd51db6377874d0dcd1d56195815e82bb16fc0ae47499102163a3a3c42320a51cd634e80b68e4b131443547218d7e3f0a35ec24f0b221ac435e471f8846266a0aec15d2186054c38c471d9fd6172c7f746fb8ed2108c58c46f9904a438a326c0130c991b5e20c8a328dab3acc2ea8e968d9f127436746d384c244a2367c49b1cbd1a9619786908d4310642c8468d87de308a344c42b044a266a341c017002a3902340c017002a391a33fc42b044204fc502467d8a7e0fb2335c1f9141519a61db8811100e0e4c02c80de8c83163c09f86408ccb07e432cc7670fae2cba329c42b1431193e0fc8b2e862b06f42df87b90f8a05f418a91388c9b09ec817464b9cd2173473d4643982e016450c4641a18201ea31dc3b71aad1196232863a8c7f1ee40c0463d8906154231bc6bf1d7118ce35f8d988c631afc79c460f8d7e3f3a305c6bf1d95181e35f8f3c8c0b0ba40f845ff8d7e38ca2fdc6bf1a3d17c635f8eb28b77148484245a58d7e34ca2cec6bf1a91166e35f8da28b331afc79345978d7e3cb22cac4cb10fd02de33a80b72271164e0098d108b2316fc2de87370fed163e26583968aeb1afc7d54573866a057a2b7d029100515b629088310919159624e83b7002a0de48bb84cb0729155670386bf1bfd15466f386bf1bbd152603280690aca04ea2a3c05b225616d42774543882a022228ac2410ead140609980ca89f700e416e808908660fa21fdc00307f510f621e82dc89eb0194587806c89b70c2410c44cd83f240ba260c2c50a12431225fc17102ea0192089c12902250fee185830907f60d4c185830901560192258c503098511ee15281ae88cb21243db442d851a0ba44f643658b7a0d92212c2a722b9101e197804687ff1cdc82b4139827201b21fdc06d08f6019216ec3ff05b90fe62de83f8860b0c1409d43f989a6239c24943f787da280c31843cb8b3e168426143c98b5616c426143a58e6e1c421cdc5bf0b7a1a3c323871082bb160c0ae43818b7e16f4355868e861f019c187806886fb124c1be8496819305cc0b880c886fb155c26140f9806e03e210bc217041e016a1b2c7370dd10d7629083dc868f10fc1f68a1d07d1) (ReplayFast.packedGroup 6 0x213c28c866f059e23442a08623104123460b78171023d213e0fa816f02e2012416781e50fae048455c8bbb0c460d745ea882186da042e2f088be80eb07d40ba816f02e220842118c61165e08743eb8ab900ea2364468875f07ba14640858121184901d610e842302de05c40b9884f00ea24cc32c80af0da22fda410c1f50ebe2d7410e8b868ebf0fbc4ca46578b4e16e4027844f130208c40fa817502e2006c03383ef1716195c65e8ccb12762f8232bcb99055e25cc5e6404f82ea05bc1af834f009e00a4019875f1331013e1188821009e195c4ce85d511a9195e1a780a1009e195c46acbaf0fb70da4869465784620d7c41080090b6a16e42de85bf0baa173c0c586570fb644a413786e30d21208611886cd86d21b323e7c5d5217d1eee53f88e900ea26aa3afc17502de112c4d2465784620da42da85a70b72172445f85d50b9e002401984551041013e32b8033009d1b3630e85e72249013e0278b748caf013c32b835f069e199c11e817502de02445ba465780522dd2027c35f069e199c11e8369046207d42da85a70b7216bc03884550bce1b443e786cd0092195c16782eb0f760a3c02788bf0b7e1874385899d0dd2006c0a384bd2235013e3af82310da207d42da85af009e2e2c25e8659132e0e646108c9d0a423282366c5a70b5e150448786cd22b91f3e2f38369046216d42dc84e5074e0ebc24b80090f9e22fc1ea8709028e1b9a45fc231224a17242ea899c8f9f0da415583c113391eee362875f033e1f0481881df18fe32142908c1c8ebf3194634852118311bde2d385af22591b3614786c503ea2e2c0f187d10fae406c55c826920c2012463285190e9d1b161ad835506be0d3c362423186aa0d7c10c823106ce17445fc861d0b92179c2e8861d06ce16d42dc877107a51b16110822521ad195e0ba816f11de1bda316c421084e2f3222fc45f03c508c65c581f504622ba45c143e1a06225140f24231971e005c5c141f386b60d7c654406180c245920f4cbb717ca29f425287ba808b1b1432b83e1014601141b5820103ea018400781e9005200b4316851917062dd45be80170f560b3c36641e9841207d40f9825503d22e0c00b86cc83e708c40f9462d82922dfa118c04506d6003c0cb803103ea2e0c00b88d5016107ce022836b001e14643168b8316ea2e4c5c3801700562df40a48b7f04621eac5d782cf085631f40f946cd90e240ba118c2310c5a16e41af812b0e1a2482362c0a306de16e42d78209082d195e05184f985d20122126c5a70b7217742ec8456847305d40b7823883c3179c2e440a381460934027836f042a01840fa83ef0b6a16bc0f084f90cae130c24a465786de085429c899c89f31b4405141e186de07841e6839909f2195c634865917a9195e3b4875d100e40c4362835b06aa0d7c1a78bb7165e2faa27cc35b06aa0d7c1a78c8517e2127460b41e186de26740ba816f03c2111404b821b079a0e644bd43cd8b6a05c42d781730972032a0f0c36f133a0d7c1a7823d04aa012416786d107322e2c5d781e1043e2e1a0f0d07903c10c8e6348c8510be335a126c04f06de028c10a899d00c2093419180a3042a13e4030804f06de2674342800f03561b340c5826e8647028c027836f042a267431483230bd600bc0d8818501f90c8e051804f06de08544ce862900c20c8c2e7818b01920fbc1e68645924e2e9a1e6cb6b073300545bc43238146085427c88cc847326bc11c88eb00f2237211cc17502de23d2051c0a306aa0d7c10c84091731028e1b781f507de169c2dc85af07ae105c31782150412191432b8651009e0c8c07e80a3188231240d08979177e11442118b5d0436179434941a18b4e05d40b785b9004e02440498239089d028e07e817502de23342e2800b0732028c11c80908147199c2dc836f0b6a0f3400585c507ae169c0ba816f08a21a4c10d81a10c2a1d7c453889b117e22e403a80a28ebf2e2c4938b5d17b2108c65b41a1802e06843af8b8a87330f5c2d385b906be0d3c2278981048206c40db903d0f721edc5c58ab920620f740f28519059e0122191c5af0b720dbc1eb804f082e194432b8645041208540fa83ef0b4e0d3c4bb839901420c8c228836921750c8e0fe86930bc60c8c00b8b8b0f9e079416780490a320f74827881b204e412c0c0897f06ed1f3e00b87d70f9e2014813837706f606044bfc6cb124e3392191cc3d18822efc1918c48873316bc2dc836f07ae105c104821503ea05d40b78399012e086c5c1801712f741245c543998b7216bc1b783d7082e08545c1841907de005c1cc497787ae169c0ba816f0b720d7c1a7823d12ee024404b8029089d25de0fa897692f3310462982af177d25de5c58b7512eb0abc5d7497392762f845e08971843e10845ae493b88460abc5ae821d18e112de25a84b701111e76016879c828f05040a383c1144a24ea4b7c3c103ad25b6141826e92d71434586496784e600ac1a68329223a06b248bc2a5122e0d0a23dc5e908f525962f482a512b9258e39685270ac212524b0c50d092525760d9825703691426284850f0925256e80288691187141c51245538a061584044454f8aa6153c4614431871e10c24aac2590d29196e2de85c30cb5254e2ea819092a3097c131818c929f320c091c6bf192503ae1348497092a031c0918125007603aa070c0e1001d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21bc2118c9881f705d407d41e982de05c401a91528147028c00881e9049b05d40b8806b00ce00dc02741e9814600440ba81710f5d062642f821f0eb20b3c82c40b590d20a942e340a383d21f7c314817502e20d541af806b0072236454481f51176028c1f4851911ea08640c4824d0b6a16e41ea80b51716191421f87bf175d0936038824d03d106261af8039014605d40b8806b06aa086431488bb15120d3c5ba82550312232411e839f11a2177c3a5424d8b96093447d48f583ea024420c803901462304000902716fe21bc5db8be514fa2e0a437c7ab13360b3c43741e983d22dfc0a488f491370b3c84141e991ea05d40b88aad0122255c0ba817100d600dc10488bb03ea006444d8bd1177e2f741fa81e89137230444d87aa92af0b3c47a80490ed2201c41285a70b5e041c2a0817502e201ac1048bab216a2e6249dc7010dcd24ce16789e89263177c155492b8bd2421a464c03f1191249e20c809692430a943ab48f98442420a47ac17502e20f32477c61b217523ae0cf8c3c822304fc08848e9983a087c61a48dd983a2d245dd48d982ea05c401c895691af126482748bb82ea05c445d468b82ea05c4027806b0b7216bc1af834f0c46187412084170066235a342c04f0b4e16e41af834f0d0a1bdc34589d5089d1bde0ba816f00661bdc04948d7803a12fa460c18316f922f621190f29177019c02284be814705d40b8801b155a028a45cc01d02e205d440c85d5032a2ab40274091807a0242453c17502e22062450c5b50b5e4392349c693044a2eba302c6050cab0ba44f44605812218ac2d7835f069e0ba430290a704861f6c39b87130632195462844f986b60d7c0eb41f18966124a0dfc1830b6a169c2d784ef091e1b7c4ef409182ea05bc0df8b8703e20ba48538049208a146429c8b9901222e4c0ba816f037e2e1c10d8235033e2ebc52387c4812305d40b780290126024420c821b033e42f41ef41f189f205245d0862b0b4e16bc2a082e903062df40c48b93099605d40b781f1114e106404980031141229e50c8011114305d40b88067103201145c7489b8a3213e23f9c3ef02110e7e2da85b9003a0e7a0c1c183054e43423ddd06f033d1b0e21388a483071b0c00481828d871b0c02781830def000c25f46c5832a06342e781d68d8705d40b881830012000c40c80a3171d1a1e36286868d2705d40b787ba8cf32074412901b0caf1dac328cb4920f642022a7c0150ed113c637b90808977005c0bf446587de413a051c17502e212fc051806688c3173c23243cd809e01aa11cc17102e612cc3614231880623e20e7c5df167106be1e08aaa83430ec4253414d829a256203ac075217d061633c861080eb01d4027835b06aa0d7c1a7800706d2002c1b681950306151c2d3816f02e216bc8a990ad0a8209a4024418382de05cc32b4075801a42fa027c231009e17a40c181af039e235c0d0818500e9073e0d78183009e169c2dc84510472073c11c81830b4e16e422881af0462174c2c841cf8b6a16e41e985e906b605d40b7817106aa16bc1af834f217e188c39b824f000e0d9c1b689690d321fcc1e684bb11a2151c32888b91136228445388bb118222f42a7846109e2073a11cc04f0bd208c40e3892b0462173c0d7800b217d06be0c1804f0462169c2dc835f069e113c0d782410472071c23d42398d26000c1af834f0b4e16e40c1844f035e090411881f50b6a0f4c46c8239171623442ea838707de25d45cc48d98b72060c2d3844f035e2dd2349c35f069e169c2dc8183089e06bc120804f036717a486341af809e05d40b780270066024a0c1c04f005e17a411882a50366060c1a140d381a6330a0c5c1c70bbe06ba069c6bf199d01d600690a4809f08c436880d311b2178403a88dd001a0024002804f0462169c2dc835f069e062c0c985bf0ba644a480b80a108a21a4a0c5c2310316429246ec00d0ebe08c246cc23100ea00341ad835f030a075c46ac5d9214923463228b8e81a701d402781f501a51a1e10e8c8e81a70024343816f02e6234407880d3098a319462c8c7118c221ac3628a3a91a305d40b785a70b72113c1af834f047a025c34388cf01de234446a821d044231c246ac16f02e6078c48d89b10fa240cc1cb80d516f923461af834f047a05c40b98cbd08a62fdc4af891b015e1efa467c8cf196218b465e48cf884610ac66548bf82de05cc48d8931136103be1af834f047a169c2dc844f02de05c40b98c7f191e31ec6028bef08461b144af891b136202bc06a8a1881a705bc0b980ef01e20a3c262884f191e034c63d484f965e1bde80e8b488d0f05d40b785a70b72113c1af834f047a025c5ba410b97c22f141668bc080eb05bc0b980750216009432bc2a701dd042e0858c01069e0d541af835b04621b445f5804f18c22e6432b816f02e2188c8a98c190bc222fc1b3836d18ba213c634410b809e2e4c343800b0cae188c0854687809e01d45cc865704620d6c0ba816f02e20d541af834f0122024c10d868b0d0e1bdc0248121059e1b4445f85c1000e0d9c1b6854711a2233c13490ac91a3301460e8bef18ee3214427c015099612742b646f78b4e16bc37b884f0a811bde0b78171023e1bdc427c36d117d1d7e2e790be80eb2e64118875f00e920861b390be80eb08c40278657069e02842d385b908a22e2c03a81f50b5e) (ReplayFast.packedGroup 6 0xebc2bf8a1309260fe417f410b87fa042c00283e882170ef41fe83e9070e00248034105854e09ca027c20d04ca254a024c2bf02090116022817102ea20640248035003a01940a4804e81f7177484840ef8bce1b9a064c5d5034902be27290928123174465f40758eba063c520406188460f6a026c5dd0555012602285b506b60d5402682390092179c272849700c20a34138870f0e1a269c49d40618b6a01141b384e51216125c05a85e70192169c2dc85d5004617248708709009e1b9c0c8814701f60e9c0148454809301340648045047201842d3835b06aa16e403a85bf0c56188c027844f01220a34011804903221c3c0db8273051e0a945d480ae8123169c02680c90b7201d4311844f0c5601840ba816f06be0d3c1378343051e08f40578767012e1f140858687033d01260268045092a01d4024870b059e169c06485b90c46113c315804f0b7e170c0c1823900c2008c48182690dd2068c23080af0dee1d9c5ba87d7210203ba03ac04d0192011411c836706b60d544d380750092125c17484c5009e05cc14685d50046233427c819080eb01144d3804d04720d9c2da835b06aa024438080750b921b9c2ea870d222d01d6022804d047201840648091016a1da441287670f8a269c2da835b0e02184c147851900ea04e41aa86e103660ba43cb8319085a080c82b41b382ea05bc1af834f047a025c057819f0d0e2f445f0862d07bd02be0ba816f06be0d3c11e8097015e2f02048c04d0192011411c835b06aa13142478173051a0e244cb83b107de14640308769104a21fc0484173808a269c02680750272032403088c102ea05bc1af834f04de0d0c18c828f047a1d9c04b87c50216220446e80ae827301141b385b9217e17442c84075808a269c064823900c20d9c2d3835b06aa16e41af844f0bc2072403a90bf0e6e0a342e8876704de44a43e2828f0d22086c4758ba722722e1a064c5a70b7214e43148751092a05cc27280c907ca16b422b40c9808a0e0c20181bf11f50136022817502e220640268c2f118201842d385af0a8230a40b98c350192309426590cc819301342d385af0a8205cc02482e9183a0b3c0309083043623a44908c18809b01840c185b50b4e16bc09c80c90a8201240b982cf05d232140268322819304e41eb80c8827304e445380448273169c2d78541027205ce022836706aa16bc85f83a50ba21cb209cc04905d20b3c03081830b6a169c09c8c7f1996217c632804d854a013427787570436420a09cc04905d2013c290813908320184842413980920ba437b8138809b0a9402285b506b60134434870b039e1c0209cc8c100920b3c03085210f56060c1ad835506be0d3c1208bc517c2217c5e082a50eae151c3168bcd09962d02064c04502ea05c440c8cc28147086c3e3409187ba32c2030c0c9012201241748061054a0044051804502e205d440c824d0826224c004806106ce04e434f838303e61a1434585c88273028c4a640c981460114008817102ea20641268413006a05244494091808a05c40ba88190b4e16bc2a082390271018609c80c9002200dc25f85a70b5e01140b8817510321b6c11c8541009207ac0488071049a0d9c0c1869f00c20e0c0f080308193011409c82390b4e16bc022817102ea2064008835f049a104c0518355043244342a08049112600241a7809100e208ec0c185b902e603240658269114206cc22a8b8b015e087434988bf119e179c1d541b3802201140b88175103209340b980cb0706208209cc0a31706004c5bc409181460114008817102ea2064126841316ea00cc048889281470114008817102ea2064556804f097e00cc5ba8011008a05c40ba8819155a013c25f803300124434051804502ea05c455688190b4e16e41af834f00ea115412081b3015f23041ad816f06aa0d7c1a78c651832435c6388427027e08844d840a3808a028c11c817502e22ab40088819009e12fc8868033001217540c888c10b4e05bc2dc835f069e05cc0cb823b00ea115434380fb119e26c448d895f027e02bc5f440fb808a0d6c1af85e709ca25bc1d640d3884e0f6a051c075008a05c40ba8819155a1754008804f0322443425f80331172169c2d78541009209a436885b5097a446c05183b1059e09341f780fb02720e4c406818f07b6034a09cc011008a05c40ba8819009e12fc019824d07de31ec6588cbd179a088483a40fb808a05c40ba8819155a1754008804f0322443425f80331172169c2d78541009209a436885b5097a446c05188c1119e2f345ea8bd117c2132c3ad40a3808a0d6c1af834f0fb614544b74075808a17541b385e1217217243128074808b03ec0518b8f008a0fbc2da85a70b7204e41cc8c1716f212945d94139803204e207dcb8f01f6028c1f78781073e2de207dcb9903d203ec28c80a307de0f745c7839f0732402a12ac3ef05ed07a6051839f171e0e641f7875d031e095424c8ccf187207a417b8519092a337212ac39f171e0e6412a80a2873f2e3c1cf80170da22e0a1cfc0a3171e00640b981710d1a032a12ac3ef182d07a61ee8cce81f716d42d3816f0b72053a051c17502e2028c0f480fb03ea00e446c8067132a2fcc0088c450ece1ee453e8cac83d3028c0ba817103d22f2404883cc83d303ec02782e90092146446080a303d2308407d804f193a093401b80110c0a)) (q (ReplayFast.packedGroup 6 0x3a607480090106275c48b894712ca016a074c2a50686020c144828501d20044100802b001e17144ae896700b50806074801701060d0c1428289042e33c41398d2104020ba46a642178bd2009c11b895d00b5080600b80e9002208046a882cf03920bac6ad867f1a6908061b490d483df0c9c198811e81d3020c14583428107005404180e9016a125c0f7408397fa005400880831a1e085c68984e503df17ec1154083840200dc315836103de1704041421781d22ff410b829b0bd21bcc15281b503561de214dc015042e34641db80e90bd22ff4005802719de0a6c0e48d1c8537088421588df210e346a10bc4c501d22ff400a801108c2085c0fa829b0316086c0f186230c521f4468e8d152066406212cc06b0cc644dc18940f98c361e5a074c78501d213a4074836f0f0a125c1be84930a1a1862074c785002a00441b78bfd01d2342407c849306fa143482184970aba1464683860d1a2a34344eb89370c4e069402d8d1d026233bc0a7c13f0de904c60198b7a81f300541b7878500222ff4074860d1a2a410c1b684c501f2125428c855d026233bc47690171a261c0468c831f101a063c4eb893707ba06941f784548263131427287471a2503e600a8d0706de1e140088bfd01d2342430680f90132140c1e583c9098609fc1ab8563026233bc336813f1a1e3434677821d1a2a13941d28d13089e347411f8421136104c6019806d13ae24dc0d240e9a12643d484780350a7a140c1e583c901d2130c0a783570ac6019c040816281f318ac01b8bfd04021e141b6801103de020e0078037026203e42a4808304b213d405585ab02751e5e2e98a1b081208540ff844507a2197a3c2c22b002a17ea380cbfd0022173c380904304de09cc14182e30eb7016c0d2875783960642380c0151a1a0a3c5fe80110b9e0d8468786f71a3a087c5a381f5032a06443f281cb17fa0a1c150805a8def0db446a43379b0a08ae00a8d1683570a9437989e9035608ac180826e83571c0419b89e90dee096416d82eb0eae002400181ab216215223abc9e9066e259437b474b8d7e3fc2394ce190d7e3842393c6bf1ddd1c3e35f8f828e030cdc37981a48def0b6c174805b047a1bce14b896c8dd70a0c02346db948a1d3a368c3670c320a9c058827303461c3c2e687708d6316c4880469fa1122ae43b38011110d030601981550d3e016c0608b688d3f00cc11680a70f091a4e001868d8bce1a2e2728687892e15fe24983af142615fc2ab88e701111a162f3870b0ddd0e8e2f384ed054e1bb41d1879c8c8b13941be41f3807207ca31dc7030dcd18b62c282dc835f0f042ee85cd09ca0eb41d38003035e03c424b42178b9e085c86f461186d2250a306c03903a105d6193819503260af40ba46058a1a189a301c34906a608ea2b3c5e10acd17ae00a86ea82570ba4138812b04e516e659f8b57078216142dc42318af2286c2bf8409003a08c42e880db1196142c55b80888553095c11d834b03ad04ae15d812b0de6207c023429b85360aa40d245c78e6e188c12787f70d62411a2dcc021070e446c23782c089af34f41db8d42885341fc0bf41638242058c09240e98012424c87a84d701d2130c2b184288b6b131484f83788b5f20143fc45ad8926146446b45a781d2049a02ec0410a7a04c4176805d02490e461fa839086ef06f425d4059a11220141c9805906ed16261db8d9087d7000c1f5453b8152019a260c4b3124504e609c84968197130406543eb82662432103c0030012081c202841907d60e4c2df8bca84ef125c13b84948237046c0b0853a85cf01048ae824d05cd160e13282bd00b5159e39b872687ef18a41fb455388fe02aa2a3c0e7160d10c622e84308a870c9c137451585c61c64199827288ab0024001806c87cf15fc22a438b87ca0f9c2df8005071513e61938174859717042e286150c22095c165805a897f099430687d4896f099c4aa432b804a006480441638656058a218c5710861127e0da895d058609cc180c3010652016a23ec6a7222107561f185d103aa023c118445b895602220b9c40502e51126210821f20ed10f62ec85cb112d10be2388088885b06f468644079aa218ec6a743f9946a3cac7a184a51c890fde29583ea879b005c61b43c78ffa3dc424f8e54873f1b3c7bb42c588b60f642174101858a04021ccc02109660112075c53d22ba03ac48740538bd6014c509857f011103c62bf855709560844044808f16a1012607880f70a1e012208dc53b09d2041408d84968713160c2c4849686bf067c3e180d88627159c189813a86b700cc01b8cf486ab11bc1a7c3c7070d0d1e1b682aa867318a41694045808a124a191d07103350c0e238847d049d0bfe00385c8808b01144834227808a089a16ec0450f690b0602284b684ff01142a9427d808a244213bc04507ed09360228406847301144844217808a21b2109c0450a8508460228448841b011439441f3808a10f20e8c04503a107ae02282dc83d3011419c41bf808a0d1a0d9c045042d069602282108307011410940bf808a02fa0bac045060505ce022827e808f01140234171808a09da0b7c04504f90476022811c81db011407640c1808a030204dc0450135023e022808e81130114044405b808a016a0a4d05704e1051e02285570b7a022449f857f0dde03bc1d382c10c061c0209cc0450b7a) (ReplayFast.packedGroup 6 0x7e484641138c52110451540cf8226033a217c401095e1fe421783868e03115c3fc440188021c02467c27f0e2d21f62ee83468463100c2e88a1b0fee08c23cac57d0b0a0f9214dc03f0535195e257852709291896412880707ba122461b45ada1c6414480c452f904a24fa1f0c4e50b5a42aa1d6c5dd14260f841d640538bd242ac2728053092514ae26587468a2341cc32b44d984de1cdc51286e888f314bc467443f8c92093a1d0c7951cc506fe21f81bf001221f4295862507d214d423c808909b20e84288862689b310fc2f183a7087e06fc004887d0a5614d431283e909b211e623c824e93171afc6c649898d7e37ea401c0171aa91d5e3ab805a87c30f1404441c58386071402d4059876e01621bdc37b22ce200c13a83e089f3002427c4987881a007489b4985827e08741af49838b7e415a4c0c5bf05c609cc138833320ad1d561c4875485af0b5c18481ec82f707e40bd497f83f22cf40c0490b8b7a09cc137870d1215014e017805292f70a3c1378275206d25e60de87bf8f7e17f2292c52f0a4a116c2494143854e050a4bad089100a25d41ca49778b7e25a438847c38f8620423dbca850f6d25d6262909f0edd210e1d883c28273002409c479d8832217a0a1c79d0286210a4b9c017115125be0de801712db1f0c3ea831390220c4a0c2c5bf030907960fc85fd203a079238ac2730dc61c524b4c963061a2c4a3efc2f9074a0b6c4b1405f800a0bac3ef853f00be049216cc28905b1259e2158a830fd5259626289618a321d1a354c539215504e627281388737198c39b824f09aa0e6c35480ec92bf1da441283df17f62862438c76721061ee4167887102fd257600b895b80021d64813901b12af255c0bf4959843a1d9c3e2889b833e0a3c44d82728f8741cc81287c292af44c40ce49559b62172c6da41b5804e06d24a9c5bd122302c41538910929b005c4a1c75d0ed2063c49fc807216924ee00e840d0709248e2de847c8567186c2e582b29243102446443eb87d60e72479c03511e522a610e88a8922b109c1109076822f408c04b802500061d5408b80668f230b3c08ac519022901e63c8876910220e5c03c87c6860f16fc18345918b9a16442d888b8917f16f445f49118e6e2436856890b91861ba2484c2730e2e09c418682bb00b50cee19d850b120f110c0444905880a2322481c6bf1f3d23d6110841091d71afc7ce4411902e2d8456543af88220e12106c5bd07560ebc2828303041a1642474c6bf1ea9239e35f8fb491bf40d420e48dd8682407444144478b7e111a3f1c2cf0a320be2223c4470e6e1f8c17c48d98d7e3efa46bc6bf1f89234635f8f76910323444408de891a3241410e82211eb1032e06580ce919f149404448c18bce22fe01788bb868613e6152849e80a7155c473805282eb05d4138414b803e173c14590a3029609bc27c819491730d9c485408b8a7a022a2e3c5e10b8d0fae01a83ea8db7109c36d48a7854a256a450c0091219014e0178052913f0b8448a44bf8baa12fa16ec57b05b91ed600c87b48b7317342dc404f8046013a3f9c5e318b51fc616b8a0087f700241fd44f9857a13e21e1c44b0fe507a61e181e88a8b1bb42c386e8897f2fe42098215013e12fc876431788fe227a158c05b034a072c064427986ce2982096c36b0259091e00b81f90f721f5c81e818103ca078c158824704f20c5c3f8425b8bba096a194c5451aad08ee194823a89030d4c09d409388761204049489788e61a62449c7370ef12206702821f1bdd20b600b86588127024c226888089b3136404446bb84ce1aea2a2cdad03f235e2162c2c50a8a20b2240c4810d1d221e0768496910310ec044486f8e2e160438940478652011a436c1bd1b8121a66a78d87037a358242fc5e709ca0e9a414c8250ed6206c81381f915cd2086153810509d220663868818903f0d0c15285e9093d206613784970926184c37785db03451ff6868824d849a0c62342c369054e04142f386850b91032e06584928b6b1da443f88070b691fe6314853907c90f8e2138c330e9d09b62e8840307c609b43fbc985172a11c416046838d062e9478847f3805241723eac807204a200480d87c3833a1efe89884ba8f6b04cc8864743a03a419a12dc3c104b515ce1d887f2866b024c2b98094856f0db43d9408b86da010402e82ed056e003c093808b066a1d0a16fc2df0e251c1636c870504e510b668c842d1a151ebe2a584f7108a20a442047ab837a35e23cdcd6d078f06f46d7439f878e0e7c7c942dd864a1cca05fc0bf0afa007420682dc8f2f00ac151847c89df168c2d884ee8f0b200c0c790e2887310e401483bd07511d3638687788e030ff404446dd876e17aa230c461214519b60de84288cc70db431387b3058642b223ec49f04dd0c062ec847c821710cc08542c38b961b744b0874c836b25740da82c3060118b62e683988b670a24589437f82660dfa27ac03f03a10126273802d0092124a278c4df095e0222261c0210baa1186145817582ea09ba1bec0670b6601a21b0c2a522b90d560098768866335dc193c6bf1afd0c4e1db85b5063d0a6e21a83e884b717341d683ab06aa173431642378a0a124a115c533127105ae01287fe82cf0c2c58940d782d6059c26587590f1e035a10bc623049e1a6412d879a840309c413782cf051e13c205ac0b5092d))) (q (q (ReplayFast.packedGroup 6 0x26fc12683cd07b217341cc8d3f02fa004c69c8ae903f23512275c5cd073209bc13983e192321bba0bece391c7e05f471b43d99db63bfc77e89c71de10f360d78d40849b26fc2e6836721c242fc7628ec11d923b1c0d7821f1d86093421087d1103a0f6c83383ef201a00741c387d910c10e0600b849d0ed2305c245881107b10d16167904085eb0a9c27682f5068a1a12180c7690df10a5677a837b1db105f610f824d08421f4440e83df03ce14641678497052a09ca01ec03d02fa1c9a178c28f059e0792156c48710fd08ce13a80b082fb05f401e82330c1508d600c88ec84671afc00b8f070eb2000480d902712f105f601e860b1a7e05f44d284ea82fb172c472817c83b300340ec800b0c3a172c30887370d4e0c0435c823504661ac489e82ca849b087c210888c82fb18742e586111a7e1f7435f8ef908ba111c786403d9a7e093401e8ee71d8a05f47788efb09463bfc39b8efb1e020ab4147890d04dd0ab60de801705e21b2c336417d9df606f400b8d3f06d20ab477e83f502fa0f340fc903d211a26aa0bed0bf21c23bfc76d869d03f205f2156c369002e18742e482ad1db617cc77d42ad9e023bec0de80170b6e3bfc15688df1c750ab639b8efb128e16cc156828f054219b402d8275070208042258dd0807b093469f8d3507c2148c01e8ee90bae06f4772856b1dda0bf41578ed68ad71cdc331839b098a135420c832308e60c5610d856685fb06f410f842106820c8c3e284c515720bf201ecd3f049a34d41f085230ad61b9c323894d002e3bd41db8975117a0c5401e8dd28dcf191c373837b0fa91b9e4b78ef48c8f2534781456b8ad6198c26286468d670a3c86846478d66350a239c5bf0c8e11cc07687108d6706f469e87c3063d15ae19f856a8be726bc868456b9a7e350c2b581bd002e16dc4b68ef6831713a40c545b7843e06f400b88708ad706f476c8ee1076e10843e183928a470db430f90a50b9218742918eeb1dca3ba477689c31dad148e00b852307ea15ac0de85b703f22a9c0be83b70d3a3bda2dbced91dc21084893456b9dba3c144b88ef28a473c0c7848ef5094710844a543e19a7e093469a83e10a46128c69d45239a6a175c1f044a3802e139485581c1051e0b0c373870d04e209d43368d4287c30db430f90a50b9218741f08eeb1dae3ba446e8eec89431d0c1a043e187c23512157c0370ff9093669f89cd1dce3b146168c311e020abc77884a11dfa091c76d862b21a20ba4147824d04e200f482b8dd10e5e1cdc21180b91dfd12862e584a111ca3b6a250c45d088e3bfa22ec5cb0e6e1a9c18086b90832086c44787d1103a079c3f183de888f172c30e821f084222343e8881d03ce419c1ed83df059e07d41f7851921da14543598908855f30c46168d3f06d20aac77e82af048e0f3676d8d3f21a20ba4147824d0012268c01e84470f8a37448308efe848f0fd4123880515720f342f985b707ba1284251845d0ad6148a157c3f506d230c461690bf21c23bfc76d81f9048e0abc4db49cd868e34d46a28d3f129a34ea4e5c4c520310f8600b83e0939325a44fc48e591ca43424e3c21f0842205c3e8888d90b622324e2ce39083a3be2048c3670121270e34e8421043e02da4dfc3670ba243623b2c765129126f60fa87ef887a1fbc15949bb87ea01820f6c1f503d926de3f380291ba126be14782e904e226b613a866c86f707e41fa801706f526ae6e887b900521f9a4d4cae303cd26961fa80170ed218924d1c0090fcd2396472824c87b30f641cb45ad87ea438c2d6881b098a412c4d1849286f720a4854837a8fab3b7c76e8ed907ea06f43ea80de92e307e44b8481987de20624d1c499079926861d8843c903307d415944c38986428a377c9a70bb62064377414389da050c342499d805a096a410c42b044a0c8a40cc6ff0519118600f84608383125c40c82728317208424b40478316011c0e0499b893245ea385c36d0e161722407c03d0ff91c2e13986ef8e161ba22bfc4e7005a15fc43945918ba216422b8c3b707210f861fa83e08adf1724384876c8913178439b86270a1a1db21bac489072a121c245856f06e91226404880d2096063c1ba848907b90bc60ce83b705e1150e2a1827080ef01dc2b88fe908463f622b8c42b084e3f22218c4f3086113462c086ee886315c41c78431101e13424ccc2a506c2127c0e48d3b1a4a362c40f802f004e09cc6c08cf7059e0ba433f8d70932f262c6c2449f854a17a4015849f0205248e49185c891c3080c47049959e423a1c4398f1e87ab18041ea480b842a0aca375d1210dd510ce3ff84570c5228aa1d5c3bd0866042c1d5880a9327359c4c6cda5037a35521bec01d06f9241e01c837c8137008404d41f1803a01b204dc1f10966026c1c2480b8b7e0e1a21ac435120d0eae001800507d2170c1d542378a1608da0eac01d0072075222dc55f08b5134e012880a88f315642af84908803125c249853308b5025604a8097004a44640af43e58f1602f21c5c4d309be100423c83e50b7e0e2a23cc4d3086613c423c84948717137c269840107ca170c1c583bd131a2d621c5c4df09a61004278847907150f96085847907c9264600e812c931f006c096498d80060e1a1d7c0890ff20ebc2e683d2875f007425783ae8c6b0d4c12e8634927f12cc148893b01111fe625789fc8883) (ReplayFast.packedGroup 6 0x36f472a8e65043a06f419188210832399c50d85c707d1151626580170ed220442c7831f0832370472d8659143607e473b42ef83be07542a2801305de190e2db85f3881238022dbc1970dbe21a445442ef802600e41b5849d0b6e178485f85f305de1d6435f819b037a1e4c3fa45f386d642fc2f086290ece190c3ac86bf0f8a1f5c262819b0c1642b40de82a71d510bbe6e48df7046708cc17745b78ed21d9c403876f076e36bc1a28d788a8b077c0ea836b0a8a39942c984088a8b005c2a285e1217e16dc3ac819b0be621b22dbc9531c5d151600b85450be637042db8dc28be7065c21688a88a8b36ec72d88491cb9077e31481d509060dac0ef84cb0a8a004c3b886ed11a21d642f9901b0fae1afc30585548ddb004c01c864b893a190a2a2c5ed0c520dac3b8864b0b96005c35f8dc51cbe199473f41df83be004c314836b0ee217b42a286bf12aa1e4c75745458bb6137631480b1020a0a9c16d828d058e151437486ed0e1a13740f58a8883bf18a41b587711a2217b435f8e5f1c6637144aa821d03f2077a1a2c7d70f8a087c1a290148df30a3c4d646df88123dca2c3c58713bd1b5e6bb8da91106369a2d4c5e10335077e058810504ea0b3c3e9882f03bd10fe3eb87c50ca10efe2d885a9003a10141df838506a212d409d41d58256075421f81f30dae004400b8013131610141df8385096a17ea36bc43f0c521b5c169c5e705a51b5e36b843f03aa06fc2f386df11fe179c10f87670d7e1f143eb88fb2272220c4aa46df8c520dac3b386bf0f8a1f5c30585c88daf0c9c0ea469b8d7e3412305c21d102e44e44aa45698d7e3892281c6bf1ff9128e0de84411b2912860de8440888b232422285c6887f18cc0ea408f803a10145158a890b9a023c1c34409837a256a19dcd9511ba364a039c0730b7a208c00e84051456023c5444073807216f4411906d145601cc19d41d583aa179c3068d9088071b7c388435786ae1c0213bc539092e1254281862904ee00142018795085d0756314836b0b9218340ea84090672172c2e6843f04ea0b3221fcd851b4e005c26641d5881218346c881d5067304ac6bb41d5867233f40ea82750401075610f81971b4a264c89c84410f7a369c81381d506ee3612204c4090c1a36440df84a3037e0ce470f88fb0b9a172c7dd8ff703f220b2204c4a1087e06fc19c86a90812128e0958f908813387c0de821d22721f143de87c10072069c8139031102e3fdc2048a1b03aa3fe420c8fbb083a01f481e8e75013a07d400c8068887f12843068fd5087e04ac7bd443f8c520dac2e484a31c122324222843f0b8d128e0de84411fa617444b98fa2894312843068fd0894306fc3548ff486830c04120834109421afc2f08f0c8943178477f434186021b5c1208d3f0ad2128435f83410bd23b521a0cd3f04821b5c2b483010942128c15783408a471084245ca19091642121a0c6bf08423c1c0de8ee3043e0d0419185230f89128e69f82410dae0c042b4860b0943170c2de8ec5094217a476844a19df612841578eda8943128c7738421043e237425080b71dfa07d434d84130cbd15a612085690d7e179c77c4569860209042f38ef087cb0c341464301855e34d436b82410b7a34fc18085e90bc215a437c86fb0e4e3b34769839908420f9471a472785fa351a37dc5bd1dae3b841cc842107ca38da37ccee91e0a0e6421083e51c7915a612083011a6a15a469f85e10946351a2b4cd35002e34fc12085e106021b5c35c8f0487cb004c4af43019a6a1b5c12085bd0bd2179c2f08ecf1db23bcc77b81bd0b6e0d0477287bd0732409c4e24169802e10848799085060240bc50c8761076a0ecc2b4837102d20f9236bc5db04810d6624983590929090636b82408ddf06dc23d44f18966124c84a8359898a0a5628c9054848316746a08295007a0a940e4881f0686275c48b84eb04e6009c453870d212a0a341ac9103048211ea26bc7f309e2047214acd3b0dae1be43778295007a34fc26b8017054a09bc1398275059e1da481b81b708f6086c8418edf0c4b0fd431244d7802e34fc30e838d0f2e22ec37d80270b96135c2ca88bd1b8d1bee45d800b11991be601e86550dde0a5401e8ec1054a1e5c0e488bb04e63a0c7648027059e132c4b38dcc8ddf00f445d802f1a791b9e0fa8ada852b0a546a046d78caa00f207ec8bf01f91b2e1fa86fa81bf1e1406f46b98842257a14ac03d052a0a940e4881f21a207041398eed00a6009c76b84c5059e3b944b38dce852b00f469a829500a6005c1528343038209cc26284d7114e1c3424a849922f634f214ac03d1a6a1954029836d05560a52323d0190b5b2fec1ef42959a7e0a940e4881f052a07041398647004e131416785ad1dbe259c6e946858a4e3032323cf0906f63b822f9c0130ecd16061db83930efa203424c818f1696125201ec03d1a6d066e80d90330e6e188c0ce819b051e086c85686d70d31148e2458a14807b167401e44ed89ca079201ecd35007a350226cc1c109aa13621f0c5810ed90796244849282fb19e41ef403d807a26fc0be836707c235141578d4312d2351c85f87df0c461cdc38982cf1a720794147890b03810f866a28d4311ba0abc69c43d985d205221e6cbfb10d505f62ce817c84b700a412d417d82fa00f2126c0b1020a0a9c1f0417d8b9a0d9c69f90e1217e)) (q (ReplayFast.packedGroup 6 0x10fc6bb408f88123e3202cc059011e095415784050ece1f141dc87931bed09560478059007e0efc1fb82550aaa0bdc1fa84058d7e38a21fbc2af1c1a1e4c6f843bf855e0c7670a87931be5023e02c831d011e0b4c2aa82070ad10c76026808e80b30c7402c82af0ece1f5c3e283b91b5a193c4694059807e01641df8255055e0fda12ac01d04aa309a1fbc769104a1d9c3eb83f70f12193c46843f78ece10fc47543bf807e0abc2f687670fae1f14442864f03d609b67f6862304d901663b488250ece0efc1b385cd00b21b0c15785cd06ce1d9c3eb88d507d33f6c3278f80877f0efc3b4882512b20abc7bf87891ed90efe3b387d71f96193c1578f7887771f6c7f4431d863a1d9c3eb87c5067e0ee432888d2877306f417d431d809a0cfc4ac870e861f15dc7e742fb92f60672169c5e7137d016646a8fcd111610fc147805883db07b481742b58d663e12026c36900990a0635f8fee84db1afc38e86111fd5081e0de895c83e73824047c6bf1c1d02361bb83b880b343447bc403f8c1a00fa021c5390fbd00fe0218059011a081c01f8ec480870164046808f00863b12073c7910e250166073803f01ce13d402c808d1a81039e01c81d100b202340218d4081b700fc021408d811a00fc021808d81b6167202fc659085607e410f865902161da445487591092222c0fb831d10c606ec8018a29056a01f201fc53f0cfa00fc1b5805f05d602348a34043808614fc33e862901ce0bac0f9858b0e3107ce8ae82eb160e049a085c21d0ef5039e021853f06d6017c8ae82eb001e039c09340ab880a007401c8629021607cc1a980ab061d07ce01c83bf03e508c62f388fa840f016406d8d5483d7087c44d412d8c520b4a047c0590aa2023c0f580591aaa04ac02c8599071a065c1038959002204b4018805906d608c2103c38d00b2065c215834521121d9c1cb8393002213140968031025a0ec41c68407080a15941034231813a356a047c0590aa218a404780590462165c795423181b6200c02c812b12b23c820f5c0590aa200e402c810701b63cc40df81f31e8204ac79081eb1e56264416683fb077d07ae401895881b70164517409d92a642fa039c21d08560d1484481a7072e0e4c03e807f098e11ac1dd881321ee0b7433b851110c5016602c84f50256016406d85a1013a18a40f58011002e35dc0398d851b4a28ac4828231083236a46d3821f0e6901ce3148d8500e62ce20f5cd77031236a449081d58f26369a06dc0390c52036c1f483ed0a6a07aa06dc039088610d40f583f680b304ac06d82fb013a0164306803903aa26346c2826d1b4e07e48468cfc83ab18346bb4059813a0bec0ea80170c1a00e4314898d1b4a01643dc87c50f7d036e04e860d01b6004c68b40db8c1a075404e82fb0a2600e431481070502151406d8dfe8a8b26344544281807218a40838f7101b700742028a2b01b62a241fb8281120d144e314860d0072369468b854f0cd10bee04e8629011e0bec3068d84890b069c56542fb813a0bea240c7931c3910ce6fa86891f210bee00b82fb0c1a33f46bb86651b4d0bee1b585cb0af214e4160cd770ece23541a28da885370bec2fc409d82560272067c499090a033a140c351090202aa119c0170b25027601c81d5071a18a404e801904660a042a28405145624141fb829b0832110c21984350582163c0428925070a202403486bf0a26409c0fa897d04ea20f46d8454583aa0a0419384cb0a8a0bbc0ea8a190812106450d832915d1151617785ed0c520dac2f9428180720274119801906d640e42d24233813a006401c81d5071a065c3148233080a28ac54485350fee0a042a280d1006115160ea8233013a16dc0ea84050c522a2400c8073011e065c4a385ff1022422483985fd0d7e15122ffc039003210143148a2b151214d43fb828108320e341cb8393098a0ec41c286d1006116de202862914562a2420c801900e6023c6bc89470b6e41cc2fec5fd051e1d3413945b790220e5c1c984c507620e1436888da8acb1b441c2423385de08ca26ec1b300d108ce26e823303aa190c3ac901b0c5200e43b487670d7e19a42a2c7d70c520d14712836b0c1617242f08ffc89bb08cc0ea81df0ed213742db8dee89bb00e431486691af108ce193823305df005c4c542338ece1afc3eb8759203618a41b587710c1634120efc0171ae1027601c8629020e077c2028a2b15120df404e80850ffd02760ef84050c522a2429a801d1456106424180db03aa0e340478457013a004c50c90f3098a0ec42448384813b041c0ef8405007218a4544837d013a28ac20c81d5046619043e442338c52077c00e807309ba17fa0efc1d503be0bbc2a2801304661b7c2b2819710d21d942048fbc8acb248422242338026127430c82330aca35e230cc7690ece305c40383ef0ede23241db83451b5d08ce6bc82331a45151668882ef032e10b44ae42ef83aa18a41b585ed05de17ec009854511a217ce35f87710f2625522a2c013099600e4314864a85df077c17785450bb61afc26e8eb28a8b004c01c8629093a1da460b88350d7e0fbc54483e907ee146421a848d098a1bf430c8d3285df1afc2ed84dd1c65077e01c81d50c52077c177854500261bb42f984cb0072065c31486891432106450d83e90b8e22043e58fbc8ddb004c265864a8a8b132c31480390a8a) (q (ReplayFast.packedGroup 6 0x34546c784c11b0504760b8840d02390ca62e8839881e309bc1398275059e1edc0bf40e787ce3fb202fc059007e039c02f80f10846042c2a5405f89de1d74818836d00be07b46ba405f80be193c07dcda10d46367a073c03f00b2039c07d80f109d613cc2048d930bc61f6c09c8d790216196420c839b065103ee31684a101f621f42ee81390ece10fc6b889431af512863ae90311b1e21f42ee8d9f0c9e35d409cc7fd0272187a024cd130092341a073c4a100b213bc073454b83da15162048d7881cf128407384eb09e6039c02c840909da364a279c4091b5d13ae213888b0fd2042c14790d10f55128601f80e701e310246ce404982c20122073c0f100b213bc078805906da128431186a3031625a4073873713f1128601f818b03da13ca1f3c64f1f1103c602c80f1035e016401f83e707d31394322860509250f9e2ee811189ca42ac32284930b620f9c88240f180b203c42e686f70eba40c427585db051e0d1c30f888b07d103c601f805901e203ee15784a081e3363c43e85dd02221d7481884e50926125c3438009000615142e680f101f515167d887fd0c9e3dba088c5dd0a8a1da440384e50926125c34384990a32000c3b78a0702220ec41f7812911420e9a2a2c16f1a5114fe31187370bc2225c2b3409b9252026a29ac4b3212a2594249452fa17e148e2b585d68a27091411f88811361140e4c2828f121510ce219805a86cb03b449c417982f210fc28c90890e4a125a073c4ef06da00fc3b087590f42406c27986f70d46039c5a4828f04de246414686ff06c9039e4b486231d4a1cdc07387de89e71d9c21f8ea50d123e22277c42312bd0c660c5805883db0c6486882e90c561d6480d81ec8953418485e874e89431da43ae903109521d9c2ed83470941133e4c18270895314bc3278f6c894310fc7bf44878bb60d1a231c5ed06da250c7bf88590c3a1dc202cc05908c633f20cdc46b0bc20b3c0cd883e88c7016434d41d9884207641a241458a9612a2039cab906890166157807300b200fc0a28d771b362e8c5cf821d02f2108c28f851b087e42240d38ab910d62fb4565806108c613cc26744418ba21eca0a2c07300b2030c0a286231b2235dc2f18b39137e26342208da6828b00fc02c8073018600446cd8d911aee36a410e8427087e069c5658d2b133a050a061c0171b0901ce1578059028a01cc29081790a56030c01f84a106ce35f431188db0e3602720bcc423043a140a039c2af007e01640a284a100e6065c0098d75043a05e4311871b090e178439b89470ef20a3c89f8216890f188c38d8367071a39bc2f090bf013a02dc0de89bf09de1a841914179871a131405bc367217e22e4358859080e700fc02c8145071a065c122823f1aea3684039842b10420e5c0bc880d20622d52039c42b043a005c21f82cd00e642242f680b7072617bc2438a9b03462a4a250c2af0941140e22f83df02f2207480d91148943005c25084230a4205f46b844a1802e239a235c7370c460be4203c7130ab61cb20a2c2af007e01640a284070e6e17840cb846b0a4212840488327043a131c4a38779051e085c20c88a508be20740bc8a3c898f004c0cb8d1b085a1102250c2ef00b1120600b857488d7178402c8017007e10d40488d750887367c2508d9c886b00fc6c14407855e005c1fb85210c461c6c2f08013080e110c17a88d1043a34446c48d250b66251c4eb84350821110e311871b0026005c7d38f6d1cc208740fc85b3128e275c22f843580b61064219c6af049d101e311871b002e01346c043f78c460a4e38d8d82828b0514157803f0526030c1fb89030a0606f422086bf1ffd0fde1fb82d3080b1afc7ef43f7802e235a149c2af052635d41408441037a1dda149c01711ce0b4c307414584aa030c0a28db305260abc6be4293802e004432787d715720d741f78d97184e362a12ac03f0b3508ee00b8d8283b32ae44524145809a365a061c5210d86089421386f5103a04fc0a290032036216c03e80c320c219d423681bb03720294149877e821f01346c74059847600fc08780591c221d9c2048e1b04aa387c311873707ee37d417481d902910fde2048e1b0bb611742404255868a0fda0ecc5db0c56172c35182ff03b1043e02c803f0476095421187590812042c80d810f1f1a4344147898d0339043e45e83b1120213143ac901b0ed2218c1c685db021e188c39b819b215a06dc1478299054210f40cf821b0ace1a6435686af08a2016c2cf8b1318a2247a087c5db12021314211810b055e108c2198f911d4e089433b872f125d042e10e90850216043c84143bf8c461c6a12ac25508123f8212ac5db0eb21d9c1df82551fc63f942e584050d4e23140cd43bf8eba40c432782af1f090ad60db89bc84ab0d1415a888a8477016412a803f047610242b4423b8f9a101c3b387c5077e1da441288a50a46106411d86231bf21e4c713423b8bb6065c4d384350e6e093c10b86990d5e08ec13944359c4e269470244078bb6172c47285db0d7e148c6fd845d1c55095601f825500b110161d890f310fe1064262824f0c12189a12ac7670f8a09541dfc62b05d2434413881ed851e09d40cf821b03d909563b3843f0ed2209444284231149016602c82551c120efc2048e1a877f0efc1fbc2af1be90efe026848084ab0164157825487731dac43342558ece) (ReplayFast.packedGroup 6 0x2e601f80490682457414781b901720352073c13d11e503562e6836711aa0b9c6be40b9884e089483080b903521f143e083250af6069c55c885d00fa034c33a846704a61ccc05287751131028601f8049068201e416a861d0376269c02680a322ba005c06a80a11b01035610e804d0c5e0a3c00b8b49087e039c3e081a71f7603547d140e7843a005c5a4843f0f82069c818885d0d7e3f140738faa8377187401f80490682269c0dcc2e703bd028e8ae828f05ce004c00b81b9014635d410e81bb03c707e45a341bb85d6457473881811f6106e6175915d1f5e39bc0c0cb6715b2043e47985370a8d028e1738d75043a1874317915d051e043c0cf87c50f82069c818885d01ce0a4c6d0408b91e614dc583407980f2028c01f80490682243c8ae8275051e022c336803f00920d04487827505d6457417381971c2637dc710897f043e06e4711408b807e01241a0915d051e222401f804906820b9c487827522ba0a3c336808b05d6065c7ca81811f2e06e62f0873705f2085c28c807481173f9c7c3906b0c9d017602e808a814701e4051803f00920d04487915d05760a3c13a82eb05ce187408281b90e6e0be438985370e562c1c479828c837319b46fb8e23043e1f1a051c03f00920d048ae828f121e0aec175861d03721cdc15087130e56016c35580a30acd06e601f834122ba0a3c48782750cda0b9c444888b1f2d028621186a70bb2172c10e888f0fa220740f1881907b501e603c803f00920d040dc80a10c460c72050c0a1007e01241a082d5037607ec0f98e1e83f702840dd803f00920d0447f81f3921e09d410f897f1a0106ee01f804906820b9c67a41b9807e01241a082eb22ba0b9c0cb83ff00f2028401f804906820b5417381b9037637d470f85db088d06ee01f804906820b9c05089890bb6111c47f41b9807e01241a080790142013416a81f2814300fc024834122ba0a3c487827505aa0bac17385ed014222244a7831b05ea199c311871b06323e3c6438f7107ea0e442148061076606ec0dc881d1036406c813904b10ae067c3e98c37044607ec891909b116618e4363854d0e450c662118a43063216cc2354319820a3aac7178b311d410bd68ae828f121e09d4173831905d60b9c487827522ba0a3c2118a4305ea04140c08eac863700fc024834105d64574173819706360ffe35186a705420be42b3824f0a6e180c47b82ca8637012401f834122ba0a3c0508889071a0b541738197047e091418d85cb0c3a108c7c88225115e1dc218dc5cb0c3a108c01f834122ba0a3c17582e71486222408287711d5a089445740a1809200fc1a082e722ba0bac16a80a10636188c01f804906820c7617583ff121d0c6e01f834122ba0a3c487827505ce256417a81811af90c667c88f8f0303109c11290610f8a1ef43e08ab9204e2174806818085eb222c7cd40a1832e013417a86a705420be41278567014224a415942f58b96013430e8197047e09143b882f51ef63f5410e8427115d0bd6387821d115e109c2024079807e01241a082d500f1022e04585a7001d0b56849853d121e457417580eb0e2a0aec146872b12d101e601f80790e510356818885d01cd01e606a85ed007e01241a082e7121e457413a828f00f23e1410e8b490f8a1ef43e081a7100a409c818885d0c9e3f8c30e80e71fca1c6c7d684bb056a1f4a073c42b0fd62d54514807d0cee0c6c0fb8ac50fda0b5203cc03f00920d048ae828f05d60b9c03c888901cd01e6265807881cf041475240d5807e1ca417a803f00920d0406a85cb0b7e00fc173890f05d6415c39b80e685eb00fc024834101aa0b9c487827501ce188c38d87db1f423de43b4902f206e201c0fa81f9036e1fbc7e540e79f9a013483c80e6823b177417a40d5807e01241a0915d01370a3c445405f9fa21f6c7fa405988422292024c05f0092016418e811d002e035401f8cfb0d0a0e340cb8319096642541cc84f1092616f42df85d11a061cdc48589c90136085a18cc36d1c020abc0de8def05fa14bc70240d5823a005c18c804900b20c743168dcb007e37f402f836d0b660abc6f780d51c0a188c35186f71c0626040fc89470e6e1f7c02d85190d5e159c8aa821b0832117a06ac10702c20e340cb866708420d641a2821f059a091411f85132112031480c80d512350c76024811d02f3004c677411d80920474024805f00b200fc0bc86b9063a33dc68184118b9a1bda18ec36d0d72250c68186a31a0107b6009840882f30db40f687670f8a37cc18e81eb0d46385a02fc04900b2017c00b801319f233dc2608cee80bf012402c803f19f2017c08ec40919fd017e67d81af10fa33dc4a18d008093016402f8049023a005c01f841102f214d425044119b060abc1cc862d1aea1744221411d8092017c0098059007e34540098179055e343a024c05f00b20124208842d055e0e642e884b3098e04742518d92898f12cc08e8d72885b104401f8017002605c46c0842d09430abc6b8442d9b0e087433c843f2272069c3e09031210213b41f18d8a88231a1401f8017002605c43168d810bba05bc6928411027235c2208c87d1b1208742088419084e362c37b90ab07cf07a442f404980b2017c00b80130b26344c0d780131a260db40838161009204fc1578197002610b40e980170b26343c10e899f098e08fc2e888ee82e3))))) (q (q (q (ReplayFast.packedGroup 6 0x305c3b388070f1607dc1f983f10f721dbc05d80bd09fe04bc3d4808c80e7457448782bb053e030202cc049101e033c009801100b200fc02480730186173412d862d0dee343c68a8d13021e3472061c03f009201640678073002e01b42c98d831ae2043c2d98d8b13ae251c091805a80e7004c00880c304b636442e6836711aa35dc68b8d9b1b5210841a2807321120fbc1c983b11729033e024880f007e07ac0d480fb03e607ec08785cd0dee0dbc3c98db30c3a033a0fdc1f30b9a1bdc35c8d7c83e7173437b8d75031236820f5c0fb0b9a06a437b81af1ae606246cb41e383163a8a039c07321c506a602c80fb0b9a0d9c16040fb8092203c07d81a9090e35c40ddc7931b1103ee024880f01f5043e210834521122ae432340fb81f606a41b6810f0d72250c4af8419016636cc31185d90dee25a439b8205049e1a6448f81b9853209f207dc1a906da00fc3b38d750f260d1407d41a98092203c08780591b0a016401f81a91aee07543b3834500f236a20d4cf850ece1e4c3e283451fc63f94353818104ea09bc1478315033d06063b48807205e0ad481b410f809206e40d48049101e06e4087805903023dc402687931f7106060248059030201342ee80291b4e0ee436b41b9821e01240dc880f1b0206ec1b686a308c60dec6ca41bb83763e041bd84871fb506ee0c48462837301646c841678a321f7a032c06502ce1522087c049101e00fc02480590372363c1b485dd0556060408741b99f0a3de40d4c0290bba1a2a036c01111da360202cc03f06820164036807505de0d9c2e688d50b3607640bdc6bf1b6d048e11686af0acd01e62ec845c80eb004402488ed0c6501b602c803f068201b403a8079024605ec0a241818fb6112c1e18601049d05ee29085b3210a10644a389d7086505163b387930f8a07ac6d94123807e0d0402c806d00ea01e40a2805900da01d430e87670f8a07ac067c9a71b1501e61fb80790c3a048a03ac03f068201d405080cf028a17b43c986bf12aa1f6c7ee41458a421d9c84282f70fae10641f7817a819f00fc1a0804900ea028406787670f261f140f582351fb5028629080a0819f01343b387c50d7e07ac7ef407580ea1da44ae87670f26201c0db83450e960a042ec875d0f3e18742e587ef087a0bfc0fa83b1205e21fc1bc8275128a033a03ac0750f260a0203ac5b3009a06247e686a70d461da4403830f076210f40db903704ea150c165856680db00fc1a0805900da051403a81d90f2606046d986230e361c820c0c2f707de148484284190ece1f5c0ec861d02f6269c46b417b83fa1b9c159407580b2051401f83410a4201b4024817b00ea188c38d90850f2610647d3824f0fb618041e14075830200a403a81890f263f020c0c1890f263f6a0bdc04d0c3a269c6c0414580da00fc02c814500f31e4c03c810e828b187409185d90122239a091c767068a269c7d9410f8ece1e4c3e281eb1fd901e6311871b1f6101b601f834100b201b403c8521014200fc1a080790a420124087849d0c6600a42ee87e0821f344c026810f10a2346a087c5dd005201342f6849b0ed206244338e7d12aa1f6a03cc04900e200fc03c87690ece20d41a28d291a2a2e6c5cb85951486132c24e83b50766123460b851d058901e601f8d8f0f2601342f6818904d901b601f834100b201b429080790143028c17b8371055901e608e863280db00fc3b4895d0ece201c0db83451a2a368424e876f076202c421e8275099a367a02cc03f0682012402c801300da005c4078d750a4201e40d481811a46132c82a817a80f3203c0b581de80db203c6874059807e0d04024806d014201e4056880f0246043c0d481810ed2209402c81b90b2a132c52186bf0ada107c20d8c9505ee13dc0a241b99d420efc75641a9901e034c4684181901e1c3a087c80f0a42043c38780a30ed2257424d88250c4a06dc02c8eaf1f3e3e744d08594821f203c014804d0bba1da443388ea81a700a42dc40a1814200fc1a08049101e034c0c0803f00920d04069880f0a421c3c01488d100eb01d45ab40d3901e1484241836f01a60e7c05140d3901e1b3c428870f009a23aa036c03f068201240368079101e034c08781818ed2209402c817b9afa0efc6b8410f901e009438785b911a1034e407852101a6028c24d8d7e80db012403680a1009200fc1a0810f101e1afc1268f76821f203c290849d0146034e08e870e81471da48428835100e12341c7876e814300fc0248079901e2212036c80f219d017668983991b210106176804106da14f402e9092809301e40098017007e01241a0915d05d60b54036855503021f246df406d807e01241a0890f22ba0a3c13a82d505d601e40098017014206f40ce87bd204e20f40fa80d302f6043c0368ad90146346a036c011006a2fe420988cb00da08bc28581370979043e8ae828f033a1f1455c8d8307422d9c623822e81a70bac8ae82e7002606e456c8d0f0147043c5b340a1807e01241a0915d051e0b5403c8013002e004405080a30172034c42781f91fe61afc7fd40d3a2ba0a3c2e8884f03ea00d4209806907a243b205cc0171b0d028e175915d05ce3dcc0c08e5a814300fc024834100f2028c8ae828f0022028405c821d03520d9c2e688d503c6173421f8ab90d3e36cc06983ef184e36520d4d15d051e08740f180171b11) (ReplayFast.packedGroup 6 0x1d4737808d03121e4c3b48faf1fd203ec40388430bd50286024880f009a3df4039c69311d9017e024804b009a3f4402f82351ce5017e4078f8d1fa2004c3b487930312201c7f98ff500be0f0c2e88955076217ac7db407180e601c40268049007e028469681bd016207b469482fd017a341c2d983990ba234c469781f9033502f64b78d248163203c69140a1831601ce0258d2b00960124039816b1b0901ce103804b009a3692038c07100e6013402482d5017a00a405080b1040e034c1e18a7b089608dc26f84d7113a00cc19a40d38ffe3ac2067c3c314f6112c11b889d09be0cd2058cebd09ca29ea050c0d5017901ce038804b009a012401f80a106d200a40588341228e34ac008915d051e243c13a80730cda3fd2058c04900e20284014804b009a00fc08380d51d76188c2f18a7b08961f6c106857d0a821cdc127855b0d32247c0dc890a8143012c75a804b009a3f440de8049032e02840b5832b1f46074c1e785891155028e132856681433f440f68e6a80e302840de80a3016201240388013019e08d405ec18b1a4d02c605180a1009a0124058823503da203c05e40b1901e078a051c0a1037a012c02480a301620124038801111d902c610f81bd1d6a05ac7d18017054e03c2051c04b0092028c024804b009a203c0a18ea68147203c7bd40a18252012c0268049101e028405180d3009a012406a8235016238c2069c18b1d6d028e024804d009604a440780a1014639cc058c0130311028e11a8fd081433e347548f7d004a139c43985190142004c249849900024214825841907520ec411b876f110e10e47b940a19efa08d472d4075802e004c0b84071843e03c414781990f7a1f048139031135205fa028cfa50fb63ef2025c049101e028400980710096013401f8327014606f403a84cb0b3601442fd86bf0b6636dc4a385e10e6e26fc3bc8db505e211aa051c04d0d7e36c2050c0710096013405084090f26028c2ca83b117f236b2051c793031210241b3804d009200744768fd708823f62046c1890f2602342e88fe6814301342a24071809601c4177840880e30134038801711b101c606984cb016201340248071007e02841a0915d05d60a3c46987930b2a1d9c3ac875d14321f143c7818f083e067c06c813d02a245643d88519104e361c051884107b9028626580a10ed215b42ca8a1901ae3dcc6528825083e106c3c987af06b9034e026804901a6039e008801711da3e92069c7670f8a234c0c487930d7e255417d80b9878e1f6c6c940b1809a00fc3bb404b8092203c02580b10b49028600b80a08097012c06980b90812039c00b85f081cf109402580d3017200fc02480e7081201341a085931ae20cac2e281d91222362a073c03f002e028407340b9809a02e40268d2d009a00fc0cb81231ee610941a081d90eb23ef443485a8824700fc024804d01420d046bc818900e636ba073c341121e1be48ae40d3824600fc11d840880970124407804b01a60044476804881ab01340a140d381a601240b58d2681a7012c008804911da1202025c04b009217d431b80b182d60122025c0d501a60134092804b0286081c696404b809a012c1038eb6809704a424e804d009201c401f8425054e02c4073834104ea364c0de837701e2012c3dc821f157220cc4528431091904a6026803f0252050c6944129807e363a092c04d024a050c1038ea8824b01341038f7c8247013401f8d9c81f71c7404640e78a3214841a082eb08b1034e06980d5809a15d40a185f081a7034c02482350c65034e02682071cda0e8c71840cf9a260e8c68340bd9c5e050c72b408d87763f22040c0131a2901666d186bf1b35013602c82e700b20b540264051843e1084191404d809201640268051011a35dc8ae828f0b9a0d9c46a82eb007609e46d4821f168e07d447980810f690236028804900b2013401f80bd00760d9c010903901a6173446a808d22ba0a3c2e6836711aa00ec010903901a618cc2d284cb018605ea05ec03b06ce008481c80d31aea35cc6918b6701aa132c14a40bb831205ea046d15d051e0bac6c78d291b42132c10f80e706bd01460248059009a17341b3803f00a20044009825b107234546878d171a26341c8ae88d509960a3c0618d1c80a3013419885cd06ce23540598144809b013400b8996809b265c0268059009200fc046803b020e35dc6cd8ba3173e243c2d982851b5604cc00c8247113e01446d3408d80b20c9c487915d04ea0a3c21481b70ed240bc0c487930d7e201c0fa8db70fde36d203cc89f00a306cc098805a809b01446c2803f0092016402681071aee366c68b890f04ea2e8c0ea8169030236a2026cd771b36364401485dd009a243c6d3827503f21f9c31f405180a2023421a8d710f2606246c480791b1502366b88d81009a06ea028c05900a2095419380bb121e457413a828f085206dc3b4879315d206244038d1b03ea1fbc68e405184aa014402c80bd011a01343c98d1a817b344c046c49d020e243c13a808c80a3095402480591ae600ec1b48029001e0144687849d22ba0a3c4878275009a0bac014803b1af6348c57e8801100e1e3c3c680bd0252454c0608125027a14b406c84c507590146175803b02aa0cf422c91530a5a014410884d28187108410f8a3e818300ec29b8159024102ee24e8381014502363b48761205e)) (q (ReplayFast.packedGroup 6 0x348207ad019101a42cc0c78a171552041c11083e312cd00ae081802b054628b4139891901ea0b3c14684c5220640640d6880d04362a12094c42107be207480d844920f6404207dc4e1011103de16a80c280e740c40c780728187355407d8081025e03dc0948d211a96132c57d80c281ef108421283410a42415426280f7020a076416789151ba903de01282a7020a03dc167813d0ec504be07d8081093e0d84094c3410a4241542658d2081f7020479d860701030e3404080fb0c52073a07dc2a5103e09bc1398009004e18a4077c8a70e1a1ce41f68a0308ad02be255888681270a3c2b3821b0f75019626a806501d9023e6a98081807e352a03ec3b70b6901ce3a78427044223c43f540538a421b0c21382250dea1b6c40e82dd2006216c44a807d0cea11a42368253014900b6039802c809b0f2424a402d8d520134016404981ca170c07d402d80a6023c024802d1aa50126029808f005a06bc46085e705a61304276813901020122047c08f0716149424b40538d52014c08d82d5005a354c01688c1007a360c2f3830100ba005c3b4880700023d8c272868d01de002420c87fd0ff63d3a02ece8d00023a72024c03d00923d8c7a784fb1ec100f66f580491bb900b601684c109ca1a3485580af09260024094402d807a00b403783d7009900b6016805389ca124c0498488805b0f5c0268053007a0f5c08581130d1a00b4855805d0a320c0409780171a4a053c6c5412f9a42053c6ad41298a62149c2558089077a103442f847506f904960418d3a8247020c6b8411181063582037c23300dd0176346800909ca124c25690ab0bce15fc01e801107ae0da4099853300ba04441f5806708fe217a088c4e5092612b42f382130221044e5998d4a821733c400b8cf6820f05e467840d38baa0e6205cc7c50fae21da01ec3d7007a013627285e706d2125c249804d035e1754255856e809b179c1b490870172041a01ec03d000201340698de50312375c3fe80090d190136069803d0226048c08982d502c20f5c01e83010002120c1c6842702160134743899516a6146414784a8824700040c58e9482270f5c01e82d50602034c000813f0eba42cc6ad8427106d034e27681af0127178c04984e52156044c1f48493086e12b40694117841e154a089d0ab09ca124c2ab83e6822311e420b847708de0e9a02fc25d036100f602983d7007a13b427281c10532124c24c90ab0a32275c2f383690226187416985c902220b0c2d984ad00be18ec02d88870d6a305c1f7820f0cc1044e1eb803d215614642728493020e12ac4439085077a1e72083c4ed09ca124c85585e706d20444256876d0e121c342e490a30bad03ee29e909305d64574371871881cb0b54849908701c903c6110873081df124c41883a681cf424c072c53d05d625a438a403d807a0f5c0d780b986d21dcc27285cf0bba118432281110dfa0f1405c80ee807b230443e81af02de177401e8e9b1d3e3a1409c837b1d3100f643e81af01e20f5c0d785dd10fa039c16a803d01ca03ec1bd8de909f63d6207dcf6b10ca37b2072c4e501c9039e09c80e681e33c6c4a18f1081cf3d444a18f4a81cb177404984970a32149c842841903d20e9a06cc4ab085d035e019811680eb1cdc03a40d584c618d2069c239028d02ae08980aa819f174413b40cd8dd609c205ec08319ed02e62ec81848163184c24b40a18c42238204dc5e909f1024e1b690a4801f0db4007408f87fa0eaa000c177000102362d8809280eb178410b407192863c6a036c9431ea1017e7ac89ff1bd1017604485290922158c0b1404d81364342025c0011aa900a64a488550bed0006000807101a20134024803f0052017400880170026012c0de805f00da01d41cc84b3212a124c29884c509aa242c49f828f034101d60de802906da0134024803f0066003c6c182fd1b16188c291891c80db345417e8d1d0c4634443ff81e5123a1cdc26a85d112ee03b42478065860624ea02fc80f01a2343c6ba85b31ae213c41cc84b30b7a1744249805f1af9012e01f804d009636746c3810f1a3216cc1cc84b30b7a17442498daf00bf251c26a84d908d6431413480cc80bb000402e840900520134025879300be361c1cc85d11b59017e024804d00520b540258793071a2ba40fa8d87006600740328dad01522fe411b83d280970124026804a80bb00fc0008029009a01244b7804b031236744af841909e61e4c6d6805187360ada025c80f1af100a6024880f009601340148011002e004c6bb8da5037a345c2d980331b0a275c4a3805b014e01446d388dd03f2066c6d4405188261372014c0290096013420481890eb23fd44c685a880530124407804b009a023a000c001009200a40288409002223b4024804d0022005c009805f0b66012c036805d096616f42e884930676365c23584d909aa09a4072897c80bf23b468940518092203c028801111da35ca028c409000100a6000804b0092102400888ed1b210006038804d0092017c00082351b25000602680490002004c07385f51cd90006024804d05aa00fc0508075011a065c0c487930002409c02887ff0052364a028c0511cca21a420e8954811b03440cb836f002e250c3b4818900021d9c40390270f8a00cc04680b112aa17ac20e83b10f360f0c6c940b18172255a046ce6d1cf200a406740759f92) (q (ReplayFast.packedGroup 6 0x3cd40208ec30906046c4e4802f0e6e1eb479b40e5805a0db42e887b30732051a058c0b107ae002404740b58206174415b40b182060174016836d0012178404880b7217e1314047896102a1017601680b100ba0abc78f40b18162040c3118737067e2722058cd4d00bb00b400481db00ba040c79b823f08a60296081802d1e6e0024789803f1e5e109c12284830316275c16a802f02b629e4761405d805a01747948009014a3cd4789803f1e5e0fd41b690bf0e6e1784241811b01ca133c0178ec3059e04fc058405d8012046c39b80a506da42fc26782cf0bc2039405a8081007e0174120843f02a21e8c08a40b58e6e02941b690bf099e0b3c2f080e51d0a3afc09f80b500863c5205ac0a51e363c441b690bf07ea02c63d2851902a102962f0802d09060294789866300a213a420c802f005a08741b680e5087e121476140a586da1ecc30d85e10cc61cdc02884c509aa106423983970d22203410d9031011e1d1c3f181e68103108c0744009918200240e4811c805f3a3c0168e8a8013002405a802f0caa33d41528273059e0d0c13a802f0102042c0b4408180120a9413982cf068609d448b802f010240143868169212a041a017c1c9005d01ee24981a3016100be03d802f0012046c15280b504e6131416780a512ce34c2052c009023601ec32a8d2280f7002416a807a81030b1c146862d118501ee00480b5098a029401782a504e60b3c4b3807b068203d404080131a3a362c1cc862d12164252040c009005e029405a84c5054a09cc167896700f60d0407a87931202020443f8fed07622fe2052c02f0012029407780f505aa0c0207ac017016a13141a18275206e194c0db847b04361c7c6d040ef80120294152802f0382131432a8d7d0ca6004c6b88d7509e2343a052c07b001100be0e4802e813705e4137402f801200b4017809b0236349a04dc3d705aa0c04016813f01360a9413982cf1b2e109c415409b805a19546b9407b81ea0742017c009005a0d0c04d81d11b1d0026004802f19f9018600b8792801301840178009093e19540b88ea680c307240b1802f01de002400b816b02c2108c00b8769027e1c7c3ae9085104a218c859851b0a3e26ec030807b07e209240b683211432132405282b908d221143a2867119b105ae7f282a506c210ac1a087fb21a23e120b1c02f0bd203bc00480170f2e23047e38eb503920d841578fd5068221947bd4159806a243c09a830d22a6054c48f402f801205c40e48009002e00bc0ac80ef0caa05ba017c16b02b20a9440f802f21a237c20acc009002e058c0ac800902e203bc32a8d7482c705ac0e480ef0012005c32a88c102c505ae0b8800881df05ac004801701de0ce20b5c1c902d505c600b80ef854a03ba0b5c16b00120a9413982cf02e20a941378275002e05a20b8c12b1312127c09580171a4604ac26586bf0ca63e7a0b5c00902d60a9413982cf04de09d440f802f002e19540b48df082d70a9413982cf103e00bc32a80170e1e23e46cb40819202194c7d94009933205ac0408cfd0012366c21185e9093e07241b08655137e34ac6d48d411aee23d46d34009871a072400440818d3607240b8849f06c20d0435f8da3010234ca0bcc27304ea0b3c3354171871a002631481cf001105be6fc8df3084216ec0b040ef84de09cc13a82cf02d1002615285e906ce18a4491800904de03bc139416b918218cc6c84169a10640dc10d86ee82c73de47c088b702c30d841a0415d92ca05420acc4230915054639b815109290556403831281e304fc211822101e22b2c28c90b3092e20344e54073a16601ca06cc4af0a721d442c380d882a30e942b08306829f0c5c12c41398c3a04e20a3c07f1e6d047e0aa811e828700b412583ae827b029c2a441398e560b7a02fc1dd115900ee01d8027073a006409985c5113e11f416c829700b608a402f8130825f174c0c1865e825b244c24a407f8cce01fc016811d8206354203fc66700fe0ba48688271025e0aec14640fd86a60a3203fc11d01fa3c5c7908e4500fe053a08ec599023a01fc0378188823b199c0a388c11a9501fe07e807f0157012c78b407f9a9a03f408e80ab1a9604b40c48107084e087c21f817d034e1464290807f068204f41758890825b02ac6a9411d8cce17d40a340fd8cce050a055c667028e036c01f812d015603f46ea8f0f1e2e3afc11f8139044204741188e8502ba04fc17989b28157199c0a380db015503f633381470c5203f20a7cf2b002a06220a1c8c1028d047608e8142828f040c0a2c6311e6104e6720849d1e2104be407862b06920d4c16b8655048500de01b87f908260824507830503e1043e206834e82070abc015c02b1ab503d6004881e81d314440be8811079900ae6a68a3100560e3408183d7084204bc12280f505aa0c040b0810f028e0884074823f14f23a12074c02b1462040c09780f5028e0f5c16a8301021e051409c80e910c904e61ac8499084203a42c088151d2204e4749414782161ae20a2ce891e223764499867e8273177c1a3412f820628c4015836d021e1ae4089802700224022081cd530c1a28c207bc497092a13144cd40f5831628c2015c02b1ab5030e013881e81031484295402b9a9a030c04080f71aa6043c6a584f1060210841ac802b01ea131424b851907be207441290030ed22aa408382211596) (ReplayFast.packedGroup 6 0x99412b80fb21da19741f7841502d2146438389290e0609cc34a828f1102067c3e28ab907ba360a03bc147005a36040ed81472086275c0b6801b0052065c49b81a501f6028c03b84c5092e360c28c808102523812051c46b022e028c134818c82db006c2e7817505061d6a0b5c02d0ed2062441288071f9a42d47ed415583121da40aa8dae825b1574096413588aa44dc09a80a700b505a649e849682c7046404b413d85c2270207dc0330036069409e805a80ef00b403b88110a2202f43b44077872a0e5c03b83b719ee03ec6c14147828e006c2ea817505060a1c02284ab0562039408782e312c603b438a8886828f275c0cb801b01d2039c2ea8175050e0a0c02284ab0ff200a402d81a50192035420680ed127202d2066c02d211e261c01880b509c61002031c02d211e0b840a3803080af006c2ea817505060a1c02284ab0ff200cc02b805b034a029c0648549130e095c05a84010712161404b4057803617540ba8287008a12ac1a6901f0192015c48980f5016a0a84270807a80af446401985d500360114255889f05c2058402b8063019a02d404b8471070d058688c82e10a6645620a4c5e105421d043bc4147853e09ca06cc0332071033e06780d906c5051600281d082870edc6bc410786da1dca07dc423084e3ea2070c5a10afa0f8200fc28b04de170400f8133006a0dfc070913505a100a601480fb0a7205243a840fb805204ac23085d30b9e00a41458331040203ec22281070d7e0b346d44107859a36da07dc69b19f900a60a3802908c2174c083802d1302045414582010b66007c67c8947059a016c0d28d97045a03ea08ac02d1ae5041e014801f0516041c6bb8d91040223b467e41078516007c35f8d7f1b3208044768d048053051c014814508c2041c0b085b301d6174c4c0828b04de0a3c0b1808121460edc00f818b128e1d5402d81a512a2050c0c687c5036e095c84481150726106421080971a05058e2e990a305160edc00f818b128e1d5402d81a512a235ec0c683f50ae2095c857892719e9058623085b30ba626040b0828b04de0a3c85182cf0b9e007c4a3805b034a050c0c687c104ae160c818856703ce087c6d741618b9e35e20a2c161020e11842e9828b130235d4166828b003e251c0d28da1028a06320b0c4610b9e3672083c10700520e34145826f051e428c16784610ba6260407585b3003e00840cb818b128e1d5402d81a512a2050c0c687c104ae160c818856703ce2204019809700d21d4c237844e820f00846b8402988c2174c083802902c2058c6da83b707ea0dd46d5416388c2173c6d841619b4600a601486bf020e11842e98da708c2173c6d283b7003e0fd455d828b128e275c0d2818d028a36a208dc3b7157500a635f810708c2173c2e9801f00520a2c2d9894713ae06dc08d805a820f00844c5802108c2428c171828b0b66173c2e9801f1ee2251c10082cd00b615547dd822d020e03ee2b38265031903e607d8886810b03e44c78a1b010a07fa014cf851fc63f840b083b7005105867f081151fc9052634284610516174c18386e304dd017639f805c828f0ba48514145836e04520a1c01f033a06dc08dc20b031903e607c811a823b060c0c8411b943607fc46385788147075c15480a2822f17844494115876e178439b8115051e42b437484c50de21a5c18f4115833a129c3de84c5108e0a6a083c5670a7e1b4a049c7370a7e1a6435884510b0a1db202ec4070e310086000805d07321754017880f000201741cc85d50c5a00842598493212a0ca4017809301df13540774093800200b408180931e3e242c37184cf04d20b32077c0ed08760c0c2e3838480bb0004261802f00420174476814481d317542098215013e1f94876804f03ad00e601c810681cb03a425f405d80020dbc1b3819701de130c01f81030c461c6c047804b0b661afc85f89470bc21cdc4eb809d0ba21b5402d805d045a0d04072869882171dac8398876820f18a40b940f58066103429d40b98baa108405c908915720e4c2b990e281df0004261802e818f031c18b806a81d3104c40540c383061d5a05bc01d028500de2e88036816b00b41d7407b80f609ba055c01b0f310296081814680930db4024409980321402049c1031e6d023678b80658186002201ec5ab011900be017833f007900be01780ab1bbe00f40168ddb0206188c052403d805e379c0558ddf005a376c081836d007a1a8c6f080651bb2024c6dc86dd0a9e201a049c02f0156377c1b6802d1bb6040c01e86a31bc200246ea803f00ca37641db87370bc242fc02881e5128e1ac423984c501261de2032c02f0156377c01680b51bb500f6004802f1baa00fc01e8dd71bce02ac6ef802d1bb6040c1b68de30e6e42fc0a8851900ca37642eb83f50f020f746dc88250b661dac4eb8947099e016c16786af062a079a032c02f0156377c0168ddb020600246ea803f06da42fc0a8853d016e026403240e5883214843a440ab8c7a00be0178a2f001202aa058cbf9082604cc01a8067022e08ba045c2eb22ba022c5b340a58e6e0f6202ec2eb0291010635f8f46805f00b405880091e26010478f821d005e08fc052402f805a02c416a8ec3090601740048f1300823c7c08d802f01ca00fc1b683bf217e02dc3ef84c50a05010601680b100ba18ac0048f13007e3cbc4d38f3301ca)))) (q (q (ReplayFast.packedGroup 6 0x44003802f00661ff46a64011800200440128029000e00bc35f823500fe3d22014c01100520dbc003802f078629ec282844b0fb6093c18183d48053004401280070d7e00bc22583c30bc63cb41e080910d7a1f6a012c011000e00b40254011800200440038d50802300e40008029002200940038103005e00c434285b306da1a8c30d8051128e079421d84d500c500c60038103032e023c041803112bd00460148011000e014c0208f3e80a7001c3c3800702060fd402985b300ba001c2d981030c4600bc39b85e1128e016c11685670d321abc20c804b215e1afc1db8f4480a70dbc1fc903b002a1a0435f8e448023001c0148d59000e00440038d5280230b541b68103005e0dbc1fa89430022020c2d9868500ba00cc06c87370fbe11ac4a38519059e1d5402d866f014e015c0fa88e2805300a401fc007000200ba01ec21909b643aa014c02900020096003804b0d7e009201cc007007d00a60028028806310640284029800e00046a7400580020db40038021014a188c85f85e1077e1cdc2e8815100f6079429e848f09d2135407780ed000a000c21d853f007a021c19a4025800e3572007c423102220942d6886a801b175400d809f042a104c5fc861d029d002e0129016800f065c00385d30c3a002c17487f104060284128827301fe0cbc15e8257044e090a005c007010a001c2e9801b02ca0a1c14180390052002c0068123001e0e7c018800702ca085404f85d3032e407c13290ed07de305c468400d800e059414182870036174c01c809d0062001c0b28283050e085404f800d0016174c0148197203e0d3413280fb21da0fbc05d807300a50276003816505060a1c00d85d30072001c04f803502ca085400585d3032e407c13290ed07de457414782eb036e001c0148425033a1f1404e80831751027655c8d8307b60f7420c8519024e2824370815311fa421a018c00f1aee002c00680308073275c061400d800e18742e9801b02ca0a1c14180390bb21a9c0064073824a02f433c835c80a7020c6c14039800e027c0cb8165203e1aac12b8566801b030c171873f0d4a09ca005c0070ba60d9c3d984be800f002c09580f7000e003c014800d00620324029800d000e00c401c818880a70034003817b006100e600a898a8063003c0148337031236a2006c0390015001e003800b037e0dac0cb809d088a00c44c7400b801618ac174884c8017006c0948052800f176c2e7875f0c461cdc0068007001601cc82b80a320860b8c134805b215a1ba40e586af0a0e185489e868e80b322147c2405380a617540078029016e02e402c40c981c2020c1d040b98baa00a42fd86bf1b6a2cc46c640b78192361202ec2e300b9014e029801b02e901ce003817480bb188c02e4053819a00a42fd8073019a0a0c143800f01ca02dc02c86bf00a636d44298d48816f003c02c80290106014e00d8283050e003c01486bf066236dc6a48d8d00a602e46828d9901f6179c05b407380e64574147801b05062ea40db819105420692039c0cd001e03a407b807300b103de007833080e700a4041803500361afc8ae828f1b6e363410f83670172067c6cc87c10f4e01cc68240e985060a1c072c46b04d2045a070c18910f503360078d9b01c2039406640b78e7602da072c01b0fb6003c0148d771b4e36a410f810b1b4a1a74141828710c6447c33984270e5e33f42f380b701f5038606687db001e006c4768d9b001e00d48ae828f1aee36a467e80730f824182066c01b001e00a46bb8d911b3603246c28367017242fc6d440c99b56369c6cd87831a2d02de1508778810b006c04281ff013e286c47688a28157050451240a38b9e0a0c0e6819280af10ec02b407b81c224e2027c0230baa05d41418287008a12ac25789d700b6060c02790ed081603e2031c08901da0e24226873d0a2a016c02bc22d096e025a007c029032e003c03d801b0baa05d41418287008a12ac3fc805700c6016c0d280c904c6033202bc01b0baa05d4141828700ae0ac40878161016d01ee014800f01ce0bac87a853d212618741e483cb119d01de00d80e501d1003e0078029003617540ba8283050e011425587f913ae016c0d280c901aa10341b2845a801f18341b6802d00ee00a40cb89370316410c4eb81a500b603ec01880ab0246003c139828f0146174c04f87b3210e06dc132807b0dca067487684930f8a0fbc2d740a380ee006c0a3836d032e062c0168029208624dc4eb80fb006202ac09181a5014601ec6b981430b6901ee7b68f6f11023b5c750871f1bdd003e821893713ae016c0d2801b0052003c2e9809f0c3a099413182590cba10543838168801f01dc00d814706da065c0c5802d0052410c49b89d701f600c4055800f00b6069407b84c5092601ec24b83c904d2149c0c6841701a903de01681231ae20d6c6b9814301ee14643a38d74828f006c094c5cf02ea0a1c4eb816c8103006c2ea80ce80ef18340249043028e00a40cb89d702da01dc04180810ba6027c0b282150c3a06dc80f826521da19741f78415081e05a4076870704e60a3c0ce84d50f8a16bc2494081805201dc041904313ae05b40ed801b032e24dc0d280fb014605ac0ed81970036410c4eb816d126e069401480fb014601dc041815480ef410c4eb816d005a051c0ed8029032e01dc2e9809f02ca085430e9103203e) (ReplayFast.packedGroup 6 0x1c15780091abd00060048001004f0abc6af4021804e00841578d78804f008400880091ad1008601080270206012c004896f0c1a3592025c3f501be25bc014c0091ad9009e0108009004e0edc02983910c1a017a013c36d004e001c6b680b107ea046a010c0050042001c0048d6a8043001415780211f2a00440048f688043040c00b807c8013207c152834300e60022006c2af005a00a2002c04d009617440288657137e0e6430e8021005a0db4032812d009e23342f08005053202946b281c100f2003427084d500d6022203cc0010121019630e82db0e5601e448c404f809617441cc804d13ae26fc146805b04e209bc372804b137e125c01c870708161ad432d404d809e012e1b680651256019449b904313ae016c0c1861d06da4494026807f0106001c01080630096146429380870e0e09cc37284930932016c04f846501a9021e49a8265013d012e24b804b0805018e6b280b100c501fe032807f06da24aa03fc065000e3582032c06500fe021c0008d60813b044c35c408780fe0194157809c80ff0194016836d0166021c157802d06da004478f81030d4601fc03e8f22810f044c0438f130d4601f478c40b3800201941b680b3002e00b46b1807d1ad102c627a8d64804f009c80b40af8022028e1bd8d6a80db0abc0368d64807f004401f8f56813b3c440088f1c81330e240af4091805a358a046c4c51369022e49c84e109a101ee03d8089095a142426a896b0a2d0216150816c8007000c09a403b803a00ea03fc1df1a9901761a4805c80ef0d2c0a44005805a0012037c01d021d01ae00e80f480bf001c6b24055800e01060008102807f07e40bb811315d100d6046802d1e2500260138008804300d41b389bf0042179414e80650046010201ac019121e457415d80db05d6187403b805f0b82174c2e5828d00ca0f941858309123e022c4378519006a01ac33083ef0426015408f806f007e359449680991add01561f7890f22ba0aec1468353069201dc03282f305ce036c0ac87370dc61b6411e81010a2e0ec41e787a707f601548118419010a0044000807f1e4902160328d6f0d7e0212035c5cb0c9201ac39b86ba80bf457430e82eb121e0aec04883e50e260ccc487915d0576024430e809d00be1cdc09c828c813b0da40f0405f85d6243c8ae82bb0366187403b809100ca0b9c0528001125a027411e805b061a0bcc03c85c91abe22c402f88b4813b0aec07e40918116146404f9043000e187403b890f22ba0aec06d813d06c202442c181111ade24b409783ef0133413c474408b8c3a01dc487915d05760bac38c87170a2a0bcc395828d0ba600d400d809f024e030c2c1858d025e084c08287050dc61b3408083cf0a2d01de175853d00961c5a010c02100ee0b52010c5d106ce42fc169801f000e008400080a480f31b8438940678046092c2ed85d5050e011402d84af03960644130894101f1016601b805308460db44af80130f9e00ba01bc0530a6a00dc0c58e2c806f014c006836d01a200dc4eb896901ce056c71a813f00b242fc0ae81e480b335bc029842307ae00b41228e5113ce0d6436486c1095626e451289e4806f17341df85db1ca2187c72480f1009238d2006c3290ba2003402c8066801b0ca4029800d0092062c71a8e2d01e200dc724400d8cce0ca40298423005a257c009800d0149019e15b8e5080b3014c211807717f200bc1d8801321e50016002803e80771034033847f0211006607582e7003200ec06d8d650022016200cc90f014600ec00c801f9ade1afc6b34019803e03140998019211e124c07180ca803f03ac04c807905ce0a24142801f026600d42af822f016e227c0d9821880f30264144828507ae04cc01a8019011602bc03c809c815f04cc00c84b501ea0304044409d85120a1409980350972227c2d8805b082e02da045c2e701320a2400f8133006a006404e84b90162022c05781f1016e0862057c099026600d41c1840d0112055c479812104d202fc079409d8076028c00f8099026600d400c85b1096a0d4408983ef1ac2026424c809d209d028e1eb801f026600d400c8011004203ac17380a305b2227c0578275050a016c05b83ef0172026424c855f097216c4286850b082e06cc3da813104c6099c01786170f56061a05cc0eb07ae02bc00c813305b200d444f828500b602e4098803e8173008416c80350266227c142805b016e083c8ae80c502660064134887911e6156406e84170b620b9205bc133006a0064033825f045d02be01a8133004202bc09088750aae288c1bf40af84de0dfc15f88750a1e037486240a38042004400f80011e3900ee00f803b001102860da8008813b14645b340919eca1afc0248f5e803f006c01a81330516007c0c9837f032a0b240d282e103de09aa047c5cd003a043c3fc824b01f1021e0818f12810b3d543418b5f1ebd01ce1438073114e0214139400d801a059404f8bf908260854063837280e7071c039408583560cb40e2847a80a7014c004829d20860714039c6f3054a0d0c23d82730356011c4534063805a14e41b187511272012c1e484b1074a0d5a029c03f19e501460a280ce8083174c379893100820472026c5d308c100a60148f4c8097013424a8497079609fa020c1c303060714395867a807302bc2494031862231445884029800e000478f40258002)) (q (ReplayFast.packedGroup 5 0x183400382af001600247a580170006014c0168f4d000a3d443658d6480170004208800b000a001c0bb8009000600041b68043217e359402c85d6801700240484007800600bc0038009001e002c0068062801f000c017800f0006014c21180010c46001408387df011a0792007c003005e001c00480011ade002c0068005005a3d747a98e4d002a12943ef85191095002e001800b005d0036001802f0002178400380090096000c157802d21461184858814b059e16fc3068d65001a024c27e8074801b0004002816680171754000836d217d000e27a80330002003400d80030baa034c3fc8175002224dc143800b016a00ec054806f0276261c03b81a480170034001801b0baa05d4143893701a600042f0822b01160a8407d40038016003c000800d06da405c00d8009000a24dc0d2801300b603ec11680a70262000c09b841708de058c0b4401386a60a1c362400b801e0db400680010016006c2f0802d00320a4449b814b0516026439b9043079e01ec02b805a801f004c000400d801e0032009c00500b9003e00785a309c200e2007c011001e02d2008c4d50956124a007c01d0066000400282af087602a4035840d00d200f41168261012e025406b8695023220ea006c009001a0094089400d801a002400280111aca003c01f8f10801f00240088005015e01c2006c009055e00340128f4a801b0024002802500d90006000801304e609bc00685df001d003600980010bb609cc171891904de00342e683990e161bfc033828c801b001400680550c1a3594009827305c62464000802702da040c089809b013a3daa009c60d004200240118d610012008c6b28005001a004c08180a3004d008e0068013008100860478000802700042e7801b02ea0a1c042400d80120032007c0a10506011a006c00d002235bc008802d000a3d740008483001e00d40fc80610c9a35843168e4c801f051c000c009001e000401680111ac5003e00082af022900060048001001e01540108d6101a6008c2ea81750506410c02489d701f500060078055004200ac014800100a608842158d61055e08fc002802d004617540408045048a12bc0188175153a02ac3608a9a801f000400280550206003c0fc8d6a801f01540028d6b005201540078d6508420004002802b020601241a08969006e02b4009882921c60f7c026827b0cd5013600282cf04e227dc146835306160c2435b810d029900de0108001005201540818005007e13c4686400f804200040148055001e0f5c058400f8206014c110860d00a600146b2800f0ed6205c7ab8355006d00ae02a8d6e80530004008802880030abc000802b0097) (q (ReplayFast.packedGroup 1 0x940048005001a000c029802d1eba18346b2800700163d5c00b84230002059c842400d801218346b2800d000e0dec006800b000e0024002803e801b) (ReplayFast.packedGroup 0 0x128009003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33942 : (runProg 6 (evenMask 217) (s33942,get4 s33942 0) p33942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h3 h4 h5 h9 h50 h57 h68 h70 h73 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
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
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33942 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3633,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u70 Z1127 70),Z5323,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1955,Z6242,Z1955,Z1955⟩,⟨Z2666,Z7131,Z2666,Z2666⟩⟩,⟨⟨Z331,Z3868,Z331,Z331⟩,⟨Z1333,Z5537,Z1333,Z1333⟩,⟨(R u112 Z2076 112),Z6464,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2822,(R Z7287 u122 122),Z2822,Z2822⟩⟩,⟨⟨(R Z612 u68 68),Z4902,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u96 Z1546 96),Z5757,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R (R Z6743 u4 4) u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3104 u122 122),(R Z7471 u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5156,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1753,(R (R Z5972 u4 4) u68 68),Z1753,Z1753⟩,⟨(R u112 Z2430 112),(R (R Z6839 u4 4) u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3393,Z7656,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1164,Z5373,Z1164,Z1164⟩,⟨Z1989,Z6310,Z1989,Z1989⟩,⟨(R u113 Z2714 113),Z7158,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z377 u6 6),Z4152,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5568,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2150,Z6542,Z2150,Z2150⟩,⟨Z2864,Z7333,Z2864,Z2864⟩⟩,⟨⟨(R Z666 u73 73),Z5007,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1580 32),Z5792,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2313,(R (R Z6765 u4 4) u68 68),Z2313,Z2313⟩,⟨(R Z3180 u61 61),Z7505,(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z967,Z5197,Z967,Z967⟩,⟨Z1800,(R (R Z6002 u4 4) u68 68),Z1800,Z1800⟩,⟨(R u112 Z2473 112),(R (R Z6859 u4 4) u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3446,Z7733,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3756,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1198,Z5414,Z1198,Z1198⟩,⟨Z2016,Z6354,Z2016,Z2016⟩,⟨Z2768,Z7202,Z2768,Z2768⟩⟩,⟨⟨Z498,Z4588,Z498,Z498⟩,⟨(R u96 Z1446 96),Z5603,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u122 122),(R Z6592 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2947 57),Z7399,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z736,Z5066,Z736,Z736⟩,⟨(R u32 Z1632 32),Z5823,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2343,(R (R Z6786 u4 4) u68 68),Z2343,Z2343⟩,⟨(R u123 Z3255 123),Z7548,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨(R Z1015 u4 4),Z5257,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1847,Z6118,Z1847,Z1847⟩,⟨(R u113 Z2509 113),Z7047,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,Z7759,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u70 Z292 70),Z3824,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u96 Z1242 96),Z5480,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),Z6414,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2784,Z7248,Z2784,Z2784⟩⟩,⟨⟨Z546,Z4783,Z546,Z546⟩,⟨(R u89 Z1504 89),Z5692,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u123 Z2227 123),Z6656,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 Z3043 123),Z7430,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z774,Z5110,Z774,Z774⟩,⟨(R u96 Z1656 96),Z5868,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),(R (R Z6808 u4 4) u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,Z7607,Z3323,Z3323⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5287,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1899,Z6154,Z1899,Z1899⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7089,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3534,Z7797,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1131 70),Z5332,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1960 70),Z6256,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2671,Z7138,Z2671,Z2671⟩⟩,⟨⟨Z342,Z3876,Z342,Z342⟩,⟨(R u89 Z1339 89),Z5550,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u57 Z2089 57),Z6468,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2831,Z7310,Z2831,Z2831⟩⟩,⟨⟨Z621,Z4911,Z621,Z621⟩,⟨(R u96 Z1556 96),Z5764,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),(R (R Z6749 u4 4) u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u125 Z3145 125),Z7479,(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z924,Z5173,Z924,Z924⟩,⟨Z1762,(R (R Z5980 u4 4) u68 68),Z1762,Z1762⟩,⟨(R u112 Z2434 112),(R (R Z6843 u4 4) u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,Z7663,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,Z5379,Z1180,Z1180⟩,⟨Z1994,Z6318,Z1994,Z1994⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z7164 u122 122),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨(R u70 Z383 70),Z4236,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u123 Z1404 123),Z5573,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2162,Z6552,Z2162,Z2162⟩,⟨Z2869,Z7337,Z2869,Z2869⟩⟩,⟨⟨Z671,Z5053,Z671,Z671⟩,⟨(R u96 Z1600 96),Z5798,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2328,(R (R Z6771 u4 4) u68 68),Z2328,Z2328⟩,⟨(R u125 Z3192 125),Z7522,(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z972,Z5221,Z972,Z972⟩,⟨Z1813,(R (R Z6008 u4 4) u68 68),Z1813,Z1813⟩,⟨(R u112 Z2477 112),(R (R Z6865 u4 4) u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3454,Z7737,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3761,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u32 Z1209 32),Z5423,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z6366,Z2021,Z2021⟩,⟨Z2772,Z7215,Z2772,Z2772⟩⟩,⟨⟨(R Z506 u73 73),Z4728,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1456 96),Z5621,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2198,Z6612,Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z7407,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z740,Z5070,Z740,Z740⟩,⟨(R u96 Z1643 96),Z5836,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z6790 u4 4) u68 68) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7561 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1022,Z5261,Z1022,Z1022⟩,⟨Z1858,Z6130,Z1858,Z1858⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7056,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3510,Z7770,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u70 Z296 70),Z3829,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u89 Z1281 89),Z5493,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2047 48),Z6422,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2795,(R Z7254 u122 122),Z2795,Z2795⟩⟩,⟨⟨Z556,Z4814,Z556,Z556⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5707,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u123 Z2231 123),Z6676,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7447,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5137,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5872,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),(R (R Z6812 u4 4) u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩,⟨⟨Z1070,Z5291,Z1070,Z1070⟩,⟨Z1920,Z6174,Z1920,Z1920⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7097,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3579,Z7804,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u70 Z1138 70),Z5338,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u70 Z1968 70),Z6274,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2675,Z7145,Z2675,Z2675⟩⟩,⟨⟨Z347,Z3880,Z347,Z347⟩,⟨(R Z1381 u25 25),Z5558,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2130 u121 121),Z6480,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2835,Z7314,Z2835,Z2835⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4926,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5775,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),(R (R Z6754 u4 4) u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z7491,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R Z932 u81 81),Z5184,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z5992 u4 4) u68 68),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R (R Z6849 u4 4) u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3427,Z7669,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3703,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1187,Z5388,Z1187,Z1187⟩,⟨Z2002,Z6323,Z2002,Z2002⟩,⟨Z2748,Z7182,Z2748,Z2748⟩⟩,⟨⟨Z471,Z4396,Z471,Z471⟩,⟨(R u32 Z1424 32),Z5579,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2169,Z6570,Z2169,Z2169⟩,⟨Z2876,Z7358,Z2876,Z2876⟩⟩,⟨⟨(R Z697 u6 6),Z5058,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1604 96),Z5807,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u125 Z2333 125),(R (R Z6775 u4 4) u68 68),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R (R Z3232 u59 59) u61 61),Z7532,(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨(R Z985 u81 81),Z5227,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1818,(R (R Z6016 u4 4) u68 68),Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R (R (R Z6871 u4 4) u68 68) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3462,Z7743,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3793,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u32 Z1219 32),Z5453,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z6384,Z2025,Z2025⟩,⟨Z2776,Z7223,Z2776,Z2776⟩⟩,⟨⟨Z512,Z4754,Z512,Z512⟩,⟨Z1480,Z5649,Z1480,Z1480⟩,⟨(R Z2214 u59 59),(R Z6620 u122 122),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z2962,Z7416,Z2962,Z2962⟩⟩,⟨⟨Z748,Z5083,Z748,Z748⟩,⟨(R u96 Z1647 96),Z5852,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R (R Z6797 u4 4) u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7573,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1037,Z5265,Z1037,Z1037⟩,⟨(R Z1868 u68 68),Z6138,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2554 113),Z7075,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3519,Z7776,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5503,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),Z6434,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7267,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z560 u73 73),Z4848,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1521 32),Z5733,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),(R (R Z6734 u4 4) u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,Z7454,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5141,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z5938,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R (R Z6819 u4 4) u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3335,Z7645,Z3335,Z3335⟩⟩,⟨⟨(R Z1093 u81 81),Z5303,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1925,Z6188,Z1925,Z1925⟩,⟨Z2646,Z7109,Z2646,Z2646⟩,⟨Z3614,(R Z7812 u122 122),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3660,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1143,Z5359,Z1143,Z1143⟩,⟨Z1977,Z6298,Z1977,Z1977⟩,⟨Z2680,(R Z7149 u122 122),Z2680,Z2680⟩⟩,⟨⟨Z351,Z3886,Z351,Z351⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5562,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨Z2839,Z7320,Z2839,Z2839⟩⟩,⟨⟨Z648,Z4965,Z648,Z648⟩,⟨(R u32 Z1575 32),Z5785,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,(R (R Z6758 u4 4) u68 68),Z2295,Z2295⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7495,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5191,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1796,(R (R Z5998 u4 4) u68 68),Z1796,Z1796⟩,⟨(R u48 Z2466 48),(R (R (R Z6853 u4 4) u68 68) u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3437,(R Z7675 u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3716,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1193,Z5404,Z1193,Z1193⟩,⟨Z2010,(R Z6338 u122 122),Z2010,Z2010⟩,⟨(R (R Z2755 u50 50) u53 53),Z7193,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z4560,Z478,Z478⟩,⟨(R u32 Z1432 32),Z5584,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2183 u122 122),Z6580,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2890,(R Z7367 u122 122),Z2890,Z2890⟩⟩,⟨⟨(R u70 Z715 70),Z5062,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u96 Z1608 96),Z5813,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u125 Z2338 125),(R (R Z6781 u4 4) u68 68),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨(R u125 (R u123 Z3249 123) 125),(R Z7536 u122 122),(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩,⟨⟨Z990,Z5239,Z990,Z990⟩,⟨(R Z1843 u4 4),Z6108,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2485 112),Z7039,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3495,Z7749,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3813,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u96 Z1235 96),Z5472,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2029,Z6402,Z2029,Z2029⟩,⟨Z2780,Z7231,Z2780,Z2780⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4770,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1498 89),Z5668,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u123 Z2223 123),Z6639,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3032 123),Z7425,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z765,Z5100,Z765,Z765⟩,⟨(R u96 Z1652 96),Z5862,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),(R (R Z6801 u4 4) u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z7593,Z3319,Z3319⟩⟩,⟨⟨(R Z1041 u68 68),Z5272,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1873,Z6146,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z7085,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3525,Z7783,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z320,Z3861,Z320,Z320⟩,⟨Z1325,Z5508,Z1325,Z1325⟩,⟨(R u112 Z2070 112),Z6456,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2815,Z7279,Z2815,Z2815⟩⟩,⟨⟨(R Z586 u4 4),Z4875,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u32 Z1532 32),Z5746,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),(R (R Z6739 u4 4) u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3077 u59 59),(R Z7458 u122 122),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z895,Z5145,Z895,Z895⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z5962 u4 4) u68 68),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z6823 u4 4) u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3384,Z7652,Z3384,Z3384⟩⟩,⟨⟨Z1102,Z5309,Z1102,Z1102⟩,⟨(R Z1948 u6 6),Z6208,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7114,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3618,(R Z7827 u122 122),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,Z5324,Z1128,Z1128⟩,⟨Z1956,Z6244,Z1956,Z1956⟩,⟨Z2668,Z7132,Z2668,Z2668⟩⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,⟨(R u89 Z1335 89),Z5543,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2083,Z6465,Z2083,Z2083⟩,⟨Z2823,Z7293,Z2823,Z2823⟩⟩,⟨⟨(R Z616 u68 68),Z4903,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1547 96),Z5758,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),(R (R Z6744 u4 4) u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 Z3134 125),Z7474,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z920,Z5160,Z920,Z920⟩,⟨Z1755,(R (R Z5974 u4 4) u68 68),Z1755,Z1755⟩,⟨(R u112 Z2431 112),(R (R Z6840 u4 4) u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,(R Z7657 u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1165,Z5374,Z1165,Z1165⟩,⟨Z1990,Z6312,Z1990,Z1990⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7159,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨(R Z378 u4 4),Z4172,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u89 Z1400 89),Z5569,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2153,Z6544,Z2153,Z2153⟩,⟨Z2865,Z7334,Z2865,Z2865⟩⟩,⟨⟨(R Z667 u73 73),Z5014,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1581 32),Z5793,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2318 u61 61),(R (R Z6767 u4 4) u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3181 u61 61),Z7506,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z968,Z5203,Z968,Z968⟩,⟨Z1801,(R (R Z6003 u4 4) u68 68),Z1801,Z1801⟩,⟨(R u112 Z2474 112),(R (R (R Z6860 u4 4) u68 68) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3447,Z7734,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3758,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1199,Z5416,Z1199,Z1199⟩,⟨Z2018,Z6356,Z2018,Z2018⟩,⟨Z2769,Z7205,Z2769,Z2769⟩⟩,⟨⟨Z499,Z4596,Z499,Z499⟩,⟨(R u96 Z1450 96),Z5608,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u122 122),Z6602,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2949 57),Z7402,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z737,Z5067,Z737,Z737⟩,⟨(R u32 Z1633 32),Z5832,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),(R (R Z6787 u4 4) u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,(R Z7549 u122 122),Z3264,Z3264⟩⟩,⟨⟨Z1016,Z5258,Z1016,Z1016⟩,⟨Z1850,Z6120,Z1850,Z1850⟩,⟨(R u113 Z2511 113),Z7049,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,(R Z7760 u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3825,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1244 96),Z5484,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),Z6416,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2785,Z7250,Z2785,Z2785⟩⟩,⟨⟨Z547,Z4784,Z547,Z547⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5702,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨Z2228,Z6660,Z2228,Z2228⟩,⟨(R u123 Z3044 123),(R Z7431 u122 122),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z775,Z5116,Z775,Z775⟩,⟨(R u96 Z1657 96),Z5869,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),(R (R Z6809 u4 4) u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,Z7608,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5288,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1906,Z6156,Z1906,Z1906⟩,⟨(R u113 Z2613 113),Z7090,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3564,Z7798,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1133 70),Z5334,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1962,Z6260,Z1962,Z1962⟩,⟨Z2672,Z7139,Z2672,Z2672⟩⟩,⟨⟨Z343,Z3877,Z343,Z343⟩,⟨(R u89 Z1341 89),Z5551,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u57 Z2095 57),Z6472,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2832,Z7311,Z2832,Z2832⟩⟩,⟨⟨Z622,Z4916,Z622,Z622⟩,⟨(R u96 Z1557 96),Z5765,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),(R (R Z6750 u4 4) u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u125 Z3146 125),(R Z7480 u122 122),(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩,⟨⟨Z927,Z5177,Z927,Z927⟩,⟨Z1763,(R (R Z5982 u4 4) u68 68),Z1763,Z1763⟩,⟨(R u112 Z2435 112),(R (R Z6844 u4 4) u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3417,(R Z7664 u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z5380,Z1181,Z1181⟩,⟨Z1996,Z6320,Z1996,Z1996⟩,⟨(R u125 (R u113 Z2725 113) 125),(R Z7167 u122 122),(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨(R Z404 u68 68),Z4276,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u123 Z1406 123),Z5574,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2164,Z6556,Z2164,Z2164⟩,⟨Z2870,Z7338,Z2870,Z2870⟩⟩,⟨⟨Z677,Z5055,Z677,Z677⟩,⟨(R u96 Z1601 96),Z5799,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u125 Z2329 125),(R (R Z6772 u4 4) u68 68),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u125 Z3193 125),Z7524,(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z979,Z5223,Z979,Z979⟩,⟨Z1814,(R (R Z6010 u4 4) u68 68),Z1814,Z1814⟩,⟨(R u112 Z2478 112),(R (R (R Z6866 u4 4) u68 68) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3455,(R Z7738 u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3762,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u32 Z1215 32),Z5427,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2022,Z6368,Z2022,Z2022⟩,⟨Z2773,Z7217,Z2773,Z2773⟩⟩,⟨⟨(R Z507 u73 73),Z4732,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1457 96),Z5624,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,Z6614,Z2204,Z2204⟩,⟨(R u57 Z2956 57),(R Z7408 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z741,Z5071,Z741,Z741⟩,⟨(R u96 Z1644 96),Z5837,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R (R Z6793 u4 4) u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7568,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1028,Z5262,Z1028,Z1028⟩,⟨Z1865,Z6132,Z1865,Z1865⟩,⟨(R u113 Z2549 113),Z7058,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3514,Z7771,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u70 Z297 70),Z3830,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5498,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2048 48),Z6424,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2796,Z7258,Z2796,Z2796⟩⟩,⟨⟨Z557,Z4816,Z557,Z557⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5712,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u123 Z2232 123),(R Z6680 u122 122),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7448,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5138,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5874 u4 4) u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),(R (R Z6813 u4 4) u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3328,Z7623,Z3328,Z3328⟩⟩,⟨⟨Z1077,Z5293,Z1077,Z1077⟩,⟨Z1922,Z6182,Z1922,Z1922⟩,⟨(R u113 Z2617 113),Z7099,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,(R Z7805 u122 122),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,Z5339,Z1139,Z1139⟩,⟨(R u70 Z1969 70),Z6280,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2676,Z7146,Z2676,Z2676⟩⟩,⟨⟨Z348,Z3881,Z348,Z348⟩,⟨(R (R Z1383 u25 25) u59 59),Z5559,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6481 u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2836,Z7315,Z2836,Z2836⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4929,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5776,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),(R (R Z6755 u4 4) u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7492,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R Z933 u81 81),Z5185,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z5994 u4 4) u68 68),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R (R Z6850 u4 4) u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3432,(R Z7670 u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3704,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1189,Z5389,Z1189,Z1189⟩,⟨Z2004,Z6328,Z2004,Z2004⟩,⟨Z2749,(R Z7185 u122 122),Z2749,Z2749⟩⟩,⟨⟨Z472,Z4512,Z472,Z472⟩,⟨(R u32 Z1426 32),Z5581,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2171,Z6572,Z2171,Z2171⟩,⟨Z2879,(R Z7359 u122 122),Z2879,Z2879⟩⟩,⟨⟨(R u70 Z702 70),Z5059,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u96 Z1605 96),Z5809,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,(R (R (R Z6776 u4 4) u68 68) u122 122),Z2334,Z2334⟩,⟨(R (R Z3234 u59 59) u61 61),Z7533,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨(R Z986 u81 81),Z5228,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1819,(R (R (R Z6018 u4 4) u68 68) u122 122),Z1819,Z1819⟩,⟨(R u112 Z2482 112),(R (R Z6874 u4 4) u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3465,Z7744,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3799,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u32 Z1221 32),Z5459,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2026,Z6386,Z2026,Z2026⟩,⟨Z2777,(R Z7224 u122 122),Z2777,Z2777⟩⟩,⟨⟨Z518,Z4757,Z518,Z518⟩,⟨(R (R Z1488 u25 25) u61 61),Z5651,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨Z2217,Z6632,Z2217,Z2217⟩,⟨Z2965,Z7419,Z2965,Z2965⟩⟩,⟨⟨Z749,Z5091,Z749,Z749⟩,⟨(R u96 Z1649 96),Z5857,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),(R (R Z6798 u4 4) u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7588,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1038 u68 68),Z5266,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1869 u68 68),Z6140,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2555 113),Z7077,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3521,Z7777,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z308,Z3858,Z308,Z308⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5504,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),Z6436,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7272,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z561 u73 73),Z4854,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1522 32),Z5743,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),(R (R Z6735 u4 4) u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3066,Z7455,Z3066,Z3066⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5142,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1730,(R Z5942 u122 122),Z1730,Z1730⟩,⟨(R u48 Z2407 48),(R (R Z6820 u4 4) u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,Z7646,Z3337,Z3337⟩⟩,⟨⟨(R Z1094 u81 81),Z5304,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1929,Z6194,Z1929,Z1929⟩,⟨Z2647,Z7110,Z2647,Z2647⟩,⟨Z3615,Z7818,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3661,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1148,Z5360,Z1148,Z1148⟩,⟨Z1978,Z6300,Z1978,Z1978⟩,⟨(R u113 Z2708 113),Z7152,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z352,Z4012,Z352,Z352⟩,⟨(R u123 Z1395 123),Z5563,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2144,Z6536,Z2144,Z2144⟩,⟨Z2840,Z7322,Z2840,Z2840⟩⟩,⟨⟨Z660,Z4971,Z660,Z660⟩,⟨(R u32 Z1576 32),Z5786,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2304,(R (R Z6759 u4 4) u68 68),Z2304,Z2304⟩,⟨Z3158,Z7496,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5192,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1797,(R (R Z5999 u4 4) u68 68),Z1797,Z1797⟩,⟨(R u48 Z2468 48),(R (R Z6856 u4 4) u68 68),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3439,Z7678,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3719,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1195,Z5405,Z1195,Z1195⟩,⟨Z2013,(R Z6340 u122 122),Z2013,Z2013⟩,⟨(R (R Z2757 u50 50) u53 53),Z7195,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z483 u9 9),Z4564,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1440 96),Z5585,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2184,Z6584,Z2184,Z2184⟩,⟨Z2891,Z7379,Z2891,Z2891⟩⟩,⟨⟨Z720,Z5063,Z720,Z720⟩,⟨(R u32 Z1627 32),Z5814,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2339,(R (R Z6783 u4 4) u68 68),Z2339,Z2339⟩,⟨(R u125 (R u123 Z3250 123) 125),Z7539,(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩,⟨⟨Z991,Z5242,Z991,Z991⟩,⟨(R Z1844 u4 4),Z6110,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2487 112),Z7041,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3496,Z7750,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3820,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u96 Z1236 96),Z5473,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2032 48),Z6404,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2781,Z7232,Z2781,Z2781⟩⟩,⟨⟨Z543,Z4773,Z543,Z543⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5669,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨Z2224,Z6640,Z2224,Z2224⟩,⟨(R u123 Z3034 123),Z7427,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z771,Z5101,Z771,Z771⟩,⟨(R u96 Z1653 96),Z5864,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),(R (R Z6802 u4 4) u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,(R Z7594 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z1042,Z5276,Z1042,Z1042⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6148,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7086,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3528,Z7787,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3863,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1327,Z5513,Z1327,Z1327⟩,⟨(R u112 Z2071 112),Z6458,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2817,(R Z7280 u122 122),Z2817,Z2817⟩⟩,⟨⟨Z588,Z4878,Z588,Z588⟩,⟨(R u32 Z1533 32),Z5749,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),(R (R Z6740 u4 4) u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,Z7468,Z3078,Z3078⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5146,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z5964 u4 4) u68 68),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R (R Z6824 u4 4) u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3385,Z7653,Z3385,Z3385⟩⟩,⟨⟨Z1113,Z5311,Z1113,Z1113⟩,⟨(R Z1950 u6 6),Z6216,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2661,(R Z7115 u122 122),Z2661,Z2661⟩,⟨Z3619,(R Z7834 u122 122),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u70 Z1129 70),Z5325,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u70 Z1957 70),Z6246,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2669,Z7133,Z2669,Z2669⟩⟩,⟨⟨Z333,Z3874,Z333,Z333⟩,⟨(R u89 Z1336 89),Z5547,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2084,Z6466,Z2084,Z2084⟩,⟨Z2827,Z7307,Z2827,Z2827⟩⟩,⟨⟨(R Z617 u68 68),Z4904,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1548 96),Z5759,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z6745 u4 4) u68 68) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 Z3135 125),Z7475,(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z922,Z5164,Z922,Z922⟩,⟨Z1760,(R (R Z5976 u4 4) u68 68),Z1760,Z1760⟩,⟨(R u112 Z2432 112),(R (R Z6841 u4 4) u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,Z7660,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,Z5376,Z1167,Z1167⟩,⟨Z1992,Z6314,Z1992,Z1992⟩,⟨(R u113 Z2719 113),(R Z7160 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z4212,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5570,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2156,Z6547,Z2156,Z2156⟩,⟨Z2866,Z7335,Z2866,Z2866⟩⟩,⟨⟨(R Z669 u73 73),Z5028,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1582 32),Z5794,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,(R (R Z6769 u4 4) u68 68),Z2326,Z2326⟩,⟨(R Z3182 u61 61),Z7508,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z970,Z5211,Z970,Z970⟩,⟨Z1809,(R (R Z6004 u4 4) u68 68),Z1809,Z1809⟩,⟨(R u112 Z2475 112),(R (R Z6863 u4 4) u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3449,Z7735,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3759,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,Z5417,Z1200,Z1200⟩,⟨Z2019,Z6362,Z2019,Z2019⟩,⟨Z2770,Z7208,Z2770,Z2770⟩⟩,⟨⟨Z501,Z4620,Z501,Z501⟩,⟨(R u96 Z1451 96),Z5616,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z6604,Z2189,Z2189⟩,⟨(R u57 Z2950 57),Z7404,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z738,Z5068,Z738,Z738⟩,⟨(R u32 Z1636 32),Z5833,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),(R (R Z6788 u4 4) u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7554 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1017,Z5259,Z1017,Z1017⟩,⟨Z1852,Z6122,Z1852,Z1852⟩,⟨(R u113 Z2513 113),(R Z7050 u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,(R Z7763 u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 Z294 70),Z3827,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u96 Z1245 96),Z5486,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),Z6418,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2786,Z7251,Z2786,Z2786⟩⟩,⟨⟨Z548,Z4789,Z548,Z548⟩,⟨(R u125 Z1508 125),Z5704,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u123 Z2229 123),(R Z6662 u122 122),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u123 Z3045 123),Z7444,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z777,Z5127,Z777,Z777⟩,⟨(R u96 Z1658 96),Z5870,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),(R (R Z6810 u4 4) u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3325,(R Z7609 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5289,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1918,(R Z6158 u122 122),Z1918,Z1918⟩,⟨(R u113 Z2614 113),Z7091,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3566,Z7799,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,Z5336,Z1134,Z1134⟩,⟨(R u70 Z1963 70),Z6264,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2673,Z7140,Z2673,Z2673⟩⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,⟨(R Z1359 u122 122),Z5555,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6476,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2833,Z7312,Z2833,Z2833⟩⟩,⟨⟨Z628,Z4920,Z628,Z628⟩,⟨(R u96 Z1558 96),Z5767,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),(R (R Z6751 u4 4) u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u125 Z3147 125),(R Z7483 u122 122),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R Z930 u81 81),Z5178,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1765,(R (R Z5984 u4 4) u68 68),Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R (R (R Z6845 u4 4) u68 68) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3420,Z7667,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1184,Z5381,Z1184,Z1184⟩,⟨Z1997,Z6321,Z1997,Z1997⟩,⟨(R u113 Z2726 113),Z7175,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z4344,Z459,Z459⟩,⟨(R u32 Z1419 32),Z5576,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2166,(R Z6558 u122 122),Z2166,Z2166⟩,⟨Z2872,Z7339,Z2872,Z2872⟩⟩,⟨⟨(R Z692 u6 6),Z5056,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1602 96),Z5800,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u125 Z2331 125),(R (R Z6773 u4 4) u68 68),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨(R Z3210 u122 122),(R Z7528 u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R Z983 u81 81),Z5224,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1815,(R (R Z6012 u4 4) u68 68),Z1815,Z1815⟩,⟨(R u112 Z2479 112),(R (R Z6869 u4 4) u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,Z7741,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3763,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u32 Z1216 32),Z5429,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2023,Z6372,Z2023,Z2023⟩,⟨Z2774,Z7218,Z2774,Z2774⟩⟩,⟨⟨(R Z509 u73 73),Z4750,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1458 96),Z5647,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2211,Z6616,Z2211,Z2211⟩,⟨Z2958,Z7413,Z2958,Z2958⟩⟩,⟨⟨Z742,Z5072,Z742,Z742⟩,⟨(R u96 Z1645 96),Z5848,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R (R Z6794 u4 4) u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7569,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1030,Z5263,Z1030,Z1030⟩,⟨(R Z1866 u68 68),Z6134,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2551 113),Z7068,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3515,Z7772,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u70 Z298 70),Z3831,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5499,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),Z6428,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2797,Z7259,Z2797,Z2797⟩⟩,⟨⟨Z558,Z4820,Z558,Z558⟩,⟨(R u125 Z1512 125),Z5720,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u123 Z2235 123),(R Z6692 u122 122),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7449,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5139,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5875 u4 4) u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z6814 u4 4) u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,Z7643,Z3331,Z3331⟩⟩,⟨⟨(R Z1090 u81 81),Z5297,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1923,Z6184,Z1923,Z1923⟩,⟨Z2628,Z7102,Z2628,Z2628⟩,⟨Z3594,Z7808,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1140 70),Z5342,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1970 70),(R Z6282 u122 122),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2677,Z7147,Z2677,Z2677⟩⟩,⟨⟨Z349,Z3884,Z349,Z349⟩,⟨(R (R Z1386 u25 25) u59 59),Z5560,(R (R Z1386 u25 25) u59 59),(R (R Z1386 u25 25) u59 59)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6483 u122 122),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2837,Z7316,Z2837,Z2837⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4932,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5783,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),(R (R Z6756 u4 4) u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u125 (R Z3154 u121 121) 125),Z7493,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R Z934 u81 81),Z5186,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z5996 u4 4) u68 68),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R (R Z6851 u4 4) u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3433,Z7673,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3706,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1190,Z5393,Z1190,Z1190⟩,⟨Z2007,Z6334,Z2007,Z2007⟩,⟨Z2750,Z7189,Z2750,Z2750⟩⟩,⟨⟨Z475,Z4528,Z475,Z475⟩,⟨(R u32 Z1430 32),Z5582,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2177,Z6576,Z2177,Z2177⟩,⟨Z2882,Z7363,Z2882,Z2882⟩⟩,⟨⟨(R u70 Z705 70),Z5060,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1606 96),Z5811,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u125 Z2335 125),(R (R Z6779 u4 4) u68 68),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨(R Z3236 u59 59),Z7534,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R Z988 u81 81),Z5229,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1820,(R (R (R Z6020 u4 4) u68 68) u122 122),Z1820,Z1820⟩,⟨(R u112 Z2483 112),(R (R (R Z6875 u4 4) u68 68) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3488,(R Z7745 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3800,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u96 Z1229 96),Z5464,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2027,Z6388,Z2027,Z2027⟩,⟨Z2778,Z7228,Z2778,Z2778⟩⟩,⟨⟨Z519,Z4763,Z519,Z519⟩,⟨(R (R Z1489 u25 25) u61 61),Z5652,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u123 Z2218 123),Z6636,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 Z3030 123),(R Z7420 u122 122),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z761,Z5097,Z761,Z761⟩,⟨(R u96 Z1650 96),Z5859,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),(R (R Z6799 u4 4) u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z7590,Z3317,Z3317⟩⟩,⟨⟨(R Z1039 u68 68),Z5267,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1870 u68 68),Z6142,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2558 113),Z7082,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3522,Z7778,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z309,Z3859,Z309,Z309⟩,⟨Z1307,Z5505,Z1307,Z1307⟩,⟨(R u112 Z2065 112),(R Z6440 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7274,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z562 u73 73),Z4860,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1523 32),Z5744,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),(R (R Z6736 u4 4) u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3068,Z7456,Z3068,Z3068⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5143,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z5958 u4 4) u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R (R Z6821 u4 4) u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,Z7648,Z3339,Z3339⟩⟩,⟨⟨Z1095,Z5305,Z1095,Z1095⟩,⟨Z1930,Z6196,Z1930,Z1930⟩,⟨Z2648,Z7111,Z2648,Z2648⟩,⟨Z3616,Z7819,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3663,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1160,Z5362,Z1160,Z1160⟩,⟨Z1980,Z6302,Z1980,Z1980⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7153,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,⟨(R u89 Z1397 89),Z5564,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2145,Z6538,Z2145,Z2145⟩,⟨Z2841,Z7324,Z2841,Z2841⟩⟩,⟨⟨Z664,Z4981,Z664,Z664⟩,⟨(R u32 Z1578 32),Z5787,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2308,(R (R Z6760 u4 4) u68 68),Z2308,Z2308⟩,⟨Z3175,Z7502,Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5193,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1798,(R (R Z6000 u4 4) u68 68),Z1798,Z1798⟩,⟨(R u48 Z2471 48),(R (R Z6857 u4 4) u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3443,(R Z7679 u122 122),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3721,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1196,Z5412,Z1196,Z1196⟩,⟨Z2014,Z6350,Z2014,Z2014⟩,⟨Z2763,Z7196,Z2763,Z2763⟩⟩,⟨⟨(R Z484 u9 9),Z4568,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1444 96),Z5586,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u122 122),Z6586,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2892,Z7384,Z2892,Z2892⟩⟩,⟨⟨Z724,Z5064,Z724,Z724⟩,⟨(R u32 Z1628 32),Z5815,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u125 Z2340 125),(R (R Z6784 u4 4) u68 68),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨(R u125 Z3251 125),(R Z7543 u122 122),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z993,Z5247,Z993,Z993⟩,⟨Z1845,Z6112,Z1845,Z1845⟩,⟨(R u113 Z2506 113),Z7043,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z7755,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3821,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u96 Z1238 96),Z5476,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2035 48),Z6410,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2782,Z7234,Z2782,Z2782⟩⟩,⟨⟨Z544,Z4774,Z544,Z544⟩,⟨(R u125 Z1501 125),Z5671,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R u123 Z2225 123),(R Z6642 u122 122),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 Z3035 123),Z7428,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z772,Z5104,Z772,Z772⟩,⟨(R u96 Z1654 96),Z5865,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6803 u4 4) u68 68) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z7600,Z3321,Z3321⟩⟩,⟨⟨Z1044,Z5280,Z1044,Z1044⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6150,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2604 113),Z7087,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,(R Z7788 u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3864,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1329 u25 25),Z5516,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2073 112),Z6460,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2820,Z7283,Z2820,Z2820⟩⟩,⟨⟨(R Z590 u4 4),Z4879,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1534 32),Z5752,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),(R (R Z6741 u4 4) u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u123 Z3086 123),Z7469,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5147,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1749,(R (R Z5966 u4 4) u68 68),Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R (R Z6825 u4 4) u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3388,Z7654,Z3388,Z3388⟩⟩,⟨⟨(R Z1119 u6 6),Z5312,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1951,Z6220,Z1951,Z1951⟩,⟨Z2664,Z7129,Z2664,Z2664⟩,⟨Z3620,(R Z7837 u122 122),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1130,Z5330,Z1130,Z1130⟩,⟨(R u70 Z1959 70),Z6248,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2670,(R Z7134 u122 122),Z2670,Z2670⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨(R u89 Z1338 89),Z5548,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u57 Z2086 57),Z6467,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2829,Z7308,Z2829,Z2829⟩⟩,⟨⟨Z618,Z4910,Z618,Z618⟩,⟨(R u96 Z1549 96),Z5760,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),(R (R Z6748 u4 4) u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u125 Z3141 125),(R Z7476 u122 122),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z923,Z5167,Z923,Z923⟩,⟨Z1761,(R (R Z5978 u4 4) u68 68),Z1761,Z1761⟩,⟨(R u112 Z2433 112),(R (R Z6842 u4 4) u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,Z7661,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1178,Z5378,Z1178,Z1178⟩,⟨Z1993,Z6316,Z1993,Z1993⟩,⟨(R u113 Z2720 113),Z7163,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 Z382 70),Z4216,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5571,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2159,Z6548,Z2159,Z2159⟩,⟨Z2867,Z7336,Z2867,Z2867⟩⟩,⟨⟨(R Z670 u73 73),Z5050,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1599 96),Z5797,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u125 Z2327 125),(R (R Z6770 u4 4) u68 68),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3184,(R Z7509 u122 122),Z3184,Z3184⟩⟩,⟨⟨Z971,Z5217,Z971,Z971⟩,⟨Z1812,(R (R Z6006 u4 4) u68 68),Z1812,Z1812⟩,⟨(R u112 Z2476 112),(R (R Z6864 u4 4) u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3452,Z7736,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3760,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u32 Z1206 32),Z5422,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2020,Z6364,Z2020,Z2020⟩,⟨Z2771,(R Z7212 u122 122),Z2771,Z2771⟩⟩,⟨⟨Z504,Z4720,Z504,Z504⟩,⟨(R u96 Z1452 96),Z5618,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,Z6608,Z2191,Z2191⟩,⟨(R u57 Z2952 57),Z7406,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,Z5069,Z739,Z739⟩,⟨(R u32 Z1642 32),Z5834,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R (R Z6789 u4 4) u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7558 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1019,Z5260,Z1019,Z1019⟩,⟨Z1856,Z6124,Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z7053,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z7769,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u70 Z295 70),Z3828,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u96 Z1247 96),Z5487,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z6420,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2787,Z7253,Z2787,Z2787⟩⟩,⟨⟨Z555,Z4812,Z555,Z555⟩,⟨(R u89 Z1509 89),Z5706,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2230,(R Z6664 u122 122),Z2230,Z2230⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7446,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5133,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5871,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2390 112),(R (R Z6811 u4 4) u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,(R Z7615 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5290,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1919,(R Z6160 u122 122),Z1919,Z1919⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z7092 u122 122),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3572,Z7803,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3649,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u70 Z1137 70),Z5337,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1966 70),Z6272,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2674,(R Z7142 u122 122),Z2674,Z2674⟩⟩,⟨⟨Z345,Z3879,Z345,Z345⟩,⟨Z1360,Z5556,Z1360,Z1360⟩,⟨Z2110,Z6478,Z2110,Z2110⟩,⟨Z2834,Z7313,Z2834,Z2834⟩⟩,⟨⟨Z634,Z4923,Z634,Z634⟩,⟨(R u96 Z1559 96),Z5773,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R (R Z6752 u4 4) u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u125 Z3151 125),Z7489,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R Z931 u81 81),Z5183,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1770,(R (R Z5990 u4 4) u68 68),Z1770,Z1770⟩,⟨(R u48 Z2456 48),(R (R Z6848 u4 4) u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3424,Z7668,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,Z5386,Z1186,Z1186⟩,⟨Z2001,Z6322,Z2001,Z2001⟩,⟨Z2734,Z7176,Z2734,Z2734⟩⟩,⟨⟨Z470,Z4392,Z470,Z470⟩,⟨(R u32 Z1420 32),Z5578,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,(R Z6560 u122 122),Z2167,Z2167⟩,⟨Z2873,(R Z7340 u122 122),Z2873,Z2873⟩⟩,⟨⟨(R Z695 u6 6),Z5057,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1603 96),Z5801,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,(R (R Z6774 u4 4) u68 68),Z2332,Z2332⟩,⟨Z3211,Z7531,Z3211,Z3211⟩⟩,⟨⟨(R Z984 u81 81),Z5225,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1817,(R (R Z6014 u4 4) u68 68),Z1817,Z1817⟩,⟨(R u112 Z2480 112),(R (R Z6870 u4 4) u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3460,Z7742,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3764,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u32 Z1218 32),Z5430,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2024,Z6380,Z2024,Z2024⟩,⟨Z2775,Z7220,Z2775,Z2775⟩⟩,⟨⟨(R Z510 u73 73),Z4751,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1466,Z5648,Z1466,Z1466⟩,⟨(R Z2212 u59 59),(R Z6618 u122 122),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z2959,Z7414,Z2959,Z2959⟩⟩,⟨⟨Z743,Z5077,Z743,Z743⟩,⟨(R u96 Z1646 96),Z5849,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R (R Z6796 u4 4) u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7570,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1036 u68 68),Z5264,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1867 u68 68),Z6136,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2552 113),Z7072,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3517,(R Z7773 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u70 Z299 70),Z3832,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5501,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),Z6432,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,Z7266,Z2807,Z2807⟩⟩,⟨⟨(R Z559 u73 73),Z4821,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1520 32),Z5727,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2237,(R (R Z6731 u4 4) u68 68),Z2237,Z2237⟩,⟨(R u123 (R Z3051 u121 121) 123),(R Z7450 u122 122),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5140,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z5883,Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R (R (R Z6815 u4 4) u68 68) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,Z7644,Z3333,Z3333⟩⟩,⟨⟨(R Z1091 u81 81),Z5298,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1924,Z6186,Z1924,Z1924⟩,⟨Z2645,Z7108,Z2645,Z2645⟩,⟨Z3613,(R Z7809 u122 122),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3658,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1141 70),Z5353,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1971,(R Z6284 u122 122),Z1971,Z1971⟩,⟨Z2679,Z7148,Z2679,Z2679⟩⟩,⟨⟨Z350,Z3885,Z350,Z350⟩,⟨(R u89 Z1388 89),Z5561,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6484 u122 122),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2838,(R Z7317 u122 122),Z2838,Z2838⟩⟩,⟨⟨Z647,Z4936,Z647,Z647⟩,⟨(R u32 Z1574 32),Z5784,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2292,(R (R Z6757 u4 4) u68 68),Z2292,Z2292⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7494,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z936,Z5189,Z936,Z936⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z5997 u4 4) u68 68),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),(R (R Z6852 u4 4) u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3434,Z7674,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3708,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1191,Z5394,Z1191,Z1191⟩,⟨Z2009,Z6336,Z2009,Z2009⟩,⟨Z2754,Z7190,Z2754,Z2754⟩⟩,⟨⟨Z477,Z4536,Z477,Z477⟩,⟨(R u32 Z1431 32),Z5583,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2180,Z6578,Z2180,Z2180⟩,⟨Z2888,Z7364,Z2888,Z2888⟩⟩,⟨⟨(R u70 Z706 70),Z5061,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1607 96),Z5812,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u125 Z2337 125),(R (R Z6780 u4 4) u68 68),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨(R u125 (R u123 Z3248 123) 125),Z7535,(R u125 (R u123 Z3248 123) 125),(R u125 (R u123 Z3248 123) 125)⟩⟩,⟨⟨Z989,Z5230,Z989,Z989⟩,⟨Z1821,Z6102,Z1821,Z1821⟩,⟨(R u112 Z2484 112),(R (R (R Z6878 u4 4) u68 68) u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3491,Z7748,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3810,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u96 Z1232 96),Z5470,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2028,(R Z6392 u122 122),Z2028,Z2028⟩,⟨Z2779,Z7229,Z2779,Z2779⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4767,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1497 89),Z5658,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2219,Z6638,Z2219,Z2219⟩,⟨(R u123 Z3031 123),Z7424,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z763,Z5098,Z763,Z763⟩,⟨(R u96 Z1651 96),Z5861,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),(R (R Z6800 u4 4) u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z7592,Z3318,Z3318⟩⟩,⟨⟨(R Z1040 u68 68),Z5269,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1871,Z6144,Z1871,Z1871⟩,⟨(R Z2574 u122 122),Z7083,(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3524,Z7782,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z310,Z3860,Z310,Z310⟩,⟨Z1324,Z5507,Z1324,Z1324⟩,⟨(R u112 Z2067 112),Z6454,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7278,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z564 u73 73),Z4865,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1531 32),Z5745,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),(R (R Z6738 u4 4) u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3075 u59 59),Z7457,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z883,Z5144,Z883,Z883⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z5960 u4 4) u68 68),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R Z6822 u4 4) u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,(R Z7649 u122 122),Z3341,Z3341⟩⟩,⟨⟨Z1100,Z5306,Z1100,Z1100⟩,⟨(R Z1946 u6 6),Z6198,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7112,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3617,Z7823,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,Z5368,Z1161,Z1161⟩,⟨Z1988,Z6304,Z1988,Z1988⟩,⟨(R u113 Z2713 113),Z7154,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u6 6),Z4148,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u89 Z1398 89),Z5565,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2146,Z6540,Z2146,Z2146⟩,⟨Z2856,Z7327,Z2856,Z2856⟩⟩,⟨⟨(R Z665 u73 73),Z5001,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1579 32),Z5788,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2310,(R (R (R Z6761 u4 4) u68 68) u122 122),Z2310,Z2310⟩,⟨Z3176,Z7503,Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5194,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1799,(R (R Z6001 u4 4) u68 68),Z1799,Z1799⟩,⟨(R u112 Z2472 112),(R (R Z6858 u4 4) u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3445,(R Z7682 u122 122),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1197,Z5413,Z1197,Z1197⟩,⟨Z2015,Z6352,Z2015,Z2015⟩,⟨Z2764,Z7198,Z2764,Z2764⟩⟩,⟨⟨Z497,Z4576,Z497,Z497⟩,⟨(R u96 Z1445 96),Z5597,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2186 u122 122),Z6588,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7398,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z735,Z5065,Z735,Z735⟩,⟨(R u32 Z1629 32),Z5816,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u125 Z2341 125),(R (R Z6785 u4 4) u68 68),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨(R u125 Z3252 125),Z7547,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨(R Z1014 u4 4),Z5253,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1846,Z6114,Z1846,Z1846⟩,⟨(R u113 Z2507 113),Z7046,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,(R Z7756 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3823,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R u96 Z1241 96),Z5478,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z6412,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2783,(R Z7235 u122 122),Z2783,Z2783⟩⟩,⟨⟨Z545,Z4779,Z545,Z545⟩,⟨(R u125 Z1502 125),Z5679,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2226,(R Z6644 u122 122),Z2226,Z2226⟩,⟨(R u123 Z3042 123),Z7429,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z773,Z5107,Z773,Z773⟩,⟨(R u96 Z1655 96),Z5867,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),(R (R Z6806 u4 4) u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,Z7605,Z3322,Z3322⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5284,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6152,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2605 113),Z7088,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3533,(R Z7791 u122 122),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3866,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1330 u25 25),Z5524,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2074 112),Z6462,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2821,(R Z7284 u122 122),Z2821,Z2821⟩⟩,⟨⟨(R Z591 u4 4),Z4900,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1535 32),Z5753,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),(R (R Z6742 u4 4) u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u123 Z3087 123),Z7470,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5152,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1750,(R (R Z5970 u4 4) u68 68),Z1750,Z1750⟩,⟨(R u112 Z2429 112),(R (R (R Z6826 u4 4) u68 68) u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3392,Z7655,Z3392,Z3392⟩⟩,⟨⟨(R Z1121 u6 6),Z5313,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u70 Z1954 70),(R Z6224 u122 122),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2665,Z7130,Z2665,Z2665⟩,⟨Z3632,(R Z7843 u122 122),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33942 ok33942)
