import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s26776 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 1116979577060089886) (lf 2113602) (lf 2113602)) (node (lf 67624193450011) (lf 8043681221830785957916) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 9150548933142830039098) (lf 14564368537) (lf 14564368537)) (node (lf 69827243728991) (lf 1126027460996972648) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1253401) (lf 1135020364117164099) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 7822320294045380313118) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 9372063002007264231514) (lf 17114587355) (lf 17114587355)) (node (lf 3195163) (lf 945847186716393510) (lf 3195163) (lf 3195163))) (node (node (lf 12282306727) (lf 9371765723749927010320) (lf 12282306727) (lf 12282306727)) (node (lf 7315497029) (lf 9298086847040151207976) (lf 7315497029) (lf 7315497029)) (node (lf 1639378441399271468) (lf 1157555956185153558) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3440973)) (node (node (lf 16174686381) (lf 9371927857734559154200) (lf 16174686381) (lf 16174686381)) (node (lf 14363033811) (lf 9298113871936450363438) (lf 14363033811) (lf 14363033811)) (node (lf 1684412239320891446) (lf 97867339956274) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3342711))) (node (node (node (lf 43433863667727) (lf 981879282807103532) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 9298122869240100470812) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825607806998102042) (lf 9298086864632337252424) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445881521099733975230) (lf 127550328700936) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119857371906203) (lf 7526956208386795044880) (lf 119857371906203) (lf 119857371906203)) (node (lf 614467) (lf 9298113863140357341214) (lf 614467) (lf 614467)) (node (lf 1827025) (lf 141300532297736) (lf 1827025) (lf 1827025)) (node (lf 3309861) (lf 1044943972181000260) (lf 3309861) (lf 3309861))) (node (node (lf 19998818348) (lf 9298140877041540218896) (lf 19998818348) (lf 19998818348)) (node (lf 100949364644900102929465414) (lf 6862972516317008347180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648386740367253550) (lf 945844442769276954) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3473749)) (node (node (lf 64324987412517) (lf 9371657643955939688476) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 8043618184630142189620) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 115459526115396) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3416479))) (node (node (node (lf 82209907429036952849072136) (lf 1144009971319988270) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091037) (lf 8043537107742221467678) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029609626) (lf 9298086866831360507980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 9076707889463073259534) (lf 3252619) (lf 3252619))) (node (node (lf 86441664234464075638292494) (lf 9150287701274697891856) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14430101703) (lf 7379481348182792060968) (lf 14430101703) (lf 14430101703)) (node (lf 1908935) (lf 141296773922830) (lf 1908935) (lf 1908935)) (node (lf 3457327) (lf 1098993765584617540) (lf 3457327) (lf 3457327))) (node (node (lf 4228243495) (lf 7822131139562495524888) (lf 4228243495) (lf 4228243495)) (node (lf 122609439662223) (lf 9372026947921477763116) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991998988336) (lf 141299189956644) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3490145)) (node (node (lf 93696104730989123407757334) (lf 6862972507520915324956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609976631495) (lf 8855364996966898057270) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936701104218) (lf 909835987185123398) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 783705504496336912))) (node (node (node (lf 1237015) (lf 1144016568389754938) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 6863008537417445982238) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 8855401042256591503444) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 8560235088593331830806) (lf 3211535) (lf 3211535))) (node (node (lf 270353) (lf 9150341744470226436112) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 7379535391378320605224) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145129) (lf 1157555955648282638) (lf 16175145129) (lf 16175145129)) (node (lf 3547567) (lf 8781596046065551425610) (lf 3547567) (lf 3547567))) (node (node (lf 3288719405) (lf 9150422813661565763608) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 9297996778346138517550) (lf 7583965201) (lf 7583965201)) (node (lf 1675405039931916340) (lf 891803996489564198) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3285391)) (node (node (lf 3825541145) (lf 8855256896282189807644) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 9372080996614564446262) (lf 5973401685) (lf 5973401685)) (node (lf 68727731888189) (lf 1157554860163170378) (lf 68727731888189) (lf 68727731888189)) (lf 783712101566103580)))) (node (node (node (node (lf 40134926082057) (lf 783718698635870248) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001394393267) (lf 8043699236229295472668) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978131) (lf 9298140900131284402234) (lf 67626206978131) (lf 67626206978131)) (node (lf 69826975227999) (lf 1126029660020228204) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 972878685320454294) (lf 1144030862041055299) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548465) (lf 9150485867354883948574) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 9372081032898448162936) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 1107976775717650470) (lf 3375389) (lf 3375389))) (node (node (lf 22542605918217) (lf 7600959357463881646096) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960239378634) (lf 9298113868637915480104) (lf 120960239378634) (lf 120960239378634)) (node (lf 139104127393965) (lf 1125988427595989014) (lf 139104127393965) (lf 139104127393965)) (lf 3408207)) (node (node (lf 1466419) (lf 6346391615862070296604) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 9298122879135705120814) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672183) (lf 1157552659529269298) (lf 140204444672183) (lf 140204444672183)) (lf 3449251))) (node (node (node (lf 113810124972175) (lf 1144008871808360492) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107765) (lf 9298140883638609985564) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 9298113886230101524552) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056895) (lf 1071934784022020110) (lf 1056895) (lf 1056895))) (node (node (lf 4093878299) (lf 9297843639466133225488) (lf 4093878299) (lf 4093878299)) (node (lf 1459212463588810818) (lf 9371909846634584522782) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1810641) (lf 141302814277640) (lf 1810641) (lf 1810641)) (node (lf 3260711) (lf 1107994367903711300) (lf 3260711) (lf 3260711))) (node (node (lf 401453) (lf 9372080975723843518480) (lf 401453) (lf 401453)) (node (lf 100949364644900102929432590) (lf 8043618180232095678508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 1062938033081122842) (lf 16175194319) (lf 16175194319)) (lf 3424599)) (node (node (lf 1499191) (lf 7379454319987958022172) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 7600896327959819272246) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554777) (lf 141302814277700) (lf 136905775554777) (lf 136905775554777)) (lf 3539325))) (node (node (node (lf 936845490254913678) (lf 1116992771199623222) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228309039) (lf 6420241643651337650206) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 8855392031758801862734) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 801723201607843862) (lf 3326211) (lf 3326211))) (node (node (lf 87421577519247) (lf 6346391609265000529936) (lf 87421577519247) (lf 87421577519247)) (node (lf 40136939708425) (lf 8043564134837543878696) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958055) (lf 88520216051726) (lf 1958055) (lf 1958055)) (node (lf 3277107) (lf 1108013059601662020) (lf 3277107) (lf 3277107))) (node (node (lf 61026049777679) (lf 8855193843688383250456) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 7600878309163263246382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 111061479538724) (lf 132507192107217) (lf 132507192107217)) (lf 3228003)) (node (node (lf 135801968418967) (lf 7895990175650529263644) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 9298113876334496874550) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 1044943976006484038) (lf 140204578660539) (lf 140204578660539)) (lf 927820693310562320))) (node (node (node (lf 47832447049751) (lf 1080973869248479299) (lf 47832447049751) (lf 47832447049751)) (node (lf 516153) (lf 8043600158137004769310) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 9372026969911710318676) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 909811792090791962) (lf 3440913) (lf 3440913))) (node (node (lf 1319057) (lf 7527046280379342618640) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 8855274917277769089064) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 1157562552718147598) (lf 136905372803273) (lf 136905372803273)) (lf 3293511)) (node (node (lf 3288703017) (lf 7822320290746845429784) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 8855337970971087274030) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 945847192018108454) (lf 139104664330421) (lf 139104664330421)) (lf 3408241)) (node (node (lf 12416639145) (lf 7527109337371195686940) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 9371846811632964010042) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 1157560357721391178) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1080949679992627228)))) (node (node (node (node (lf 5167751185) (lf 1116985074618228776) (lf 5167751185) (lf 5167751185)) (node (lf 138001260109979) (lf 8855364982673246896156) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626341195803) (lf 9372026955618059157562) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711701987074490430) (lf 1126030759531855982) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50031738724379) (lf 1144034160575987779) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 7896134291938117009438) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 134151224172660) (lf 778329) (lf 778329)) (node (lf 3359007) (lf 9076707902657212792870) (lf 3359007) (lf 3359007))) (node (node (lf 89464347826477860678582280) (lf 8855337954478412857360) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129757137731789) (lf 9298122875837170237480) (lf 129757137731789) (lf 129757137731789)) (node (lf 138554371571884) (lf 1157516374034399258) (lf 138554371571884) (lf 138554371571884)) (lf 3195219)) (node (node (lf 168229171806259) (lf 7526983236581629083676) (lf 168229171806259) (lf 168229171806259)) (node (lf 12544308438262711230546) (lf 9298140893534214635566) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 17114783959) (lf 1125997774183022642) (lf 17114783959) (lf 17114783959)) (lf 3187075))) (node (node (node (lf 113260302041231) (lf 918829986596020270) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685107381) (lf 9372080982320913285148) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 9298122893429356281928) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 891790796243107854) (lf 2105599) (lf 2105599))) (node (node (lf 1302559) (lf 6420169578360718196752) (lf 1302559) (lf 1302559)) (node (lf 12027664488512367419458) (lf 9371927861033094037534) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105561) (lf 141303619682312) (lf 2105561) (lf 2105561)) (node (lf 3522857) (lf 1062960569982206020) (lf 3522857) (lf 3522857))) (node (node (lf 7315234853) (lf 6862891440528599253016) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300559) (lf 7600977387255553949740) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191861423) (lf 1098966830100152346) (lf 132507191861423) (lf 132507191861423)) (lf 3391835)) (node (node (lf 30239992635415) (lf 8043537106642709839900) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 9150422830154240180278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 130852689133636) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 3441023))) (node (node (node (lf 1482905) (lf 918836583665786938) (lf 1482905) (lf 1482905)) (node (lf 8523341871) (lf 6862972508620426952734) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 8855419053356566134862) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 891795194289618966) (lf 3482023) (lf 3482023))) (node (node (lf 8191075032088930599054) (lf 8043492064049366286352) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877828) (lf 9371729708147047514152) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1108016365787725990) (lf 1157536164438687758) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3522871) (lf 1126029657402867780) (lf 3522871) (lf 3522871))) (node (node (lf 131403384938639) (lf 7600842268271616311320) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 9297978763947629002798) (lf 5436465225) (lf 5436465225)) (node (lf 9445818464107210014896) (lf 129753177489444) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3178857)) (node (node (lf 9076626847213796245654) (lf 9371729701549977747484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 9298122883533751631926) (lf 135804116066455) (lf 135804116066455)) (node (lf 138555311210682) (lf 1157555959406379078) (lf 138555311210682) (lf 138555311210682)) (lf 1134986279256612880))) (node (node (node (lf 118208171548823) (lf 981896874993221699) (lf 118208171548823) (lf 118208171548823)) (node (lf 1056829) (lf 7600896314765679738910) (lf 1056829) (lf 1056829)) (node (lf 6376054863) (lf 9298239994716249522262) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 1125984577425801242) (lf 3211543) (lf 3211543))) (node (node (lf 1368103) (lf 9371720687753653223440) (lf 1368103) (lf 1368103)) (node (lf 14631403723) (lf 7896107275837910876200) (lf 14631403723) (lf 14631403723)) (node (lf 1117024664621220008) (lf 1157533965952270358) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3490121)) (node (node (lf 7583703081) (lf 7822347312344609701912) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 7896134300734210031662) (lf 16174948497) (lf 16174948497)) (node (lf 138554908508340) (lf 1157554857747251238) (lf 138554908508340) (lf 138554908508340)) (lf 3506545)) (node (node (lf 16711622825) (lf 8043618171436002656284) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 8043708259921224646714) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245789) (lf 1157554860700041298) (lf 139105067245789) (lf 139105067245789)) (lf 837756396606275614)))) (node (node (node (node (lf 1171471) (lf 837764093187670060) (lf 1171471) (lf 1171471)) (node (lf 1126004373065261210) (lf 8855392004271011168284) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072629275) (lf 8855355999663247949896) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824383) (lf 1157562559697469558) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 120407194837147) (lf 1144052852273938499) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105505) (lf 9371873817837565493278) (lf 2105505) (lf 2105505)) (node (lf 663585) (lf 91270269943816) (lf 663585) (lf 663585)) (node (lf 3490079) (lf 945853783786160178) (lf 3490079) (lf 3490079))) (node (node (lf 1044936280432255142) (lf 9298086833846011674640) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 43435743043599) (lf 9372026945722454507560) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 891801247240732698) (lf 69826572574767) (lf 69826572574767)) (lf 3342675)) (node (node (lf 12483723443) (lf 8043492070646436053020) (lf 12483723443) (lf 12483723443)) (node (lf 134705007206611) (lf 9372026949020989390894) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 108860308766788) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3309947))) (node (node (node (lf 1140973577) (lf 981880382318731310) (lf 1140973577) (lf 1140973577)) (node (lf 12685058221) (lf 7379454321087469649950) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 9298276015816687157320) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 1071934784022282254) (lf 3162371) (lf 3162371))) (node (node (lf 34636696870927) (lf 7822122127965194256400) (lf 34636696870927) (lf 34636696870927)) (node (lf 1468220762757849154) (lf 7527046293573482151976) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 9445732885817342951584) (lf 1157507577135939598) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260715) (lf 1126010965704917060) (lf 3260715) (lf 3260715))) (node (node (lf 129754989985965) (lf 8855139800492854706200) (lf 129754989985965) (lf 129754989985965)) (node (lf 113813078204559) (lf 8855364991469339918380) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 1125988427864424474) (lf 140203773255855) (lf 140203773255855)) (lf 3375457)) (node (node (lf 65424633159703) (lf 7527046286976412385308) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 9298059833138968330294) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979483) (lf 135250735710276) (lf 69827377979483) (lf 69827377979483)) (lf 684626312694005776))) (node (node (node (lf 1745053) (lf 981886979388497978) (lf 1745053) (lf 1745053)) (node (lf 12819325087) (lf 8043564129339985739806) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 9298239990318203011150) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 1062931982679834646) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 7379454313390888255504) (lf 1318945) (lf 1318945)) (node (lf 118761216090310) (lf 8855256902879259574312) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129453998121) (lf 1157552657113350158) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 9076707920249398837318) (lf 3440961) (lf 3440961))) (node (node (lf 1071961176731410574) (lf 9297978751853001097240) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965261) (lf 7896044228741662457902) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 137449758998564) (lf 2007157) (lf 2007157)) (lf 3342701)) (node (node (lf 3825655833) (lf 7600878299267658596380) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 9150666024534118629430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084829) (lf 1157562556476244038) (lf 68727732084829) (lf 68727732084829)) (lf 927825091357073432))) (node (node (node (lf 117658348617879) (lf 963883575726948419) (lf 117658348617879) (lf 117658348617879)) (node (lf 1056817) (lf 9150422816960100646942) (lf 1056817) (lf 1056817)) (node (lf 6375989279) (lf 9150666044325327929434) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 115454224400420) (lf 3408153) (lf 3408153))) (node (node (lf 161631833489447) (lf 9297942718657935556624) (lf 161631833489447) (lf 161631833489447)) (node (lf 5167996997) (lf 7822347321140702724136) (lf 5167996997) (lf 5167996997)) (node (lf 62129722466349) (lf 1157552657650221078) (lf 62129722466349) (lf 62129722466349)) (lf 3244363)) (node (node (lf 11879702673) (lf 9298113859841822457880) (lf 11879702673) (lf 11879702673)) (node (lf 1522266157846519874) (lf 9298086850338686091310) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827109511223) (lf 1107976778603741222) (lf 69827109511223) (lf 69827109511223)) (lf 3228023)) (node (node (lf 8254890043) (lf 9371783744745506291740) (lf 8254890043) (lf 8254890043)) (node (lf 16711885015) (lf 9371873833230728282170) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513899808129212) (lf 1157554862176436328) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 954849988058832926))))) (node (node (node (node (node (lf 22541666230281) (lf 1134993975838007326) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959840795) (lf 8855337961075482624028) (lf 3959840795) (lf 3959840795)) (node (lf 16711885001) (lf 9371909862027747311674) (lf 16711885001) (lf 16711885001)) (node (lf 69827243728959) (lf 1157562558757945448) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 10330573028833030774806) (lf 1144027563506122819) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564833) (lf 7896107270340352737310) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 9298276037806919712880) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 1044926379994939430) (lf 3244315) (lf 3244315))) (node (node (lf 12282355879) (lf 8043618164838932889616) (lf 12282355879) (lf 12282355879)) (node (lf 100344827939109294114947140) (lf 9371873823335123632168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 1098966829831716886) (lf 139104396091597) (lf 139104396091597)) (lf 3457357)) (node (node (lf 11879653521) (lf 9298239960631389061144) (lf 11879653521) (lf 11879653521)) (node (lf 14631469267) (lf 9371900848231422787630) (lf 14631469267) (lf 14631469267)) (node (lf 1684415537855774774) (lf 1157533967831318578) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3375481))) (node (node (node (lf 1216014782356914191) (lf 1080958476085649452) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 4094124061) (lf 9371909845535072895004) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 9371873840927309676616) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099197104318) (lf 129749620391944) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 981886983952629915) (lf 7600743184681767469072) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 680003) (lf 8043744273325080887326) (lf 680003) (lf 680003)) (node (lf 2105567) (lf 111061479538696) (lf 2105567) (lf 2105567)) (node (lf 3162407) (lf 1062958370958917700) (lf 3162407) (lf 3162407))) (node (node (lf 19998916652) (lf 9371927853336512643088) (lf 19998916652) (lf 19998916652)) (node (lf 100948774286038799349235726) (lf 7527055302971760164908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648379043718479918) (lf 1157540563290570778) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3490133)) (node (node (lf 16443154611) (lf 6346436651858344083484) (lf 16443154611) (lf 16443154611)) (node (lf 48934106587207) (lf 9371783757939645825076) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 115457378631748) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3441021))) (node (node (node (lf 114910844559503) (lf 819754092724666420) (lf 114910844559503) (lf 114910844559503)) (node (lf 1564735) (lf 8855193846986918133790) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 8855419052257054507084) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 9076870019049658892302) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614550798358) (lf 9297861653864642740240) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661570236615) (lf 7600842277067709333544) (lf 117661570236615) (lf 117661570236615)) (node (lf 1908903) (lf 747686058359308302) (lf 1908903) (lf 1908903)) (node (lf 3522863) (lf 1108000964973576260) (lf 3522863) (lf 3522863))) (node (node (lf 3154436111) (lf 8043492068447412797464) (lf 3154436111) (lf 3154436111)) (node (lf 131405532684431) (lf 9372080991117006307372) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 10805084196) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3514795)) (node (node (lf 93696104730988573316399126) (lf 7527055294175667142684) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068499) (lf 9150512902146787754038) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702428837122097210) (lf 1157536168196784198) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 810727102260609040))) (node (node (node (lf 30238650343447) (lf 927851479636181059) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 7379517371482252951582) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 9298122900026426048596) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 9076743922658138800150) (lf 3244303) (lf 3244303))) (node (node (lf 1319071) (lf 9297915697060171284496) (lf 1319071) (lf 1319071)) (node (lf 1486230763086635074) (lf 7600896320263237877800) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 16712016073) (lf 1157559254183215118) (lf 16712016073) (lf 16712016073)) (node (lf 3178821) (lf 9002956974950468698186) (lf 3178821) (lf 3178821))) (node (node (lf 3288719401) (lf 9297996766251510611992) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 9371783754641110941742) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 1157533967026012198) (lf 139104933028053) (lf 139104933028053)) (lf 3309935)) (node (node (lf 8120639529) (lf 9297978754052024352796) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 8043681238323460374586) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366109) (lf 1071967772794011722) (lf 68727329366109) (lf 68727329366109)) (lf 837755297094647836)))) (node (node (node (node (lf 1188989885655154697) (lf 900812289283219496) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 138001394393243) (lf 7822347314543632957468) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626206978075) (lf 9371927876426256826426) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634747966) (lf 1157562559026380908) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1269787) (lf 1080981565829988419) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 9298059819944828796958) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 88521021857818) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 1125991174495567910) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241189) (lf 7822320286348798918672) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756332400842) (lf 9371900844932887904296) (lf 129756332400842) (lf 129756332400842)) (node (lf 138554573168844) (lf 1157562553255018518) (lf 138554573168844) (lf 138554573168844)) (lf 3440975)) (node (node (lf 1378133375436881971) (lf 6420178592157042720796) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135158341) (lf 9371909855430677545006) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 1157554858552557618) (lf 16712130775) (lf 16712130775)) (lf 3473785))) (node (node (node (lf 113811198713999) (lf 819750794189783086) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094009373) (lf 9371927859933582409756) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 8043744296414825070664) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 747675608032788494) (lf 1056893) (lf 1056893))) (node (node (lf 6241361947) (lf 5829873768000938803216) (lf 6241361947) (lf 6241361947)) (node (lf 1459212463857246274) (lf 8855419026968287068190) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105565) (lf 141303082745864) (lf 2105565) (lf 2105565)) (node (lf 3309863) (lf 1126008766681628740) (lf 3309863) (lf 3309863))) (node (node (lf 368677) (lf 5829873772398985314328) (lf 368677) (lf 368677)) (node (lf 100949364644899552838074382) (lf 9297996777246626889772) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194287) (lf 1157554856941944858) (lf 16175194287) (lf 16175194287)) (lf 3473751)) (node (node (lf 31339772796967) (lf 7600815248872875294748) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 7896044233139708969014) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238745) (lf 129749620391969) (lf 136905641238745) (lf 136905641238745)) (lf 3359103))) (node (node (node (lf 114361021759633) (lf 1135007169977540662) (lf 114361021759633) (lf 114361021759633)) (node (lf 4228309023) (lf 6862963501421172195358) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 8855401038958056620110) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 7305712376390724501526) (lf 3350935) (lf 3350935))) (node (node (lf 105014031999119) (lf 6862900443329807499280) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874311) (lf 8855220874082240544808) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023623) (lf 891801246435426318) (lf 2023623) (lf 2023623)) (node (lf 3309875) (lf 1126027458379579460) (lf 3309875) (lf 3309875))) (node (node (lf 91277957943850287122137102) (lf 9297915701458217795608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 7896026214343152943150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107185) (lf 141300800765988) (lf 132507192107185) (lf 132507192107185)) (lf 3260771)) (node (node (lf 7010591510958326464662) (lf 8043564128240474112028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 9371900852629469298742) (lf 135804116164759) (lf 135804116164759)) (node (lf 139654890217690) (lf 1157552660871446598) (lf 139654890217690) (lf 139654890217690)) (lf 963849490866397200))) (node (node (node (lf 1252047979033067543) (lf 1117002666804314179) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 516145) (lf 9297978755151535980574) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 8855419057754612645974) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 945840589646626842) (lf 3457297) (lf 3457297))) (node (node (lf 160531650773029) (lf 7600833256674315042832) (lf 160531650773029) (lf 160531650773029)) (node (lf 119860593524939) (lf 9150422822457658785832) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803241) (lf 1157516373765963798) (lf 136905372803241) (lf 136905372803241)) (lf 3342663)) (node (node (lf 3288702993) (lf 7896107267041817853976) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 9150485876150976970798) (lf 16174948557) (lf 16174948557)) (node (lf 138555110105300) (lf 1157540564095877158) (lf 138555110105300) (lf 138555110105300)) (lf 3441009)) (node (node (lf 16711622839) (lf 7600896313666168111132) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 8043699252721969889338) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 1126010968322555978) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1116978477548462108)))) (node (node (node (node (lf 5167751197) (lf 1134999473396146216) (lf 5167751197) (lf 5167751197)) (node (lf 855787295844221082) (lf 9298086840443081441308) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 67626072694859) (lf 9298276008120105762874) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889967) (lf 1157562559160598638) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50031738740763) (lf 1117024657037197379) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105529) (lf 8043708244528061857822) (lf 2105529) (lf 2105529)) (node (lf 778273) (lf 88520215609352) (lf 778273) (lf 778273)) (node (lf 3408159) (lf 9076870032243798425638) (lf 3408159) (lf 3408159))) (node (node (lf 128104984289447) (lf 9150485859658302554128) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 9371909852132142661672) (lf 1695823) (lf 1695823)) (node (lf 1135039063399170220) (lf 801729254693158938) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3227987)) (node (node (lf 102816619602099) (lf 7600770212876601507868) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544308438262711230532) (lf 9371927869829187059758) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 17114783927) (lf 1157562555134066738) (lf 17114783927) (lf 17114783927)) (lf 3219847))) (node (node (node (lf 113261375783055) (lf 927837185984978990) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685107373) (lf 6346436652957855711262) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 9150566955237920948296) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 909805195021025294) (lf 2105597) (lf 2105597))) (node (node (lf 17044242358287) (lf 6862891436130552741904) (lf 17044242358287) (lf 17044242358287)) (node (lf 12027664488512367419458) (lf 9298239963929923944478) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1777825) (lf 135250735710216) (lf 1777825) (lf 1777825)) (node (lf 3162411) (lf 1071967769371164740) (lf 3162411) (lf 3162411))) (node (node (lf 12617908397) (lf 7526974227183351070744) (lf 12617908397) (lf 12617908397)) (node (lf 114912858267791) (lf 8043699245025388494892) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 1157559254988521498) (lf 17114718415) (lf 17114718415)) (lf 3440987)) (node (node (lf 65424633258023) (lf 9297915703657241051164) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 9297996782744185028662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302006923448) (lf 141303216980036) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 3473791))) (node (node (node (lf 1745049) (lf 927843783054745658) (lf 1745049) (lf 1745049)) (node (lf 8523341855) (lf 7379481342685233922078) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 9298140911126400680014) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 909809593067536406) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 8855148803294062952464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135164195684672269221896) (lf 6863008542915004121128) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 945844441963970574) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1108016358136594500) (lf 3350935) (lf 3350935))) (node (node (lf 855780697969049742) (lf 9371729699350954491928) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 9371765740242601426990) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107209818288) (lf 141303082745892) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3178861)) (node (node (lf 9076653869361651826838) (lf 6862999529118679597084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 9371909859828724056118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139654822838458) (lf 1157559257941311558) (lf 139654822838458) (lf 139654822838458)) (lf 1143993478645571600))) (node (node (node (lf 118209782161559) (lf 1080976068271767619) (lf 118209782161559) (lf 118209782161559)) (node (lf 466993) (lf 7896044219945569435678) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 9372026971011221946454) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 9076689881661633511450) (lf 3277079) (lf 3277079))) (node (node (lf 30239724216359) (lf 7379481334988652527632) (lf 30239724216359) (lf 30239724216359)) (node (lf 14631420107) (lf 8855337967672552390696) (lf 14631420107) (lf 14631420107)) (node (lf 1941613) (lf 1157536164975558678) (lf 1941613) (lf 1941613)) (lf 3539273)) (node (node (lf 7583703057) (lf 8855364980474223640600) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 8043708253324154880046) (lf 1728595) (lf 1728595)) (node (lf 1135043461982617780) (lf 1071947981584711718) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3539313)) (node (node (lf 16711622809) (lf 8855274910680699322396) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 8855364999165921312826) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180221) (lf 1157555960211685458) (lf 139105067180221) (lf 139105067180221)) (lf 900806791725080606)))) (node (node (node (node (lf 25840603766799) (lf 900814488306475052) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126003273486450842) (lf 9371900838335818137628) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104575551798932480008470554) (lf 7822347338732888768584) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140204578693311) (lf 1044919782924828680) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 120409073885339) (lf 5756068777307456864272) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445588753034933305504) (lf 7896161313535881281566) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 10805084168) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 1125997771565334578) (lf 3522847) (lf 3522847))) (node (node (lf 127555698294953) (lf 8855391997673941401616) (lf 127555698294953) (lf 127555698294953)) (node (lf 61028197556239) (lf 9298275998224501112872) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 1157533966220705818) (lf 62129856700463) (lf 62129856700463)) (lf 3375445)) (node (node (lf 12483739827) (lf 8855148809891132719132) (lf 12483739827) (lf 12483739827)) (node (lf 14832804051) (lf 9372062977818008420398) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 141300532297796) (lf 2039929) (lf 2039929)) (lf 3342715))) (node (node (node (lf 5435957263) (lf 1080959575597277230) (lf 5435957263) (lf 5435957263)) (node (lf 16980091061) (lf 7600815249972386922526) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675210) (lf 9372062992111659581512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 1107963581578117134) (lf 3187075) (lf 3187075))) (node (node (lf 52228882915343) (lf 7895909104260166680592) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 8043555127638289121320) (lf 118211393167559) (lf 118211393167559)) (node (lf 2900034) (lf 725164211931660302) (lf 2900034) (lf 2900034)) (node (lf 3309867) (lf 1044950569250865220) (lf 3309867) (lf 3309867))) (node (node (lf 1433647) (lf 6862900447727854010392) (lf 1433647) (lf 1433647)) (node (lf 131406606491851) (lf 7896161321232462676012) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144046262788145326) (lf 1157562553523453978) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3408225)) (node (node (lf 93694038668630720082395158) (lf 8043555121041219354652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 9371846809433940754486) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979451) (lf 141303753916484) (lf 69827377979451) (lf 69827377979451)) (lf 702640711203520528))) (node (node (node (lf 14295670941) (lf 1080966172667043898) (lf 14295670941) (lf 14295670941)) (node (lf 17114325179) (lf 8855220868584682405918) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 9372026966613175435342) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 1071939182068793366) (lf 3178765) (lf 3178765))) (node (node (lf 270367) (lf 7600815242275805528080) (lf 270367) (lf 270367)) (node (lf 1044953874766045382) (lf 9150404808059149271080) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66527500509225) (lf 1062938032275816462) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 9076870049835984470086) (lf 3473729) (lf 3473729))) (node (node (lf 8781505959783715618958) (lf 9371765728147973521432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448785) (lf 8043618181331607306286) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 1157522971909570598) (lf 68727597867093) (lf 68727597867093)) (lf 3162479)) (node (node (lf 8120639543) (lf 7822239228152575868956) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061472918) (lf 9298239977124063477814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084797) (lf 1157540566511796298) (lf 68727732084797) (lf 68727732084797)) (lf 1116976278525206552))) (node (node (node (lf 117659959230615) (lf 981897974504865859) (lf 117659959230615) (lf 117659959230615)) (node (lf 96718788214909369626001440) (lf 9297996769550045495326) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 9298239996915272777818) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 129749620391972) (lf 3424537) (lf 3424537))) (node (node (lf 161631833538599) (lf 9371729694952907980816) (lf 161631833538599) (lf 161631833538599)) (node (lf 6241755211) (lf 7896134297435675148328) (lf 6241755211) (lf 6241755211)) (node (lf 68726792233005) (lf 1062938032812687382) (lf 68726792233005) (lf 68726792233005)) (lf 3293515)) (node (node (lf 16174686383) (lf 8855401009271242670104) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 9371873826633658515502) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 1157560355305472038) (lf 66528440148023) (lf 66528440148023)) (lf 3252619)) (node (node (lf 67624059232283) (lf 7600959364060951412764) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384921) (lf 8043735281518988918842) (lf 14564384921) (lf 14564384921)) (node (lf 9445872510601273245884) (lf 1157555961688080488) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 963857187447791646))))) (node (node (node (node (node (lf 40133852274697) (lf 1144001175226966046) (lf 40133852274697) (lf 40133852274697)) (node (lf 8254873651) (lf 9298059818845317169180) (lf 8254873651) (lf 8254873651)) (node (lf 16711884953) (lf 8855419042361449857082) (lf 16711884953) (lf 16711884953)) (node (lf 69827243663455) (lf 1157555961956515948) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 84628054252200188107210760) (lf 1080980466318344259) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105535) (lf 8043681222930297585694) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 9372063014101892137072) (lf 14967038159) (lf 14967038159)) (node (lf 3277083) (lf 1062940778772856870) (lf 3277083) (lf 3277083))) (node (node (lf 100067236446375) (lf 9297996761853464100880) (lf 100067236446375) (lf 100067236446375)) (node (lf 130306155323595) (lf 7896161319033439420456) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 1157559254720086038) (lf 139104396091565) (lf 139104396091565)) (lf 3539277)) (node (node (lf 16174686377) (lf 9372026936926361485336) (lf 16174686377) (lf 16174686377)) (node (lf 14631485651) (lf 8855401021365870575662) (lf 14631485651) (lf 14631485651)) (node (lf 17114800375) (lf 1157536166854606898) (lf 17114800375) (lf 17114800375)) (lf 3408249))) (node (node (node (lf 1216014783430656015) (lf 1116987273641484332) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8389107771) (lf 8855419025868775440412) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 7896161336625625464904) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881518900173848766) (lf 1044950569250865160) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 119859250954395) (lf 7822104113566684741648) (lf 119859250954395) (lf 119859250954395)) (node (lf 46734412161093) (lf 8855401012569777553438) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 115459526115336) (lf 1826977) (lf 1826977)) (node (lf 3211559) (lf 1071965570347876420) (lf 3211559) (lf 3211559))) (node (node (lf 19998916654) (lf 9298239956233342550032) (lf 19998916654) (lf 19998916654)) (node (lf 100949364581849158054887438) (lf 9371765739143089799212) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1648386740299874350) (lf 1044923634571608090) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3539285)) (node (node (lf 16443220149) (lf 6715371533333206204444) (lf 16443220149) (lf 16443220149)) (node (lf 52232641470535) (lf 9372026952319524274228) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955257345633878072) (lf 141301337702468) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 3473789))) (node (node (node (lf 114359947894926) (lf 837769590745808950) (lf 114359947894926) (lf 114359947894926)) (node (lf 4228341791) (lf 9150341752166807830558) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 9372026965513663807564) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 945838390623109142) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550798350) (lf 9371648630159615164432) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 7822203205952626606120) (lf 1646665) (lf 1646665)) (node (lf 2023663) (lf 1157516373229092878) (lf 2023663) (lf 2023663)) (node (lf 3195187) (lf 1126015363751493700) (lf 3195187) (lf 3195187))) (node (node (lf 7449468967) (lf 9297870665461944008728) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 7600869301964008489006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279994892218925104) (lf 108862456250404) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539297)) (node (node (lf 100617327796375) (lf 7600842270470639566876) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 9298086854736732602422) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702429936633724986) (lf 945864784204152902) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 837748700024881168))) (node (node (node (lf 47830836387863) (lf 954873077803057219) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325167) (lf 7600878300367170224158) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 9371909876321398472788) (lf 16980353181) (lf 16980353181)) (node (lf 3293455) (lf 801725400631099418) (lf 3293455) (lf 3293455))) (node (node (lf 1319069) (lf 6420241635954756255760) (lf 1319069) (lf 1319069)) (node (lf 1486237360156401730) (lf 7896044225443127574568) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16712016041) (lf 1107974028549603342) (lf 16712016041) (lf 16712016041)) (node (lf 3162439) (lf 9076743951245441122378) (lf 3162439) (lf 3162439))) (node (node (lf 3288719377) (lf 9371783742546483036184) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 7600959373956556062766) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 909818394999078950) (lf 139104933028021) (lf 139104933028021)) (lf 3342703)) (node (node (lf 8120639513) (lf 9371765730346996776988) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 8855337977568157040698) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 1157555959674814538) (lf 68727329366077) (lf 68727329366077)) (lf 927827290380328988)))) (node (node (node (node (lf 3020136465) (lf 981877083783847976) (lf 3020136465) (lf 3020136465)) (node (lf 138001528610995) (lf 7896134290838605381660) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626341195859) (lf 9150666026733141884986) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186634616894) (lf 1157559260625666158) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673631771) (lf 1144031961552699459) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105533) (lf 7600977379558972555294) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 10805583940) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 8781541983078813581350) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241161) (lf 7896107262643771342864) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298815690) (lf 8855401018067335692328) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 138554573168812) (lf 88521021095962) (lf 138554573168812) (lf 138554573168812)) (lf 3457359)) (node (node (lf 168228903354419) (lf 6715326497336932417564) (lf 168228903354419) (lf 168228903354419)) (node (lf 102762974726248130400632900) (lf 8855419035764380090414) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 1157555958064201778) (lf 16712130743) (lf 16712130743)) (lf 3506553))) (node (node (node (lf 113811198828687) (lf 837765192699297838) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107757) (lf 9298239962830412316700) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 8855401035659521736776) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 8781397854696597929998) (lf 1056889) (lf 1056889))) (node (node (lf 10478164998020239958042) (lf 6198808649475800924176) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630279) (lf 9150566932148176764958) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 130852689133576) (lf 1810593) (lf 1810593)) (node (lf 3326247) (lf 945866977925742660) (lf 3326247) (lf 3326247))) (node (node (lf 7315234853) (lf 6346382606463792283672) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300615) (lf 8043681230626878980140) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735759) (lf 1071945232335880218) (lf 140203907735759) (lf 140203907735759)) (lf 3539287)) (node (node (lf 65424767508531) (lf 7822176177757792567324) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426780905495) (lf 8043618185729653817398) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641107641) (lf 129753177489476) (lf 136905641107641) (lf 136905641107641)) (lf 3383707))) (node (node (node (lf 1286297) (lf 1144014369366499382) (lf 1286297) (lf 1286297)) (node (lf 8523341879) (lf 7527046288075924013086) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 9150548944137946316878) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 7748434234160559046678) (lf 3416479) (lf 3416479))) (node (node (lf 122606218043535) (lf 7379409277394614468624) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259986953) (lf 9150368779262130241576) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023591) (lf 1157533965415399438) (lf 2023591) (lf 2023591)) (node (lf 3359031) (lf 1071986461069115460) (lf 3359031) (lf 3359031))) (node (node (lf 97318524477583) (lf 6862963498122637312024) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 8855256906177794457646) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 141301337702436) (lf 132507057856689) (lf 132507057856689)) (lf 3309923)) (node (node (lf 9076653869361651925158) (lf 8855220867485170778140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 8043744286519220420662) (lf 135804653068487) (lf 135804653068487)) (node (lf 139654890217658) (lf 1062958374515998790) (lf 139654890217658) (lf 139654890217658)) (lf 981863889644314640))) (node (node (node (lf 1252047979033116695) (lf 1135017065582231619) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516129) (lf 7379535385880762466334) (lf 516129) (lf 516129)) (node (lf 8523604059) (lf 9150566962934502342742) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 1062934181703090202) (lf 3490065) (lf 3490065))) (node (node (lf 160532187643941) (lf 8043555114444149587984) (lf 160532187643941) (lf 160532187643941)) (node (lf 119860593524939) (lf 9371783751342576058408) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789159081) (lf 1157522970835828758) (lf 132506789159081) (lf 132506789159081)) (lf 3424585)) (node (node (lf 7583703085) (lf 8855337958876459368472) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 9298059828740921819182) (lf 14027432081) (lf 14027432081)) (node (lf 138555110105268) (lf 1044926383820439590) (lf 138555110105268) (lf 138555110105268)) (lf 3457393)) (node (node (lf 12416622761) (lf 7822257242551085383708) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 9150503897146556252218) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 1157562556744679498) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 756691603313459230)))) (node (node (node (node (lf 147339658625040) (lf 1144006672785104936) (lf 147339658625040) (lf 147339658625040)) (node (lf 1126004373065261234) (lf 7896161312436369653788) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 50033349713947) (lf 9372062984415078187066) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889951) (lf 1157560360539963508) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1270064576834273307) (lf 1135039055815114819) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1450145) (lf 8855364983772758523934) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 141297579147272) (lf 761945) (lf 761945)) (node (lf 3440927) (lf 891810587452407858) (lf 3440927) (lf 3440927))) (node (node (lf 101166882300070) (lf 9298059812248247402512) (lf 101166882300070) (lf 101166882300070)) (node (lf 44535523139655) (lf 9150666016837537234984) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 1157522971104264218) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 102266796671155) (lf 7822131141761518780444) (lf 102266796671155) (lf 102266796671155)) (node (lf 134704738771155) (lf 9150666020136072118318) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 108856349327393) (lf 140204310192311) (lf 140204310192311)) (lf 3244411))) (node (node (node (lf 927837191354318991) (lf 954858784151855150) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107357) (lf 6420223629252828135454) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 9298239987019668127816) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 945833992576860174) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870935) (lf 7379400270195359711248) (lf 34636696870935) (lf 34636696870935)) (node (lf 1468216364308684866) (lf 9372026940224896368670) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105553) (lf 141303753916424) (lf 2105553) (lf 2105553)) (node (lf 3195179) (lf 1098989367538040900) (lf 3195179) (lf 3195179))) (node (node (lf 129754989985965) (lf 7822122132363240767512) (lf 129754989985965) (lf 129754989985965)) (node (lf 122609439695047) (lf 9298077842039919706156) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718383) (lf 1107974029354909722) (lf 17114718383) (lf 17114718383)) (lf 3539291)) (node (node (lf 65424633258007) (lf 9371702679952213475356) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038389123694614) (lf 8855337975369133785142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854496202495295672) (lf 134151224066116) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 3506559))) (node (node (node (lf 14295670937) (lf 954865381221621818) (lf 14295670937) (lf 14295670937)) (node (lf 12819325111) (lf 7600842271570151194654) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 9371927887421373104206) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 945838390623371286) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104910) (lf 9297870661063897497616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 7379517376979811090472) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 1157540562485264398) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 1126030756914511940) (lf 3375425) (lf 3375425))) (node (node (lf 1071961176731410598) (lf 7379517368183718068248) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465169) (lf 7527109347266800336942) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464106941382832) (lf 141303216980004) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3195245)) (node (node (lf 9076653868811560468630) (lf 8043591149838238384156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 9298140897932261146678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 1157560357452955718) (lf 2072701) (lf 2072701)) (lf 783709902542848024))) (node (node (node (lf 118209782210711) (lf 1135019264605519939) (lf 118209782210711) (lf 118209782210711)) (node (lf 1056825) (lf 8043618172535514284062) (lf 1056825) (lf 1056825)) (node (lf 6376054815) (lf 9372062999808240975958) (lf 6376054815) (lf 6376054815)) (node (lf 3293463) (lf 108856349327396) (lf 3293463) (lf 3293463))) (node (node (lf 1324087980348211239) (lf 7527055287578597376016) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1679437) (lf 9298059825442386935848) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1157540563022135318) (lf 68727060930637) (lf 68727060930637)) (lf 3162443)) (node (node (lf 11879702701) (lf 7896161310237346398232) (lf 11879702701) (lf 11879702701)) (node (lf 12470404365078758056002) (lf 8855364992568851546158) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2023543) (lf 1157555957258895398) (lf 2023543) (lf 2023543)) (lf 3178869)) (node (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 9150512904345811009594) (lf 14564384981) (lf 14564384981)) (node (lf 139104664527037) (lf 1157560358258262098) (lf 139104664527037) (lf 139104664527037)) (lf 918821190502998046)))) (node (node (node (node (lf 43432789811215) (lf 918828887084392492) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126004372998078618) (lf 8043744272225569259548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608357357961242) (lf 8855365006862502707272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388927) (lf 108856349327368) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073901723) (lf 6862873421732043227152) (lf 120409073901723) (lf 120409073901723)) (node (lf 565315) (lf 8043735266125826129950) (lf 565315) (lf 565315)) (node (lf 1827037) (lf 17247535112) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 909835981346619460) (lf 3178789) (lf 3178789))) (node (node (lf 3959808045) (lf 9298113855443775946768) (lf 3959808045) (lf 3959808045)) (node (lf 52232104501263) (lf 9372062974519473537064) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438094895) (lf 909815645750247450) (lf 69826438094895) (lf 69826438094895)) (lf 3391829)) (node (node (lf 1482805) (lf 9150296715071022415900) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 9372080992216517935150) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393833) (lf 111061479538756) (lf 66528440393833) (lf 66528440393833)) (lf 3375485))) (node (node (node (lf 5435957257) (lf 1116988373153112110) (lf 5435957257) (lf 5435957257)) (node (lf 12684992669) (lf 7822176178857304195102) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 9372081006510169096264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195139) (lf 1125977980356034574) (lf 3195139) (lf 3195139))) (node (node (lf 52231030431771) (lf 8043483056850111528976) (lf 52231030431771) (lf 52231030431771)) (node (lf 13893181639) (lf 6715398561528040243240) (lf 13893181639) (lf 13893181639)) (node (lf 1958121) (lf 1157509776159227918) (lf 1958121) (lf 1958121)) (node (lf 3326251) (lf 1062964968028782660) (lf 3326251) (lf 3326251))) (node (node (lf 3288719399) (lf 7379409281792660979736) (lf 3288719399) (lf 3288719399)) (node (lf 122609439694991) (lf 8855419034664868462636) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 91270269943844) (lf 1974385) (lf 1974385)) (lf 3440993)) (node (node (lf 93696104730989123407855654) (lf 9297933718055750565916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 9371864823832450269238) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727731871803) (lf 137449758998596) (lf 68727731871803) (lf 68727731871803)) (lf 711647910458277904))) (node (node (node (lf 1745077) (lf 1116994970222878778) (lf 1745077) (lf 1745077)) (node (lf 12819292335) (lf 9297942726354516951070) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 9372062995410194464846) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 1107967979624628246) (lf 3244301) (lf 3244301))) (node (node (lf 270365) (lf 7895963147455695224848) (lf 270365) (lf 270365)) (node (lf 127557846040777) (lf 9297978760649094119464) (lf 127557846040777) (lf 127557846040777)) (node (lf 1621361843598065704) (lf 1157554856136638478) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506497) (lf 8560235117180634153034) (lf 3506497) (lf 3506497))) (node (node (lf 1071961176664227982) (lf 8043618169236979400728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965257) (lf 8855274920576303972398) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 91270270189606) (lf 68727597867061) (lf 68727597867061)) (lf 3211631)) (node (node (lf 3825639449) (lf 7896026204447548293148) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 9372026953419035902006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 1044946175029739594) (lf 68727732019293) (lf 68727732019293)) (lf 1143997876692082712))) (node (node (node (lf 963870386419859607) (lf 1080977167783411779) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564861) (lf 9371783745845017919518) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 9372026973210245202010) (lf 14967070935) (lf 14967070935)) (node (lf 3490073) (lf 891803990382641190) (lf 3490073) (lf 3490073))) (node (node (lf 100617059377319) (lf 6862999522521609830416) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315497035) (lf 8855364989270316662824) (lf 7315497035) (lf 7315497035)) (node (lf 1639378441600868428) (lf 1157554856673509398) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3342667)) (node (node (lf 11879686313) (lf 9371909843336049639448) (lf 11879686313) (lf 11879686313)) (node (lf 119861130461395) (lf 7896161322331974303790) (lf 119861130461395) (lf 119861130461395)) (node (lf 69826975031351) (lf 1125991177113255974) (lf 69826975031351) (lf 69826975031351)) (lf 3277175)) (node (node (lf 4228341787) (lf 7822320292945868685340) (lf 4228341787) (lf 4228341787)) (node (lf 14564368585) (lf 8043744288718243676218) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 1157559260223012968) (lf 2089087) (lf 2089087)) (lf 981871586225709086))))) (node (node (node (node (node (lf 40134926016521) (lf 774711499381112872) (lf 40134926016521) (lf 40134926016521)) (node (lf 8254873627) (lf 7600977378459460927516) (lf 8254873627) (lf 8254873627)) (node (lf 1794139) (lf 9150566947541339553850) (lf 1794139) (lf 1794139)) (node (lf 69827243663423) (lf 1157560360003092588) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10330573028833030774792) (lf 1117009263874179139) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548473) (lf 8855337962174994251806) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 9372081028500401651824) (lf 17114587351) (lf 17114587351)) (node (lf 3293467) (lf 1071947978161815590) (lf 3293467) (lf 3293467))) (node (node (lf 1384489) (lf 9371783738148436525072) (lf 1384489) (lf 1384489)) (node (lf 130306960629963) (lf 8855392010868080934952) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 1157560354231730198) (lf 132507057627309) (lf 132507057627309)) (lf 3359055)) (node (node (lf 16174686353) (lf 9372080980121890029592) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 9150548926545760272430) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 1157540564901183538) (lf 140204444672215) (lf 140204444672215)) (lf 3424633))) (node (node (node (lf 1216014783430770703) (lf 1135001672419401772) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094074909) (lf 9150566931048665137180) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 8855392028460266979400) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 1108013059601661960) (lf 2105473) (lf 2105473))) (node (node (lf 119859250970779) (lf 7895891089861657165840) (lf 119859250970779) (lf 119859250970779)) (node (lf 1459208065542299714) (lf 9298122870339612098590) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1810649) (lf 127554154201096) (lf 1810649) (lf 1810649)) (node (lf 3227943) (lf 1098987168514752580) (lf 3227943) (lf 3227943))) (node (node (lf 1417261) (lf 9372026932528314974224) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 7527109346167288709164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114734831) (lf 1157552657918656538) (lf 17114734831) (lf 17114734831)) (lf 3359063)) (node (node (lf 1098981675520925874) (lf 6862945485923151052828) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426781003847) (lf 7379535399074901999670) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554793) (lf 127554154201156) (lf 136905775554793) (lf 136905775554793)) (lf 3506557))) (node (node (node (lf 936845490254913678) (lf 954863182198366262) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8523341883) (lf 9297915704756752678942) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 9372081008709192351820) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 7748380190965030502422) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614550765582) (lf 6198817656675055681552) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 7895990182247599030312) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958087) (lf 1157522970298957838) (lf 1958087) (lf 1958087)) (node (lf 3227955) (lf 1071984262045827140) (lf 3227955) (lf 3227955))) (node (node (lf 7449468943) (lf 9371657641756916432920) (lf 7449468943) (lf 7449468943)) (node (lf 8191291231262545068174) (lf 6863008546213539004462) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107241) (lf 141300532297764) (lf 132507192107241) (lf 132507192107241)) (lf 3195235)) (node (node (lf 135801968418983) (lf 7822203199355556839452) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 8855392018564662329398) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067032763) (lf 1157540566243360838) (lf 139105067032763) (lf 139105067032763)) (lf 900799095143686160))) (node (node (node (lf 47832447000599) (lf 981894675969933379) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325151) (lf 7896026205547059920926) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 9298239993616737894484) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 891797393312874522) (lf 3326223) (lf 3326223))) (node (node (lf 1319065) (lf 6862963493724590800912) (lf 1319065) (lf 1319065)) (node (lf 1486237360290619458) (lf 8043618178033072422952) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 15638012073) (lf 1157560353694859278) (lf 15638012073) (lf 15638012073)) (node (lf 3211591) (lf 9076870052035007725642) (lf 3211591) (lf 3211591))) (node (node (lf 7583703087) (lf 7600959361861928157208) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 7822320302841473335342) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 1157536166049300518) (lf 136905641074869) (lf 136905641074869)) (lf 3375473)) (node (node (lf 12416639157) (lf 7379535384781250838556) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 9150485882748046737466) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419804) (lf 1107996569813041226) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 981870486714081308)))) (node (node (node (node (lf 5167620113) (lf 1080956277062393896) (lf 5167620113) (lf 5167620113)) (node (lf 138001528610971) (lf 8043708243428550230044) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909905947) (lf 9298239979323086733370) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186097745982) (lf 1157560360137310318) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50029859676187) (lf 1080983764853276739) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 8043699237328807100446) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 141303216980001) (lf 778333) (lf 778333)) (node (lf 3490077) (lf 7748542329347709157414) (lf 3490077) (lf 3490077))) (node (node (lf 57727112224777) (lf 8043681215233716191248) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137707210) (lf 9150548923247225389096) (lf 129757137707210) (lf 129757137707210)) (node (lf 131957301805228) (lf 747686059164614682) (lf 131957301805228) (lf 131957301805228)) (lf 3490127)) (node (node (lf 168229171789875) (lf 6862900449926877265948) (lf 168229171789875) (lf 168229171789875)) (node (lf 12544200349672429731908) (lf 9150566940944269787182) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775308983) (lf 1157560356110778418) (lf 136905775308983) (lf 136905775308983)) (lf 3539321))) (node (node (node (lf 95668115996815) (lf 900815587818102830) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107741) (lf 9372026939125384740892) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 9150548940839411433544) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 9076545759876487626766) (lf 1056881) (lf 1056881))) (node (node (lf 990895282853224602) (lf 6346382602065745772560) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 47834058006599) (lf 9298140884738121613342) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 134151224066056) (lf 1777873) (lf 1777873)) (node (lf 3424553) (lf 1044946171204288580) (lf 3424553) (lf 3424553))) (node (node (lf 892973) (lf 6715317487938654404632) (lf 892973) (lf 892973)) (node (lf 131405666967755) (lf 8855337969871575646252) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735727) (lf 1157555956453589018) (lf 140203907735727) (lf 140203907735727)) (lf 3359067)) (node (node (lf 34638307680295) (lf 7895963154052764991516) (lf 34638307680295) (lf 34638307680295)) (node (lf 103366625961301253300994070) (lf 8855274924974350483510) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445854497302812360920) (lf 141303082745924) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 3408255))) (node (node (node (lf 12147990681) (lf 900822184887869498) (lf 12147990681) (lf 12147990681)) (node (lf 4228243487) (lf 8043555122140730982430) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 9371909873022863589454) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 8560090973405255712790) (lf 3449251) (lf 3449251))) (node (node (lf 7010483411371519295630) (lf 7526983229984559317008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57729259970569) (lf 9297942731852075089960) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630375) (lf 909815644944941070) (lf 1630375) (lf 1630375)) (node (lf 3424567) (lf 1108015258624950340) (lf 3424567) (lf 3424567))) (node (node (lf 105015105872015) (lf 7527046284777389129752) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 9150404811357684154414) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107210014928) (lf 127554154201124) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3342691)) (node (node (lf 9076653869361651925142) (lf 9297942725255005323292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 8855401025763917086774) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144052860663316666) (lf 1157554859894734918) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 1080943082922860560))) (node (node (node (lf 100615985504407) (lf 1144024264971190339) (lf 100615985504407) (lf 100615985504407)) (node (lf 1056831) (lf 7527109338470707314718) (lf 1056831) (lf 1056831)) (node (lf 6376087583) (lf 9150666042126304673878) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 1071941381092048922) (lf 3522833) (lf 3522833))) (node (node (lf 160532187676709) (lf 9297933711458680799248) (lf 160532187676709) (lf 160532187676709)) (node (lf 13826097355) (lf 7600959370658021179432) (lf 13826097355) (lf 13826097355)) (node (lf 136904835670185) (lf 88520752922646) (lf 136904835670185) (lf 136904835670185)) (lf 3457353)) (node (node (lf 3288670225) (lf 9298059816646293913624) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 9371846805035894243374) (lf 16174948553) (lf 16174948553)) (node (lf 136355885252788) (lf 1157552658723962918) (lf 136355885252788) (lf 136355885252788)) (lf 3482023)) (node (node (lf 16711622837) (lf 7896044218846057807900) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 9298077849736501100602) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245805) (lf 1157552661676752978) (lf 139105067245805) (lf 139105067245805)) (lf 783713201077731358)))) (node (node (node (node (lf 147339658756112) (lf 783720897659125804) (lf 147339658756112) (lf 147339658756112)) (node (lf 9224227824150620029082) (lf 8043735265026314502172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694811) (lf 9372080998813587701818) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578824415) (lf 1126035157578367094) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1270064576834289691) (lf 1144046255204073539) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105521) (lf 9298086841542593069086) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 10804822024) (lf 761937) (lf 761937)) (node (lf 3473695) (lf 909824986230325298) (lf 3473695) (lf 3473695))) (node (node (lf 1044936280432255142) (lf 7600977371862391160848) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 61028197556295) (lf 9298239969427482083368) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 88521021358106) (lf 69826572574799) (lf 69826572574799)) (lf 3293523)) (node (node (lf 12215287987) (lf 7895918118056491204636) (lf 12215287987) (lf 12215287987)) (node (lf 14564368595) (lf 9298239972726016966702) (lf 14564368595) (lf 14564368595)) (node (lf 16577650871) (lf 108862456250436) (lf 16577650871) (lf 16577650871)) (lf 3277179))) (node (node (node (lf 113261375897743) (lf 963865983540813870) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091067) (lf 6862945487022662680606) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 9372026963314640552008) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 1062927584633323534) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915351) (lf 7600761199080276983824) (lf 52228882915351) (lf 52228882915351)) (node (lf 1468220762355195970) (lf 9372080983420424912926) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1712289) (lf 137449758998536) (lf 1712289) (lf 1712289)) (node (lf 3244331) (lf 1107996566926999620) (lf 3244331) (lf 3244331))) (node (node (lf 129754989985965) (lf 8043483061248158040088) (lf 129754989985965) (lf 129754989985965)) (node (lf 131405532717255) (lf 9371864818334892130348) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 1157560354500165658) (lf 16040714415) (lf 16040714415)) (lf 3318163)) (node (node (lf 65425170161703) (lf 6862963500321660567580) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 9150485880549023481910) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 141303619682372) (lf 2056315) (lf 2056315)) (lf 3539327))) (node (node (node (lf 1482909) (lf 963872580610580538) (lf 1482909) (lf 1482909)) (node (lf 12819325103) (lf 7895990176750040891422) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 9150666037728258162766) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 1044917583901917206) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843072142) (lf 6346436645261274316816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1044953874766045382) (lf 7822239234749645635624) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66528037642281) (lf 1044923633766301710) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 1126035154961088580) (lf 3408193) (lf 3408193))) (node (node (lf 1071953480082833550) (lf 7600878297068635340824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436448841) (lf 7600896323561772761134) (lf 5436448841) (lf 5436448841)) (node (lf 9445818463007429755056) (lf 141303753916452) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3244397)) (node (node (lf 3825655849) (lf 6863008536317934354460) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 9371927874227233570870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084845) (lf 1126008769299300422) (lf 68727732084845) (lf 68727732084845)) (lf 837753098071392280))) (node (node (node (lf 100066162573463) (lf 1144026463994478659) (lf 100066162573463) (lf 100066162573463)) (node (lf 401441) (lf 8855274911780210950174) (lf 401441) (lf 401441)) (node (lf 8523604047) (lf 9372081014206750490710) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 111055641018404) (lf 3326231) (lf 3326231))) (node (node (lf 161631296618535) (lf 7895990169053459496976) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436448843) (lf 9371846801737359360040) (lf 5436448843) (lf 5436448843)) (node (lf 68727060930605) (lf 1044923634303172630) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)) (node (node (lf 11879702697) (lf 8855392002071987912728) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157712302146) (lf 9150512897748741242926) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827109511255) (lf 1157559255793827878) (lf 69827109511255) (lf 69827109511255)) (lf 3211639)) (node (node (lf 4094124059) (lf 9297996768450533867548) (lf 4094124059) (lf 4094124059)) (node (lf 14564384969) (lf 9298086856935755857978) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 1157562557281550418) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 927828389891956766)))) (node (node (node (node (lf 43433863553039) (lf 927836086473351212) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548349) (lf 8855401011470265925660) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 9150512912042392404040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099734106334) (lf 115454224400392) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 102265185861787) (lf 7379382255796850196496) (lf 102265185861787) (lf 102265185861787)) (node (lf 581699) (lf 8855392005370522796062) (lf 581699) (lf 581699)) (node (lf 1827033) (lf 108862456250376) (lf 1827033) (lf 1827033)) (node (lf 3227941) (lf 945864778902454340) (lf 3227941) (lf 3227941))) (node (node (lf 163831125229612) (lf 9298122862643030704144) (lf 163831125229612) (lf 163831125229612)) (node (lf 61028197523471) (lf 9372080988917983051816) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740367253582) (lf 1157536165243994138) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3424597)) (node (node (lf 64325524299827) (lf 9297870667660967264284) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269854716114) (lf 9371765743541136310324) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440295513) (lf 115454224400417) (lf 66528440295513) (lf 66528440295513)) (lf 3391869))) (node (node (node (lf 44533509398537) (lf 1135002771931029550) (lf 44533509398537) (lf 44533509398537)) (node (lf 16980091053) (lf 7895963155152276619294) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 8855365009061525962828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 9076689875064563744782) (lf 3219847) (lf 3219847))) (node (node (lf 52228882882575) (lf 8855139796094808195088) (lf 52228882882575) (lf 52228882882575)) (node (lf 14430052551) (lf 6862972514117985091624) (lf 14430052551) (lf 14430052551)) (node (lf 2023657) (lf 88520215789582) (lf 2023657) (lf 2023657)) (node (lf 3359023) (lf 1071972167417741380) (lf 3359023) (lf 3359023))) (node (node (lf 61026184060967) (lf 7600770210677578252312) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532717199) (lf 9298140892434703007788) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 97867339808804) (lf 62129856946281) (lf 62129856946281)) (lf 3473761)) (node (node (lf 93696104730989123407855638) (lf 9371720694350722990108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 7896134305132256542774) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827243499579) (lf 141304022384708) (lf 69827243499579) (lf 69827243499579)) (lf 774698305241579536))) (node (node (node (lf 116560313417880) (lf 1135009369000796218) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819292319) (lf 8043591150937750011934) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 9372081009808703979598) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 1125982378402545686) (lf 3293453) (lf 3293453))) (node (node (lf 270361) (lf 8855193839290336739344) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 9371765736944066543656) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 1071945231530573838) (lf 16712081641) (lf 16712081641)) (node (lf 3522881) (lf 8707809069770579001418) (lf 3522881) (lf 3522881))) (node (node (lf 1450033) (lf 8855274908481676066840) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 9150422825756193669166) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 141298384797734) (lf 68727329169461) (lf 68727329169461)) (lf 3244399)) (node (node (lf 8120639541) (lf 8043600157037493141532) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 9372062982216054931510) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 1157552661139882058) (lf 68727732019261) (lf 68727732019261)) (lf 711654507528044572))) (node (node (node (lf 117659959279767) (lf 1117005965339246659) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564857) (lf 7600959365160463040542) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 9298276025712291807322) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 909818389160558630) (lf 3522841) (lf 3522841))) (node (node (lf 11745435815) (lf 9297978747454954586128) (lf 11745435815) (lf 11745435815)) (node (lf 5436448837) (lf 9150512894450206359592) (lf 5436448837) (lf 5436448837)) (node (lf 1639371844329504812) (lf 1071945232067444758) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3391821)) (node (node (lf 11879686289) (lf 9298140881439586730008) (lf 11879686289) (lf 11879686289)) (node (lf 119861130461395) (lf 8855392014166615818286) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684415537923153974) (lf 1157562554328760358) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3309943)) (node (node (lf 8254906427) (lf 7896107269240841109532) (lf 8254906427) (lf 8254906427)) (node (lf 16711885013) (lf 8855401027962940342330) (lf 16711885013) (lf 16711885013)) (node (lf 69827243729007) (lf 1157560359734657128) (lf 69827243729007) (lf 69827243729007)) (lf 1080950779504255006))))))
set_option maxRecDepth 524288 in
private def p26776 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ee4112822113793ee64db822d13ed3ede1b482d89f6b0a1425180d49f3f126c7cf83929f67126c30687ab0e713ec607f81189f5f03940574fad82ea04da7d5c4c7068d155e31b85569f531b5c13d4efd89763bf40904a7f868e131c1a44a5394fe007c00e8a5294ff29fc00d8b649f3b3e7413d41cb839e13340e547458caa1d127d3c153099205627d2c64f0f0d3e8e56f82511579118e07284629f43126c1c78f9f8e761c763d0871c8e83194c3a0849a88c7118c0574f9d8daa1eae3d687aa8ce31a043c986709f3713bc2da4f9982fa3e5e11c81328113039c04484b105353e5611c81a69f27046c7c8c4c30229033e07180ce9f1f0ff41b482dc9f1b1a147c5c7610d713cbe1718f2f0245022607380889f13038c12c80ce9f0f009c35386638ef6198a308c62908e618427c2c6290c213e0e3d0868a9f0318bc2a18f7384f61db43b786da8e271c4c7a8c77b0f291c9e3d687269e231d9c383c7ad0e0d369635987538f221d4a31dc1210d6618ec3a98500992b3d9407b463f8c7e317e3a384ba8ce71aa43b0867295d718dc319863118be146462c4ae9882e3c0a570c6370c6a2bac57084d515d11c667a882b48c8f1cdc374463d9b4a12f431e8d270c8e043464a46418e92190478846479b4a131431e8d371ee60a7c31986310b9618dc3238d1f0866348c1d387190d6a18fc35286e701ee3dfc15c47199b4a131431e8d370c6618c42e586471a3e10cc6918f73074e173414f81f5080e18dc78c8cbd067e14ec09d80f70c971ab41bc864b0e313c660a181248c8f369431986310b9a3dcc14f81f50b96101c31b86471e320492323c6370c621ad435d863f0c8e1a9437d80f705ce3dfe09d83130a7518f67b98da50c6618c42e681f5053e18dc31e853b1ef704ec7874f799e8a1a8a31ec63d062618cc31885cb080e17340fa8f73053e18dc7bc86410d6e1be409182e7024e14340978de09ef30a7c7834f19827614ec341c3131e6518f67b9829f1b4a12f426384c50c6618c42e681f50b96101c25884a308660f4c7bc8f7b0c7a0e9c1bc87110e2618fc32086a50dce1a0c07d80f7056e06a40dc8cb519f201fc0588096996b18dc31a8f188c7b101c7bd829f1bfe000431e863f0d4a32d407b4f7d8c961af27bdc6370c6204ec29d8313067e3c0c0a18ce69ef3369431986310b9610cc7b985cd03ea18dc7bb813b028614ec19f8cd49eef0a7c7874f739b4a131c31986310b963dcc1518eef0866371a7b9c6330c6217340fa85cb080e3dcc7874f758002191632386449ee7131c31b86310276050c29d8ccd06260cfc7998dc29ee30b9c7b7cf2f02493db632586ac9ed71ab415c8f638c961baa7a9c2a31e0119863c98660996b043465a4f4d9ea603ea7a4c1b31e9a3d227afc0f71ea31ba439b86aa9b770b1c6dd4bd98c6e18d426c84db17b13c0e1518f029c2b385415c4f1989b2136c6374f03874e3c0615c83791c2b1b9c3c987109b4b18cc3188da50b950aae1558dd38dc618ec31cc639000136de35b80eb0c821a7a6d2cf030c6618c42e681f51b6e37cc77886b70c821d247a88da49b6f18cc31885cd1b6e18d478d82a3080e374c7068f63071636ca6e9c2a303ea3c026dbc6330c623d7a5e0c0011e3203ba321c51d0a322f021bbc6350c660a8c6db837906ee0e841c3856b1ba6064432186c89ba718d431881a90366166470a4db7854618d431986310e221c5c31f86470dce1b2c0c8818f035206cc0ce856d1c2a132c25f85991ba637f41d082b7058e36da7b4c3a71eb93d6e151855d0ab6063c7ad8376978718dc31a863117be2f6428b8bc28e97051409046438c861d2c7b3c2a309753d9625d86a50f261d1a7b1c3771ec31c543218f469ebf0a3414282130b993d76151837903223d6e38b87370d953d660a480fa9e0718cc31884331e0617327abce0f062e37527aac1b31e7712ec79d81909ea71a9431f86c503213d4614e84ba9e9f18dc31a84b50962130416c84f09e9b03ec77986c49e9706c46834f49836606427a3c74b09753d163c8869c9e873cec25d465b8f22196a7a0cefb0df13cfe31a8633073a15aa79dc74b1e731d843644f0383ea101c31b86331e06379479c850b1e76381279eceff02453cee09781230d76191c37d82fd05c93ce66f282a105ea3ca279bc4bf1c1d3c0e0fa8f029e3f15f45cd42e585420b92781cf1f1e061d2278fcf1f09963cd677784ba9e5714fc7954f1f81e20a1414b815509760a840a28f1e9e673c241734f3189760c5c3a68f2d05cd3cbe35d8f2d8e6e1bea6a5cd4b0216377a795c637107612ea794cf0905c93c9e35a863f0d4a03da58ac6370c6a18c458e8b150a322b32784cf090df13c960d480fa9e473c4c37b4f218f221b8a78fc0f10c6a18c414982851bd212ec7778841107a3c7c2bb81d3079220da78fc6350c6220ac420857910793c7615084ba9e37068c2b64f198d3a1e4431c4f1789760ae478ac7471e271e4c3734f118d6e048a787c4bb1dfa0492786c77b0d6d3bde77b81249e1703ec32086a69e131904783c74909752d1631a8633168a2ddc2ae8b789e0b04bc17e8b329e07190435b8ef09e033bc477fc4bb1dfb1adc77dc77b0e913be67788ef781f63bd635a8ef38f261a92778c14502493bbe14f82a11b853bb60a28dfa9dd737cc0a28d6a9dd30d740b884d90a85) (q (ReplayFast.packedGroup 6 0xa5c2ad83eb0bd21e7c3d1864d0c9e1cec38f849b07260bfc59b82e918b60d547a041db851a0a5c09986370c662cdc2898b431aa500ee31986310c6e321c228803b0c9a189c31a8c850f3e076c2798bbb174a08bc2f6855b00ba31a20edc1db0c6218dc1468297027204bc5a041db8c6218dc14682970272354c5a0411b879607242cc40c18c6218dc25a82970532012c493879f0c66321c11784510c6a321431384ab0ab617b4279800f06222cda037c00f166d00ee318863701ba18d46428679007626141f981e5010500ee318863702362e9431a863300763f6402a856b1a0900ee3188637096a0a6414b8f410c6218d431b8c851fbe31cc1f2873b0d2618cc643845101ba189c060826903b604fc0378ab508ea126c01d80c681831e14318863702362e9431a8c851fbe31cc1f28f4f0dae18cc643822f01ba189c146828504f63f642d0857b027e01bc55a82451822064c109808b01813d3e31b863104e605bc58c86310c6a18dc64286271fb23d3c2d24fdf8c6218dc08d8ba50f0a1b5c3198c87045e037431a8c850c4e12d414c829700e201cc55a813f03b6092c13d8fd900aa012c634892707d605bc2d28b191e9f134c7a7411b8cf218c431b8635190a3f7c4c2811b07d6014c63440c18e761a4c31986310c6e321c22880dd0c6a321431384b505320a5c2bd813f00de2ad423a849b0182006401d8047124d046e31886350c6e32140ef8633190e157431387850b4a134c31886350c6e321414b82931fc2046c6d74fe1896a12c416e4fdf83be03741f980828cf71e2433d4fdd8db209ea7edc67b0f1219a202dcc6900b62e92654c4b509620a5c149811905b632a2391c6530e453f6631986310c6e321c31a8c850ab61574634805517493f5e0a38d748d9b1eb43664fc989e60c427c8c78d0cfb1d0c33e4f7982ce151279fcd5f1b660b1c776ceed1add36ce6b181451ba1357e6d981451abd37f66e58ddf062e37ea6d4cb6f16f60abc5c54d9b8c6e18d43188c851876317463a8b9b055e146c6e84bbb8aba2eea592cdfd164a366c1668da89b5f18dc3188f3f09aa36ba79fc6370c623cfc61b4f4f852e0a4c08d4f4b8c6e18cc2864f158936031467ecca10e7119ae33d87890e791946328866a8e6b195439a46918cae1a440624cab8ece32863d686908d8b160c36287930eed311e67e8d8b05260a140e78e07187b06d409f44f1966e18dc3198ca109e2311c6fe850b096212d416c8c3d09e20a5c149811b195537f659282cf1bf932766e78df1074e381a623cca109e212c425a82d90c6e18d43188297052632746cd8da9059a30dc61d84d702362bda278c4b1096a0b6431b8635188e13c261ec6370c6618c461e84f5186d32862608f14968718dc319863119422d0c6434f1b8c6a18cc78d4f418096249a78acb371f923f546558f4109ea3c527a0c6370c6618c464389e5194132ae25a84b105ba18dc31a8631195637e46428c371b5f136c58c4cab896a12c416e86350c6237e46d78cab059e30ec79fc4d715ed2d0e27c8b429e2b18cc31884b505320a5c146804b027224a40088b42994318dc3188ca09bfb0b246e54ca98c6e18d42788631190a261458c8c3709b600246544d779b1e3d2c6bd4ca189ea13ec5a04c47852e0a4c7c84c458caa19ba59bcb371f92279259bcfc90c6218cc6238637188a2cdc27b8d5285630ac478a84ba97bf06cc09f4bdd8b9a380a5e5c4bb1e820b8a3b6c6510ed92ef614b8b9f851a04ca592cca1193a0b1c65446ef8ede1bba480c2970526045a358c6550d6104fe318813f177a12d414c829700962c94480413f827e12d42558310964b18c409f8297051a004409b8b2493cb0a5c14681388ed716dc10c413f8c6218d45ef8633096212ac09f876b07d60fcc5e5895b073e01542b6476b827e18cc318863517be2f8425884ab0ed615642ad839f17951dae7ed84f30c6218d45ef863717ba18cc5f08627096a0a6414b876b13ca11441178adf0bda09cc3cf864d0ed237f23b5c6371fb613cc318863517be2f743138b9f0b4a1e1c327876b1e9e24045e9c17306c215125ddc2290bd92e7e0f281df12b6013c5cf4adf845e11442d285ed0f0a078e3d0879e827f18c431a8bdf027e2b7c0f183730c663f6c5f086271aee2f2c79f8bbb0b4a15745cf8bd31e9e2404001805512b53d3e25a8299052e012a5e9cf4f19512eee318863517be12d425883e507de2f4c5dd82bf05b13cfe318863717ba05c47ed84f30c4e12d414c82970f0e193c3b58dfd8a8a0d8402589009aef156c1f5844b0b4a0e4438e8784827f3cfc09f4b539ef203e209fc6311fae3f64318863517be2eec1f7863717ba0d743198fdb09e62f843138297050a15740ef8dfd0b4a130c25e87871aee3834327876b0a8a04fc0aa8b529fb33f645cf4fd7896a12c42738fd69fb718c431b8bdd0c6a2f7c26a8bbb09ae2b7c26984b509623f5a7ecc6370c663e64286467f8caa19fa7ebc2d71fab0a5c14984cf022d3f4e67c83ad1b953f4604885bd1a75374e6e982a69aa704ac6a94fcf85420b8a7e6ce05028a35c27e5cdd9062e384a7e4c6370c66142a7b0cf6106f13f1e108809e9f8b3d9407d4fc380b202827e0c6330c62172c21b863c9ec71ab47b182b69f7f06c47a64f1d8e923c727dec1271df93eee318848b09713ee627585b4937b) (ReplayFast.packedGroup 6 0x1d3439b86fb05c637b41038d1e805312ac1468299015e128c2208285043218dc31984b5052e04dc1868029007a047402d82d90b7202646078bef09f2378216cc9f100262faa04cc6331fa216e45f7405b825e382a01ec4b509560c3425184410c6600f45948b2b164e3f442dc8dec807b12d4255830d051a0a6405784a30882016c01e8fc9040e37b202dcf4b166602644dc4029896a12ac186828d053202bc2518441050a0864318805b166e195c01482d900793f8642084ba936f2c9c4db800f11cd3f7e3198e131e363e427ecc4b50946132426783449e6b131c79a49e9801a27a27e8c2df007a10647964fc985be00f41038f2c9f5712d42518d0506913e465ad85b916c13d8e3c9819b0d4a3c927a7c12f1c093d2e59385bf16653d0616f84ab0946110425a830d1a76382c782812f164e024c526403d807a34aa59fcb290b762cfa796c2fd1c15030616f84ab0946110415082e505c63c7c06089cd8a3a146c01d40c18c6e030428b8b5d139a16fc04c4f1f9a5e10647094f1b9a5e081c7094d5385423c22699c8f5122e00844674d158bfe37a2620c01d003e296261fc6370c6612d4255850d061a382c17e8c3e953318dc3188a99152a146452a4c3f966e18dc3198c3f0a2e2cc427b8c409a0b12d42518fab196133f6529890899c70a847b84cb18c6e18c414b82850a7613240a94ca981ba07840434c858c5e05c426c854498d305fc0234c5b8a460b8c7968762986f12043124777890e0f4a2bfcb4f1e3e2e1a07ac6a50eba1ddc07a852109ae15fa5ddc1b3040a03ec77a811e974b0dc40c38048848309042fc4b9f86d2115425c4b438c5e150a5a0c1670a8115a62b4845d0bed2bb631981ef0aca16c2493c22f0bd51cd62468267097e189234dc49b19fa031a20ec0dd08de023c03480c3083a1cd434d48fb95da23ec0b3892695db05cc0b28b98956b0e741c149d183ca0fcc335c49b0cd6020a4dfc4cf02a9016e25a84ab052e0a3409b830d00b526167b180f891e33d9407c46f38e9e12ea337c66f0dc21bca462c43507a51e7e25a82970532011a3b5c7710cdb1d0c33644f1977a1dac2784785879201e23b5c4b509563d2c18846d781be07941f980831f221692347c451045e17b405687a70e861a3a346c6370c66133c26084c70a1a35d46b7853f1ae11a2e16c8a2b13f2024c4d042d985b229f40478c0a8cf334bc29f8d268caf00ec3198631146228ac4fc85bd09ea382a32ac1a30331194e19c82f28a27144c10382031b25193632a869a8a2734ec1028d1480b718dc3198b370a26016a2b9cf730a8915b601d86350c62305426b8aec85b302440468ab0818318c406089d083b7081c09140c18c6618c45ce8b931fa22d8a04cc0911a7502261038b6280df03cc6b7405b8c620a5c146813700b6231400988f080b7003c00889be80b335bc6ff81b31b1100ee02d86310c6e00ec51786350c66015c02c857280b701bc3188637096a0a5c14c804b124e016c255828d007628bc05784b1196200e46718089130a001461b830905b20ce4179809900610226318863700760134517405b8c6218dc01d8a2f0c66321c31a8c850ab6157402d406f8c6218dc25a82970532012c4938b9f166e18dc3188011168100ee3188637096a0a6414b804b124e01bc25a803b09560c2201ec2fd1a3d00ee31b8631007600f4634403b8c6218d431b8c85052e0a14146829300760184044898503ca0fcc25a82990096249c3198c8701ba189c258855b0182193433c8785010e169400284d305ba30da01ec6310c6e00f40ed8c7d086a18d431984b109560e7c02e856c83b700ec03086310c6e12c42518299052e0a4c146828503b611ac237846918b62ad463980d706720f6c2668089097e32a20edc03d01160b7c31986310c6e321c117845101ba12d42558297051a02b4344868f0cae194c39787a708360dcc345813716820c440ed468b8c6618c431b8c87045e114431a8c850c4e12c425584f30bda15642ad839f18d1072e149828503950bfe06e82fe87cb03742db82ff883e1cbc32b8689015900f616f803b00c218dc31884a305320a140698ab505fe31f4047846f07ca00f44c2464f8326085a01ec6310c6a18dc64281e507e618cc643822f08a2037431384b505320a5c056868b0c9a19e439d8087093600f47a043e58c6218dc14284a30076018414c80d3156a11bc0478633190e08bc22880dd051a3f640568d330d12195c397841f0b6e16f46088f1b042d0bfe31986310c6e321c117845101ba189c25a84ab05fe0f944c28fd9015a1a3c27886530f4e3f242f643e585fe18c431b8285094600ec030829901a62ad43198c870c6a3214255806500c631cc09f864f07ca31a41bd85cd087d0f960f283f3045e114406e86350c66189c1498285070e156c69980ad0ae6068c34583e5039d193e01d86310c6e0a1425180610532034c55a806300ca18d464283f305fe101c3198c87045e114406e81f50dae31a42ad8d33015a15cc0d1868d1a2a193c7ae871f07210bfe3188637050a128c01d80610532034c55a828d016e0234608879f18d21dac17f479f8c6218dc36b805313091b5e3188637050a128c01d80610532034c55a84b100ca018c639813f06f6165c1eb43e58c9a15d43c285a085ff18cc3188637190e08bc22880dd0c6a321431384b50532))) (q (ReplayFast.packedGroup 6 0x320c6d9875d0cf20c540a289cd0bfe33ac348c3ad189d0c5604586370c66189c6478d751a0204f40a081b9075a04fc5e78bd1177e18042dc8315179a150c04e87670d22299a3aec631051a0a1410a875d028a27342ff8d5b040a2fe23aecd751b1a34040d98205075a2eaa37cc0c9006d0b8e0608297050a055455e82a105c61be468a8297050a03040aa8293051a08540e684150eb934ee26b890115a11d766ba8d8d036608145a346f981820a5c1428155157a0b8c37c82a11c1e1d7468acd1505423c246b8475d854218dc3188293051a0a1410a81cd1b1e08145b18b5d168e145c29f8b2b137d1be66ff84151bf510663c9875c85c7030414b828502aa2af415086370c663bb46418d3b083227342ff803b0a7e12ec7e6874d0a161cdc17a86fb05c5106614b828502aa18dc3198f1d0ef61adc37c8d71083207d409181270a1a3d3a6b8c2a1080e2d3c18982e69a7703046418eed052e0a140aa8abd05260a3410a81cd120234ec6ba8d5b0bfe08142b64d3b8c6e18d40a28d8d036608145d78bb109ae2b4a641ce0f028a35ea55ec2a10c6a18c425a84a31c2635fc70c8145157a13041a28dd91f962ddc5bd85790aee2cde7b580fa957b384c6bf814505422af468a8e191afe0a8459b8d92957b380c6bf8145054218dc319840712022af45a7831305ce1bdc37d87930e6e1d7435d8523024214fc6414b4f806e027433c4abd9c3235fc31b863505260a146c981cd03662d3c5a684d71579316e31a8631096a12c414b828519d23eac6708ce702b217fc01d8bb3028a27346628c5d0986133c66c84d505ae308a5d9c03b0c6a18c45cd8b7b062e33342608cd909ae3f5456840c1897a13242638eef018204ec5d98c5b1acd325626a8b0e98b7352c64a4bb3818204ec2638eef1a0a131426484bd18b62ecc7874d1f8962128c1c280a701920f6a5d9c6411672240431b863303ea081433c8d5b1b1212ec3a3874d0e921e4c39b877b0d4a1bec35b80fb05ca048417a8bb30a1626fa68acc3f0831320e093850d1c15316e26384c91afe131470c8eef166e364c33c8c3f83ea3c3a33cc293050a19e259bc1b31f8903062638eef1a0a131426484bd0c6e18c429d8313018237a46e18b371e2e0e841d383851bb52cde6f68de91ace101c59b8d4b0f2b12ec3a387490f261dec37386a50f2a0ae407c857d0b892cde149828503ea08146c286798332066c0e980c905c3015c04f40c18c6e18c429d8313098e3bbc26484bd01820b8433c8b2b12022cdc25d87470e9a1d243c987370ef61b9c37d86b705ce0b8c091841316722ecc6e78df1070a2fbe1d082b8976718dc31a863309f613e45c6cc83162e136c61a4b39896a12c416b4b37823a3cf2595c6370c66142c28682f5024e3cba4f2c6370c6612ec3a687490e6e1dec37d86b705c6048c27d84f9181d26fe6b88e070366362a346cbad0b722eca33cc6411e65195e1d38d868c8316fc278441985260a140cd80a70192074a170c4c71dde101c799411d825e37e2060c6370c663c2417182f50a163cb2014c029007b12ac2518441051a0a1410c8633007a03046f68d1f040e04746ef82e11f2213c2170cde5052e0a140aa80ff099a34542b6411d9bca12fc20a8de8818300f41468285043218dc319829705420b8408e850b0a1a0bd4231812702421aec39b86fb05c60b940608f1f0832055418b84cf1a350476170803d0956128c220828d050a086431b82970c82130426784cb02aa13c47ef85ff1c0e37fc69b853f040e0472320c2e1054200f425184b5068a3c3c78d82071a56346c18b82d90cf212fc69b84158bfe13c2170c2a1007a0a3414282190c6e18cc14b82e11c16142c28682f508c6049c09086bb0e6e1bec17180c1137e3f2a170c03d1c260a3414282190c6e0a5c17081250d761cdc37d84150982133c70181550a7e2d7220ac2a10c6e18cc25a84a3068a3f2c5fb8bf309ea0b8a170c03d1c2634ec25584a3088218dc31a8299052e0a1417084c1099e132c70181551c3214fc5c6803b172a024c2bb857914b62e145a6807501a50b8670986350c6212d425884a3052e0a141a28fcb05b214fc70184c3097e055470c8b7716f62dcc2bb857901262dc45a48a5500ea0f6a16cc2a10c6e18cc2918c5b18b21d7427d87930d6a048201ec4c71dde00f46f68d1f00b7081c787403d898e3bbc31b863300b612ac2518441098e3bbc01e8f0f040e34ac25d8749015f1dec35b8099825e048201ec6370c6600f402dcfbd0a1900f67878e0b098e37642648d7f1a761314146828504320a4c2898fbd1e1200f420a8df703360e140d481d3074201d407d86ab0e6e1ba415c828d050a08641708f40807b3c1417a82e4805304ec1468285043218dc319802900b60a8401e850b05ea118c78480c080b712ac25184411bda347c6f28207028a27346b38fd9013100f601484ab094611041468285043218dc25a89e5007a016c0578145139a02641a28fd90d1a344408ec419180902be31b86331c0a3c7c5948c0509ee302204cc6330c622fc45fc85b917ed016e31b8f1b023a081c0a28d2b1a22130c2678fd90cf2346c18b8b38807b27940148e13028a35fc2678fd91f9630fa014c13b0c6e18c429d8d050c6600a42868127007a190479a403d8c6e18cc682813b0c6214ec014850b05ea0c4c2638eef0976) (q (ReplayFast.packedGroup 6 0x130c25f8691840e331467381450bfe2d8a33cc4c9098a00a4348833f05e61e5462e8679013a2ed25ecc29f176f0e9c7b04bb5853212d414b804b00612b6e31b863515b62f645da84d7176d330639b871706f1317625e84c7067e1e5459c84c9120218dc318853b02760a341428219033606a462e8d7f1a22358c1038f7698bb0a341428219098e12f45698c5b1bb2346c1038d1515c1316e14f8fc495a7380c69382071ded1e5619f82f3080e132426384c5097a0a4c1468285042a07343ca843518b62eac5698ceb1afe35ec6b18d5b036a3302569c4bd09921314263840718b60a1414981cd16362b4c62e8dd9040a360a62ec4bd09921314263840718b618dc318853b02763174660c4c5098e12c425183d309920a1414981cd0c6604fc56982050b76363c6c383a717a1317614f8e191b2637dc0d983a70c9603ea62dce031bfe372c02c8d891bde08147b4479589920a142628293039a0a3410a86370c6214ec09d84c7097a144c3ca8ad318b63ddc6b14ad3899212f431b8635175e2ec426b890115a5316e26384c5099212f44808b3915c2042c6ab81b31a812c6e6bb81b3037233b2478ce191e92364a3cacd6f00b23d346c446918992131c26284bd19d233646628ccd19620a7c18988f10d22131c666829f098a339c2648cc5097a336431a8633033607d420989e5187a2c7456d8579163616e43ca4adb8c6e18d456c8adb09aa2b5261ec4c7097a2ce24f2c4c9097a2402478c29f198a339c67486370c6a0a4c1468285042a331c0e681b3040a2ebc5d8813f09ae13542bb89848d2306a4478841382163302170c1a91f890306170819880bb065c028c05100ed00a601486370c66030402e8cd11bda379420984c3099e13347ec8ddf1dde37a42ff803b0a7e378428681270d22279408184bb0e921dec35b811f03ea08140cd8d8493cb37a46e186310962128c37c8cf307b60eb45c546919bd2370c31884b1094604ec4e686f919e60f6c34844138182379431b8635052e0a140aa8d67028a104c25f84cb1bbe240459c8d4b15822b2c26a8acc882703046f28d67028a0a5c14281551bda18d43188de90bfe00ec5cd82d9098234ec6ef42d9896a12c42518293050a0d1437c83db03a615fa02ec029018212d42518297050a0b6425f84cd099605541a2841300ba31744808b3913ca31b46fe8c5b062e358c61e81f5024a1ad43c986a51aab03dc68ac10b1a8d30f626586370c66066c2cb8c3d0a2e2d742dd8b9698b7132c2668dd11aea316c0fa81250d6a1e4c3528cdd987e03da636c2a10c6618c45bd8b790b7616e47b84c5d852e0a1406084cd02aa12d425184cb068a1be425f82a1051a085459c89e516ca30ac55e83171ac633c46c182051f7d30ae25a84a3068a37f452acd89040a2d5a02ec4bf099a132c2098297050a055415086370c6a3bb46d9875d1856240459c805d139a29543a3c51915fa315c26d8c1c80bb12fc2668eed054235d402e81a909761d1c3c986a5187e03e202ec6f918b6132c31a86310962128c2cc819700ba0f5257fcafd15fe1354577405d806e027402e8382963b18d43188daf1639316e2668d75097e132c59c89010c66066c2cb8c3d187e2b842dd8b0118a20abc57a4c3f82163552615c4cd0eba12fc7768297050a055437c84cb0c6e0a3410a890116722d940a289cd1ab62954102851917e52d966ba8d011b1a0814595c1b11e751d7670981451afd104e14b828502aa0a8431b86330c6233a46708cd9198a33340a2831716f62de45ba85bb05c714fc5958cdc85b30a8401480c118b60b8c26184cf1fb21d7416c8413020603fc5b28c3f0335308e2ff852496cb18c425884a3051a0a1410a8bab07b62d945758b4b0bfe15b41028d8319da0c5c3484b659f962d946c94bab8192027c026807696cb376425884a307b6342c1d681b5177d104e7ec84cf098618c425884a305260a1437c803707b615fc0e781011672279420985ff16f630f46fe49e59c063f2c55e457f8c6a18c42bf42d98eba133c26182a11c3237fc7ab8e0f13ca2ce455e8103033607d45958e070a7e0b6255ec6370c6a2ddc5ba84d516c91d7626784c30c6a18c425884a302761be401b83db0eba2af45d58b39082627342ff8c5d0076313c61184d51fa5104e26784c30c6e18d46fd8dd11a020eb468a809d070a37cc2098c2b18d613546364d15899e18dc31a819b020230f462885bb17fe300426b8ae098a318cc5888cb5186130f66d78d9a975718d4318828d050a08540e58b4b139a17fc09f8c5d0af6313a5a5cdd11a0236341d68205036a2eaa575cdfb19f236242ff8c3c957b133c09d86f90eba128c25883db006e130c15086371bfe3d5c70789e516722af40fa809d16560e147038df50a7e104c6284abd95d618dc0cd810114aa14642dd8bf294ab18d43188daf18b92796150828d050a08546c7820516562794703475d894612c41ed86370c62384c70c8dd91f96342c1d68315989e146462542e38052030462d86350c6212d425884a3052e0a4c1428155157a0b8c26984c1068a1be41ed81d3062a1d742bfc57f14aa15e42bb8b4a94ab18c431a857f027e15ec5c5475d85260a1437c81d3094612c41ed86330c623d5c6838b4916f62de45b88d770b7201a433c8b73013a295218ac293050a0a5c0aa86f903a6128c25883db0c62) (ReplayFast.packedGroup 6 0xa1410a80890cf200a431b8631096a128c14b8155035a1a4436084f10b2e072c0268cc50696331c0a2820516c62d7428b8b5689e300a433c8089051a0a1410a829702aa06b434886c1097e0ddc31b863509e219045af8b5d09ae240455f46418c6e18cc320820511e216ec5cb8b910a2e14fc5bc8d8b05d2142a278c6310c6a1b042cc80290cf202241468285042a0a5c0aa81ad0d2218dc31984b1094605146628d5b040a13c428c8c0f0b72301421a8bab07a90dde31a86330c6236246b78eed040a2d8c5b08b5f0b722d6c21a8def1eb60dda360c0290cf202241468285042a0a5c0aa8691035a0a4c0e686c1082a363c10289bf0a851b0633c841519051a460d68ce91afe1d746ec8d930d8212fc5748691097e380c31b86350c6216641d08b55169a06c45d58d0a96ab0a7c31b86330a2e14fc15c8e0b0dca142c3c882f51b7e1b8c16382a695d3380c478c6350c6212d4258803b1736135416b8b6e8d8312c42518293050a073470c857f07a60b2e21a8d1e835b33847098dd1053e06b416586918b2e072c026c0c9013e013403c42cb97562d920d6c293050a07345d58b4a811319e414682850432022434884cd17de06b436088f1040e18dc31a82cb0336040c0808b5f16ba135c55f42cb899a133c16548f18c6e18cc14b828d1a6e17fc01d853f1a561b0e099850c8d83133426784d30c6a12c42518dd11c1e3c6c59c819b038a04041ed8d010ada2b841d68baf09ae30020d6cbef0d2213342678089051a0a1410c86790a2606b43618f770d811b0e7bb8dd0835b1a442668bef0a26133c044828d050a08640d682cb85961b0626986350c6212d42588dd50bfe23c2165c4d30c6e12d42588ae90bfe14646dd82d717c906b63488513099e19e46e88d8d053e2d5433c8d8d0d22133c6e8829f099a383c647851317de03c404484d3051a0a1410c8ae90c062fa40b3814b0d861b04370876f0ee61b6c59c81670c0618d43198627174e06b42bc827b18262f9c2ef82cb16812e9e5d884d5174d2d2e70784b109460f6c5a54bef8d2202241468285043219e47098bf317dd2ebe31b86350962128c60685790aee2ebc5ff81c507b52fce2678dd9099a386431b86350962128c5f9819b0206071408083db1a160eb4563cb87158e135c5c24bf3899e37642668e19139a066c0e28d0b075a2d1a5f7c4cf1bb20a7c2668e19051a0a1410c85131b262ba45f485191e1d2fa631b8635181a15e479d4ae989a618d431884b5096223c601d8be918291a4604484d3051a0a1410c86790c6e18d414b829302aa1a4426588f115d2066c0d48bf317de19e40448691099623c4574828d050a08640cd81a917e6128c14c81c901a6165c31b8db3187e05142788ceb0a322ffc53b83a900ca35ac4af838100aa066261fcd7509a6240459c8c3f15c12fce78d82071a22346c0a28c5a95d319e40448297050a0554269828d043218dc31a82930a262ba45f7cb5f16ba135c08b8abe95d3144c33c8691099636cc14f8ae903522fbc0a28f3b1ab52fbe79d8d8c95d31a4426586791b66144c04488f109a60a341428219005218dc57484f10a322ce479f8be497d3135416b8be89753273431b863117e614645fc4ae98c6218d42cc83a1053e12ac2518d2f16ca0f2c21f8eeb05e6105c1bc83131c2923c614b828502aa0a3410c86370c66384c6bf875d11e2144c0cd81a901f61ab435286d30f261d3c35a8121024e14347958e0a91e318dc31a8b5f16ba3bc426b8f268d230a5c142867902aa0224269828d043200a431884d111e233a46708691197923c614c84b5052e04f619c88f081130a3414282190cf200a431884b10946022426184cf099a380c6fd8d271bfe372c2ff820715d204f40cd81c507b633e41d68c02827b372c14f8d27040e362409e8b5583523cea574c207062627341798125080e1e5635e85c50da61e6a09ec6310c6a37fc6fd85ff182a2d546e54089851a0a1410c86790c6e18d4318829702aa022425f84cb1c0637ec6938eed1ade372c103812515a60a7c5b18b5d0d6a06a428b87930b321b9c5f74089852e0a1433c81550f2a0a3410c80290c6204f462e8ced09822ea45748cf31aea34440448d7a99e70c4c31a86311a2a066c0d48d3b16c62d7c2ff85771ba233cc5ac4d3b9e3617fc2928f0b0ebd345669b8207024a3d8c35a4bed8352066a574cc831b662ba420a8d7495d3320c189828d050a08640a28d2f1e362ba46f98bed19e60e125f6c3130c6e18d431982e90a1613c47e68b470aee304c5f684f5181933ce14f83a11e2d33b63188dfb1a4e3bb46ff80898bfe022262ecd7f1c061d742608dd9053e0b840cd4ba9853212d414b88f1809600ca09ec297050a19e40aa828d043200a416f86350c620a4c0e6851318ba1304478813d062626fc6418db3175235d42ff8c1516ab04fc2bd8b47853e3c5a4dfc2850526073431b86330c622d8c5b08b5d168e16e45ad82e90a162d5427a89be9753320c6d98145053e3d546c6413d850a0a4c0e686310a86320c09e8d750bfe27345fc45438c6e18d43188b5716c62d7c5ae8b470af2145c707413d850a0a4c0e686370c4e320c0a2813d1b1a06cc09f8baf175218041a985431e220c9a478cd7f0eba23c262ec285052607347768059168d1e561468285043219e4318829719d233840ac8cd9197a)))) (q (q (ReplayFast.packedGroup 6 0x18c431985cd042218f426385cb080e07d47778d67097618dc318874d0e921cdc3bd86fb0d6e0b9c7bf81248113131c25e86310c66172c20385cd03ea12c42518293051a0a140e68213013a10dc59c890107a6022456d807f01eb2c6c6758d77036a356a044cd891b9637fc02c8f691bdd017631886330052172c20385cd03ea0a5c149828502a63314673863d1f8210e41088cd519a23eac68281cd198e33840d98f5d028a2ecc2bb8bc2809b18dc59c89010dd21b0428c8050805b1b0431b8635005a16ec5708c0d09b62f92016c6370c6a18cc5c640298cf200a425884a30112013402e84c3099e133401681a90206071408083db09e22ce407a82cb08261a4436085b90bfe1b8c6284413894612c41ed86311b9637fc67c829f0bfe0eb401d8b8b0b06146c3bf864705710b2e25184b107b637446fd8e0f1be60a7c36083a7082503d625184b107b618dc7098dd91c06386468586c1075a2d54028cb0d196a30b2016c05d099a133c2618089009a19e4014819b032e07d407a8b39028203fc02884f111e20b2c320802d080e195c348c6910d8217fc371cdf51a0e0ea46ea46c18c6a18c401d8daf163a136461d46918c6e1b042ff8dd51bea0a7c1bc87110f261b9c15c82b70a2e32d458646579b9637fc67c8def053e17fc1d68656805b0bcc01680570141195e2e2871306f1190631a8dd11bf6383c6f98adb074e1b0431fc579161e32d461742cb899a133c26186370c6a384c6ec8e031c322b6c6fb83a70d822d542bc8c6e80a312c425183db019201420a0c297052604167c9810481eb017426684cf011219e40148631096a12c42518297050a33a4670815919ce0d2c66685ff05e610d466a83d3074e15fc4e68c4e80bb01340448679005218c414b828502aa017426084cb059633a46708cd9198a339c0a081450bfe06a4420863f01e90b2e2658339169e0bca0a0c4cb098218d43188ce119b2331467381450bfe15fc01d8b9b057e13545b7405d852e0a1433c8155011201340148141097e0b2c4808b3900ba06a40e4859709e21a4432086570dc61ba46b18dc705463f12374c75d0c6e18c446286e906260abc6d4851716d1231667583a91ad51ba614f80fb0d561ab439b86d30dd21d9415a852309aa136458a475d8c6e18d456346e38c6e18cc3188dcb19f237bc1d48b8b170a2e2428b85bb0239195e25f8dd11bf6195c6f946419bb2342c32083a91bed1a4625f8b3912023bb46d9875d1dd60a7c32b8145139a33ac1d482b90d82314437385b90f261c441bc4657853e12fc59c89011a020ea4360841398a216e47b0405d897e2ce44808297050a055431b86350c6212c42518599033601741d081f507aa10d417982f10626190432b8691023a1b0c2098b948d87135c26c8b6a823b18dc3198dcb053e0ae437387930d6a047c093850d02391a46319863115a22b3c2dc8ac88caf0c4c6d9829f05721b943c886e31b660a7c17a8d5f1e7e0a9a320c6370c6a384c3ae8dd91c062ba45aa8415972a2b2c209c4db16d10b2e25a84a319c233141a58ccd028a0bcc14f8407086a335416581a9039203ec65c86ab07523302165ccd5199a0a7c25f8cd90c6a18c42cc83a10c96104c07b4141852e0a1433c8155011200a414c84b5052605040e982cb0192012c01742cb8c6212d425884a319d233846628ce7069633340a285ff05e610d466a81ad87a60e9c5c54141852e0a1433c81550112013401486370c6618c425884a3033606b4165805d07b6050420a857f1baa341c14f84f11bea0ea45c58b851712145c2dc8f0089e310d41c24415990636cc4e68145053e33ac1d68f168283128c25883db011618dc3198627191e37446ba8e0f053e34042bf83ad0372050409f8bcf17a218042dc8bcd086a02746f98a6706f2031438886990f261d0c37386a50ee20adc77480f8859712d425884a319c23314673834b028a15fc46282f2835b12c42518ce90eba38642bf83db00bb032402e404d811219e40148299096a0a5c1498285009a133c2658155039a06b409e8285052607346708cc519ce331c2ff8bde835b132c26784b1094633a43ae8e19067215fc17986f9086a0f5a026c28d050a08540448679005218c414981ad099a13c420a8103039e01346708ce7198e2afc2ff820516c5013625884a305960f4c0264415805219e4044828d050a08540d684f1099a130c25884a30d221b0c20a82cb07a623c4575864101fe2b942ff856d0d82081432b8d8295cb12c425183d30c6e18d46ea8d8f1bea341c10283a918022b9426b8bfe8c8312c425183d30afe19046ea8df51a0e0ea45ac4415882a339a361c0290cf202241468285042a06b42788691099a130c31b84b109462afc16583d311e22bac36185ff0a3237546c78df51a0e08141d48bfe8d87133431b8633052e0a3401d853f0d86311a575caeb1bfd2afe25a84a30696331c1028ba88d23133425884a319c22d2c16583d311e113c626684b109460a4c1428ce91c26364c16583d309e201340e744f19bb2133470c82cb1bee0e9c25884a307a6130c70184f10afe03fc36088f116aa1a42478c0c900fd1b0631a8631007631d426b8b1289e3386409d84f10a322eac348ce191bb218dc25884a307b6342c1d681b5179d13c631b8633007604fc29f81b51c16342c28580c90df20ba405341ad851a) (q (ReplayFast.packedGroup 6 0x85410984390b9503fe31a80ff15c1190e57184d717e910566ec84151c310dd63218d7a839712f431b86310afe14ec6ea8d7b1bfe0c4c1ba406f9b9637fc1d38dee809300a403784c5097e0b8c02483a10b2e066c48081f50386072c31fcd63063e35d20e5c4a3096a00a400c834b062a0bcc20381cb1b96371c151864b1aa9072e014829f063e37cc6fd864b19b9070e01482e300320a1414b815b094612d41a586370c6a2dd45bb8ac309ae0472024c02900de13141718019050a0a5c0ad84a3096a0d2c25f86350c6618c414c85990352072406b80490c7e03ec35686a50da61e4c3a786b50cf217340e581c30c8d072e31b86350c6618c45ba8b7b16ee2de45ab85bb1bb2380c26a81ca8cf300a40fa8f1883870c7c0e14645851a0a1431e82188c7f23146b1404980320a6425a829716e2295c00e804911ed0c5631f83151ba101be01480190c6618c425a84a3052e0a140378dd51af60a7c0a986450696383c18f865704231734108863c8caf18cc014814316f218c45bd8e190b763bfc78c4645805235ec0a18297050a00640a98635097a37fc61e8901020b04143618acd09aa2b021bac29f0c6e18d45c28b870572135c7af406f8962128c1e98029003218dc31984b5052e0a140a9806f06960b8c2bf81a906ea104c3218f590d5a1a9436987930e9e1ad409081270a1a3274322831f0c8f3d9c6e346458c6e18cc5ba84f716f10dd62bf81a9094612d40148019069618dc31a86330c622dc441b8b8517162e245c385171aea37446f980fb06321aac6f2873705e61c5c2038375070e156c2b58e0c85c7050c7eb406f8052006425884a307a612f46588313187a01bc0d4890105c6190c0a180fb0d4a1e4c35a86370c662ef42868c9d024204b46a683a71a8d190e6b183a71ad50b8e02880f58052372c6b786410595014631a805101e901be61e84bd052e0a14014801902a615fc4f2864115b60b8c0374641828635ba31fc31b063e370a20ac3a71bed104e6e883a71be5014631a8051196a32521d5ca8916d6006c489431586323792171c6350d8215e42be841280df18d431882e30d8201bc57b42e38af215f461742b58f261b9c14f82b481eb014461784d715e1022626582850526073426084c7057e0f2407a808915b62baa09fc5ff027e1b046b781b919f10b2e14f8b3683970a7c38c80fa838737cc1d48d0083631dec3af413d8f221a7407541058c6e18d420a40899afe380c0448ada81ff135c5f340899b2606c4685405d89760004322874c809b18dc318831516e100a60148297050a017426284cd02aa022426284bf099a132c07f86310c661734108863d1aea358c6b78189020a06a40e48597118a0132082c4bf09962ce42668d6f12021b046b185750c6216dc31a86270962128c2cc8adb07420f54126806103861b4437087b70c1a11dc5a340ff8c6218cc2e682110c7a35d46b18d6f0b96101c0fa86370c6a12d42518433068a359c4808b39062e1b043a38ce281130a5c142805d099a13140aa84cb097e18c431980290b9a07d42e58635096a12c4251828d042610e421b834501121be40e583d50b31022625a84a3068a3bbc31b8cc519b233846668cd1028a0c5c1718b7480bb00a402e84c9099e022416584cf0962128c32183d30c6218cc26484c30b96101c31a8b390c8e19040828313027a0eac08180ff0d822b6c2be863e882732d458743ab899e05040e281010cae104c6e383ab19e1195e360875d0a320142209c3a7075a33d2028c63700a104f63188633099e130c2e584071b963c0c6f741058986133c59c86310c66173410885cb080e07d431b8635020a04ec08180ff027a372c6f7829f074e104a320c6310c6617342e584070992133c10886430c8e130c59c84a3095610f431b8297051a37fc6ea864105d2142c6dd8e070a7e30d460c84fb026e2cba320c6310c66173410884cf1baa0a7c0fa86408c8f383c6e88bd91be501fe0e2807e8c8718c431985cd0422133c26485cb03ea12d425184331dde0d14320cf7b02090de66ef8dfd19c5041614c84a3052e0a4c142803701a6071408242cb8c6218cc2e5840719ce3384666829f059633442198bb719a90b2e14f86310c66172c2038f308113017426784c90c6218cc01485cb080e17340fa84b509460a3414282130872027421b8345176a022209ecadb0d8215f42bc8c6f0a2e3132044c4b109460f4c25a83450c6a18c46738ce1199a331c6688cd5062e0e9c6268c4f0af23d7202ec6310c6600a42e585cd053212d425584a3052e0a1402e808902aa0b2c1bc82110c8204f421e46418c6218cc2e682110c7a172c20384331ace0a8434184c1053212d425884a3050a00dc06983c905ba0b0a1bcc4c1052e0a140aa8293051a0734109809d006e240415e82c111e203d456d8eed05b315fc6ff42cb8c6218cc2e685cb080e022416581f505b2084431e8d7b1ac60a7c3208d67086635ac1d383790e2a1d8435c8125139a3c0a320c29f1e610b6614b828502aa18dc25a84a305260a340e6821308720d1437c80f5027e190c16c8b491eae37a2165c1f505260a146ba8e0f0c7a3f041088df3039a36340d98f5d07420eac4788d00811318c431985cb080e17340fa8637098e0224108863d1af6358c165829f08660cfc6b5853b074e04ec209c3790e2a1d8435c81248597) (ReplayFast.packedGroup 6 0x37a46368e1880e7128c25a802900320d2c31a8b770c4e0a4c1428575020203040d581d301ea2dc4030819300e62d1436b8950807b00a402482e3094612d400c834b052e0a140a986330c620a3401e806f0236086425f819b035204745bd8b7916ae03d42dd8e18823b00a4171863f01f61a943c986b5023a376418f8e12823b047478d8207063e346a08ec2e3024903d6319863116f62de45ab81ab0b7635fc1658dd8807b00a402482e3007618cc3188315007a17342e58fc103ea101c6718d66807b00a402482e30079012601d802d052e0a14014801902a618dc31884bd0a7634146b78641062601bc02484f1074203d408e8141835207d40cd40498c8a2fb4569402d852e0a14014801902a600ec149828d009200b407f82e3020a050415e84cb1af607346c78fc1042a084470c4141852e0a14014801902a6012401680ff05c604142698b3881ff0a5c14280290032054c31b8631098a14ec6828d7b1b1e191c03781431c3208144df402d89a60a5c14280290032054c25a84b1005a131c07f402d80760a5c14280290032054c25a84a3005a05041a582e306ea0b820a0c04909a60a5c14280290032054c2628d7b02860502016c4d3052e0a14014801902a600b4171811a805b00a400c8d0500de00b2024c4d3052e0a14014801902a612d42588049196203fe17182dc80930a5c14280290032054c7d58049098e0af41718104809301bc01d857509a60a5c14280290032054c25884a3005a13c421a83db07062ce4082804901fe01d47e140ff8076134c59c86c1086a2b6c2bc8b250c6a18cc61c85b9186500b62698297050a00a400c815305320a347da821916720414024879f005901260a18d7e805b041431a802d01fe135426c804881ff00b436086350c6603fc1d54413899e130c59c40ff81fe135c2dd8af4874b16742c041af8c6e06bc1d284db09ae30721d2c6370c6a315c26c8c1e874700a418a8eef00763f0431a863109a2372c6fd8e031bbe16e417386f70f261b9c35282b91eb20e840d485988237128c25a802900320d2c14c8fb5007618d431884d1167204146fd81c31a4e2a64059811b19f10dde25e8f36827f1304263803b0afe0afc1e481051bf604fc7014375862a072e21a82f282032d24060c6350c622dec2bc8b7680df00ec31986310866172a028c7610ef901363b087968093291400d88e0807700ec02484cf0982240201dc0290092133c26382e3009a0064142829702b6132c260806f018200ec0e58dff05c20c6c6f482f300a20402108c2050a85072e02484c1099e132c0148019050a0a5c263815b009a0b8c03780c1042200ee31a86311ade35ec17081cb0075040603780290092133c26382e300320a1414b815b0996130425a84b1020208446ff82dd85ba0412170c6370c6a2b0c5bb84d716e90846060806f0052012426784c705c601341d08019050a0a5c0ad86310afe06a47ac86ad0da61d3c0d58fe1039718dc31a85770a2e2e520d5c6350c622dec2bb8b76820318d43188d6f1af635fc2ff803b80762e6c26b8ad0818301bc0148049099e131c171804d07420064142829702b6132c26086330c620c4c15e81051ade37fc2bf81a901f61ab435286d30f261d9435a85251e3217fc0fa8bdc80df00a402484cf098e0b8c02683a100320a1414b815b0996383c6ba8df30afe0a8c170404d8092133c14b84c10526045c0264051887218f2026c0290092133c26382e300320a1414b815b099613043198631096212ac251805105820afc1eb81051ade37ec6ff804d0636377c179806f0b9a380c21f8377033601d4060406f880e07d43228f1908721af470186d30bfe1e6c2e2404d899613046ff84c71bf6133c6b7802900320a1414b815b0c6a18cc318829316f62ddc2ff85791c0601345a44051805200642678285052e131c0ad84cb098218cc318829317161d746b78dfb1bfe17fc2bf8e03009b08440e640498052006425884a3052e0a1402484c3099213341e98159009a01bc0d5814700a20c7c6ea857f0202050659c810480a300a402484c9099a01340d58147098601bc14b82850032056425184b5069612c416d8abc809b00a402484c90946006425884cd07a60a5c1428159009a04040a0404d894612d4014801909920d2c02684c300a2070a026c4cd0992130c31b86350c62312c6278c4d009a383c6fd857909ae2efc0808afa8387372c18f8dfa8357104c70740498052006431a86330c6212d42518297050a01240d584c5097e0d2c0ad82e3039617340fa8647062a2ce448081c3157a0e846b78d890b3206a47a641cb805206ac26282e300320a1414b815b009212fc146821503962ce448081051c060ddc61541cb851a0a140248215005206ac26282e300320a5c0ad84a3096a0d2c2558513087e2d5c1798314820b18d408241af8c6e18d457f41ab809200a400c86350c62189c25a84b109460a5c149828507a607340e584d10696056c26982e30afe37546bd8d8f1bea383c14f831f16e22d245bd8b7707460e940d581af0cae168c2db87870c1a1e243d841cb80920a1414981cd0962128c1e98029003218cc318829702a6341465886470b9a072c20a8375028615fc4df82051b1d072e024802900320a5c1428153097a0a4c0e684b109460f4c0e586410232014659c80508c8f18cc318828d050a))) (q (ReplayFast.packedGroup 6 0x308a338c0b3012e19c40364745886a0bc2356c6ad004d1d0e5398a6100ce24ea39fc5b914f91cf61ce83808e77051c35242b18aee0ac235ec6bd0a011ce608580f68e6f0c4c16546a58d4a3f3a39acc7f0b76301a154cf2105511cc605980268e5f1e540924729858e374a38fc14501ed1c666db81228e2f078c25a41a7834e06845d1471596b616ec5c84643840a03d22f0c1670c861d9c3b887730f5604043a085e10c1d0ad67e782b50ded1c4e3b687b28cd319a433d80868e2314e414b470f83d60a4a139c0e109361344328867b008209cc0434235846a3eba386c17b05c51c0e13180d48dff10dc1c146fb8332065c0fa81a91df11be60bc804a8de3079c0e746ed84063d22374ccf919ee0a6a373c01f00811b8e0dc80f88dc310dc1c246df836a064236ec23902ea0a6a36dc19b1d311b666918d2105351b5e1948f1116851b561b585568d530604171405180a21aa2369c5e5088a04f2368cf9d0c1d07b60f68118875b0db41d646a58d4a1bf2367cf7d0ec91b262678e808d8717442e6826108291b062e985cb046e0af20eac1eb051907460ea827f03a10e6e1cd83828d7f174415e827d052d1af63a986388d6f3a040a18e348d5f354c7e746ad80761aea352cf7d02411a760f2813c8d3304240754691837203ea347c62504f51a1e79182e68d0b050c07d468387f20a3233cc143024106367ba86cb0319082e105820f053519de1b08f80821f043c075465f9e0e18e47868f45024603bc0fa865e8aa300e47838551002d19d60e2819a8ccf1d043da466598be3c4c15b465f833a066232ec319057119662a086578eda126a325c0df13a11076223841c8c9318ac56f46318c621cd2323c0dd0d1d19161f68ca88c8718bc5a0464185423cba31fc62b124d18f63178f788c6b18d47dc46378c6a3e6a2d2c62d0b49168e31685a2815b0374056460d8c521832307c6290c1d182e314860a85530a7415442a7853a0a9a2d0c62d0b410ace14f82b2856f0a7c15b45458c5e1512043c0df010d020e06f8082810b037c04245e98c5617a22f6c62b0bd9179e31585e68bd718ac2f542e785420b9a2a0c62f0a8118ce3a1870e8c4f1d0c37846258e861a62000c6d30001188e36986768c431cdc343461f8e6e19d22fdc7370cbd17e63b7870c8bef1dbc38145b58f121ca22d9c7890e3d16c63c486ec8b5f1e24367457f8f421cc22b6c7a10dfd15a63d6872e8aab1d8434245538ef61d5a2a8c77b0cb9153e3c986588a871e443ba45138f221d4225dc74d0975126e39f849a89a31cf424d44b58e76126a258c739093509ee36e827a89571b6c13d40018c920002061c0db0185031606d80c48083038402042b9853e0ae2063c0db018d128e1ae8c84882b18c461b44138c6615a2120c63304810eb60748c68874708cc7d643798c5e2f4a1bbc3fd1f6d0dd60f68f94809703a4025404581d20112023c0e9008d035e07180d681a7038c06943158c6e1552171c6370aa50b8631b855085bb18dc2a742d98c5e3ba215ec6330bf50a6631a85b4852f18c431242938c6a16ca146c6350b610a1631a85ae81a3038c06840d581c6035211ec6310c4508463188620838718c430f41af8c6617e20d5c6330bed05760748ba482af08f4231413f822209ec36c87890d5d03d60c880f5024504f613d849b0e8a1b7a08ec13d0d45046e5a980ea820b1b5413d410184f61b8436f40ff8322049407acf8b0d9103062ea85d0811312ec77d875e80e7055c140815c80df0a7c4c240598f5a1afa024cf8701f500f6369866680771cdc332402d875a0ae2014c029052e0a4c7c940298052006425a84a3052e0a34142802d09861324267834b02b200f402c82150076104c08281c314aa380a01dc02d0992130c0148049005a133c25184b500520064264834b007601bc0e58413062a06ba037c28d050a00f402c8215005a133c25184b500520064264834b099a18d414c8fb50a262ea42b68e0f1ba2363414f8be90c86008453c84d7146d00f601684cf094612d4014801909920d2c26186330c62104c01e85cd0b9601bc0fa8407062a06bc6fd814706f100f60168413052e0a1401480190992056426784a3096a0d2c26684c30c6200f40828dfb038637fc70185ff16f500f601684c9098600a401e8049828e37ea01ec02d0076104c26784a3096a00a400c84c90696133414c828d050a1b040d78315004227340e58f1b1c1e3ed410c8baf15c21364536402d807600a400c829705260a140a9802d007a016402484c70982132c04482e3039a0b6202cc03b0c6618c414682850b9a172c21b8212809300a402482e3094612d400c834b052e0a140a9803b0c6618c4149828d042a01640e5831516f62de45ab80f50b7612fc70c81cd020101661468285042a00a402482e3094612d400c834b052e054c31b86350c62144c5ab8b5d16be2d8c0e1811d0a2e15e41bb4049852e0a14014801902a618dc3188293097a131429d80ff1ade19046e58059039a0c4c16583a10afd00f60168297050a00a400c8153007618c401e84c70982132c1718d6f1bf637fc7e0813f1c0606a42ff80fb10823d9201ec02d007600a400c86330c6212d42518049069600f40e58073086e172a039c4a3096a00a400c834b0c620a5c142815305c60c545bd863316f203d425f8073018103d61d18d6e8183) (q (ReplayFast.packedGroup 6 0xa2c0d780e301b2039c20584170822080413484ed0c5600fc047826b0e8629cc1f3826f89a216d41d8403f8c56038c073807d01d20364072898f1166275c4f7806303b2092c1f383b119f61cb439385df0cfe0414258803f0109080607180e504dd07ee15884ad051616dc0d780e301ca07ec100826f812602442de899e840316dc2528283042215d411e80e901ca1e44100826f04d6023c459836106aa27cc29689ea84df09a41f981e5095a0a2c2db81af09da18ac208840b01d2036407284b7052a199c3a084d30f1a155c2d085db027a09bc04788b302e627ca137c0e901c6232c0b98a76840312b414585b7035e13b413484a5050608f428a82110aea09bc100479181c6039453c808f13e913b607180e50f2109be07480e504d6023c12788b313820d8429789f284d703a407188cb06c20d5453b852d14e109a607180e501ce24c4047893a840309ac134826f0822102c07180d901ca12dc14a83f30cce1d04269878d0ee2155c2d085d70a8229dc04789f283f716dc2528283056208f428a82110aea12b414581af01d2038c06c84b7052a039c2768557126e07ec53a8903181225746038c050c5608bc0f283f302e60d8459b867f020202d404141fb81d2038c06c81fb04021d1c0468aad155e234459f8aaa926f03a406c80e501ce27c45148a27117a24dc51281fb04022cfe31581e507e605cc1b08101166f1e3c3b985a10bae1502276c5b7094a0a0c15882110aea08f4256828b035e134c10384ec9287289c0468aac8f1702342288aae8e8f038c07280e71286023449b46678c5a07941f987470b4513b628a80e901c6036407280e714ea240c60489f112ba301c315845103ca0fcc2d1878b0f1a1db45648c050a5a2fc423c83550e810ac6256828b0b6e06bc07480e301ca12dc14a80e70d1618a459c8b3714ea240c60489f112ba11ec2288b45056205ac0b9816f02ca2cfc6028ae70f121aa42ab84eb09da14c46038be317e20fcc002835f003a09ca158c0e513e212b414585b7035e3024228822f01c629d423d825301ce257407489030c52036425b82950cce09ec08087b70f1e3e142ba8b4b180a155c26982b1180e13a45f1835f07e204f2158c0e513e212b414585b7035e302422880e314ea11ec073895d01d2240c42c862901b215dc1f98bfd0e8216941af83550bae2f8c1588bf1057637325a5c0d902021dcc073895d01d2240c259829106c22b2409e84d307e60a4c603466781c629d423d825301ce257407489030c5212cc14880d903c207640f281dd15ce2eb46038ba1169230141b08b4b05262bdc2ba858f17f63e145fe83e10ccd2d2e26984ef16862f8c3b883f10e812d2625b829509d6155a5a2c4ad051616dc0d780e301ca1a2c59c8b3713e230241178a7508f6094c07489030c5212dc14a851505c6301428c817306c21e24073895d01d2240c0718a7501b20a54141815502b200645a08bad01fa2b9c00181e1008219442554b4180c6076434780c69673038c07285bf0b761e4a59bc0e301ca16e43c8c79114f52cbe68e8b2585fa34a2376c1450dd9056e132853502b6133414b4b1d85460a7470f4b1b85460a7475d4665853e0b1c3324b15828e148a1f5c3eb0ab61682587c4591f5d2bfe25e829680eb01d424480d295ef07bc2b38298856705fc02542a985520aca356c6ad02492bae178836305e52ba6182874495cb17bc2e84ae38a520d9418a491386c61b741c2891307051d4614880e30506039c03b875100f12b861d0807895bf03a40718030959b2b346e24adb81d2038c569c33900612b3621a8d188f0b038c07387848d1302b40618ca10d112b2e041867b1fb91b9625984a5099a133c1ed42a985521b921b3c291052a0452167c2cf058e327a104c2090b9900ae1b3802a829f053c1094ac982e60d845a143dd83ca0fcc0428fdb00810f661ee849f07b12b1e00d824f018d07a61ad844909a105de0f4817701fa0462561c1e50b412afe14e82a11d392a6655f819b078b3e2412c80d5078a2a6255fc25f01ae2af606a8a9989060e12544c261090e165414b423b8476104a536c33905dd299e19f82ee94af0fe41424a5586ca0b72527c267091a0352522c457035d00ae0bc802b008d28de24085c904211c46132871093cb11f44f244a98e2e17a2187c36f06290c2e18784a90615122e245823c8e23122c3884a0988660e124f2c3f70971035e12f80750912035a3a6c0e301ce1d324e8c3a91ea5273610a809e937f1444286895186d60c52497c36f05b9249e24480d092270fd4480c485053523de12c8483013a034a2bdc2a11e650ade7798f13056e15ec07c48e18b1a0752462c58f03a91eb61fc82928f430fd41bd83d68c6f0f2c1c041f183e218da2aec3e70105077e0ef855d0b4105b60b685408f3f121c1308595042108fe11f8509035d1e5e21982f08dbb115422d8382805300a436e420b8052082a25cc029173d0a6e01484b8843b00a414d421b843609f410e4795828a2d8a3c9c74f155d1e4604789f68f132d845b185b916b51e1e23d82531f651df6129860e8ef72634032892e8eeb2824547808d17d51dbe21b80a08ec32624527809114951a9600e801b0d491d7e08680f68ebb081c09247578b3a14fc449475187a207323a7cc09011a28a23a6c1c500ed1d2633782d48e8f3e9426840898112) (ReplayFast.packedGroup 6 0x1a2c314808308de09a401f84b30522036414584ad0a2a183c3d987b50eda2d0c26985d3035e13b4222874107e61e4414c85590f5e078c3da80d901ca11142f4874104520fb44e9856713d904e625b8295073d021e0728059011e12dc14a8139010e27ca09cc0e500b2023c134803f0966129414880e30506039c0ad813902961e44110809913ae01f40318d090c2606fa0a5c0e901ca023c45989c10036039425980e901c612dc25e84c70a6600d466b84d505ae279a09cc059011e03940ad89c1010603a4459846f04d2129414584ad05060a5c0a585750f220fcc09c844513ee0af42ac8ac30b22164c3c189ef13ae32840348ac682b7020c02c846f011e09a425280e5051612b414a82830a6a0a5c2ba814b0f220fcc09c844513ee0af42ac8ac30b22056c2c9878313de00644eb8ca100d2031a09cc05904d20fcc0f280e901ca023c459836102e618bc041846f01b20a2c2568295027a1d043c685a10ab20af409c89bc82971294141829701d2039404788b306c205cc317846f04d20a4407180d9051612b414a80e7044202644eb807d13de018c0ec8cfb07ce33fc29f86e90b4e0af468186d309d9020e0728059011e038c129824f04961a2c4e0814b13ad016602c84b7052a020c602839f85c609ee25e855683bf11ec3be408381ce01644ae8083180e0fcc0f2827b01ca27c4074890301c629d406c817306c2077c05480bc83bf039c4ae80e91206038c53a80e504a602e405a824f04961a2c1ee8b5b175a077c001817715cd02f605e836102e60dd6055813c817b05cc05e42b182e60fcc0f2822f056202f605e80b715950ac6117845106c205cc1f981e5027a02d4325408384f60164073895d01ca27c4074890301c629d401f84b30522036414584ad0562020c0f081d903ba2b9c5d68ba116920884602868b06c211ec1ba82bd051a07c43a7857517c611441f8878686eb039c4ae80e513e2038c53a80d90ab2159c2b28bfb0e9e11341f684a884f7016407180e5096e0a543178629180a1a2c043c52705c5020e02c83b105620dd4073895d01ca27c4074890301c629d401f84b30522036414584ad052a09ec7d4867d010e078c5f1808315ce000c3228bfb073e0af414c874f09d2114431f8c0509ee04e4594408380b20ec4158837501d2240c01f8b4901060d8460243b181c629d4072825304961a2c1108bac8563039402c89f101c629d414584ad044e08bc5d082b10e9d020e073895d01ca27c4074890301c629d425980d904f63ea433e81e3010e2f8c0f8839f17f611341f680830279021e33e83f1010d0e7e2ac85630e9e11442f4437581d2240c0b7817315ce2d2460242bb8966038c0f081dd1482297c2b381f0820b12cc14880e30f6e1ea43068575051a15642b18104813312cc25282910506161c0df405981c6016404680e911a2038c072828b052a003404c42b18aca0af2135c0e301ca0234110868b01d223441b0822309660a4406c8aed052607543c58aaf0b9e134c2ac8e170bd21e943d3876d0e82182456442218966129414882830b1206fe57f82928297129414185350b260a5a082c5e9155d026609c8760810f0014043405981ca0a2c25680e7037e28a415e80590aca158c02f4059895a0a2c07281bf14520af40718999048a1d1c25b8295144e08042ab8a2504d6016411081391375016607280e9117a0d840b983f303ca18b42ac84a501b20a0c08081050f1e1dcc65080590b4a2b0c26a84d70aea280414b85150a82026407280e3133212cc25b847908ea283c50e82bb05b5026607287e70de612941418575052e145407280e9117a05cc07189991eda3df404c8ac700361b8c0a5426b81ca06fc51484ad0516174c0d74201895a0a2c0d785d303bf129414184bf15fd06fe07180e5133209143a38225037e289c0f283f30182077a041c0b70105077e31580e501d222f40718999007e129406c84b7052a0a0c70481df04221a2c23d820109a6155c51281730a7e1b42100c0e301ca266423d862b01d222f406c8201144a05cc1b08101027a1e3c2f185a48403038c072899908f618ac07488bd01b212dc14a82e30a2a183c3d887b50f6e3e9408085a502ca178c4e587410a620d5450741df8c56039407488bd007e038c06c84b70aea077c26985a30f061e3c3d5810102d605940b989bb13962894354852f0a2a182c34541df8aea00fc704862b01ca03a445e84b301c6036425b84ad052a155c7008a250a7e05cc26b84f7020226c44dd87b70f1e182c2d083eb03be1a2c2ac8a1713aa0dd41cf81fb833616541c241bf844a18ac2ea80e301ca266412280e9117a1d1c01f84b30522036425b8295037e173c3458e0903f6155c14982991c0228942ba85590a7e05cc30587af0f6e078c08085e903ba112c4ea8567142d07ee01f80e501d222f465b80050006280427789b0837f17542528283037e174410841bf844a18ac07180e51332091407488bd0e8e00fc06c84b7052a039c2ba85890b0e277c03e806303b2342430982e3144a05cc10181050d9a06fa01fc4a5050616dc158821103f616242c3803f040e038c073807d095a0a2c2db81af01d2036407284b7052a29d44818c0913e225745fe8bad0c561144117806907ce11d40ec824b19f6175c68185a70aae30140b98361027900fe2db84a5050608442ba823d095a))))) (q (q (q (ReplayFast.packedGroup 6 0x652186c28305160a4414a86d9097a131c2628d251a3234d41d386651a2d0bfe07180e5014634e42de85bf038a343c1228d1305220a2c14a81bf1a1a0adc25e8d25022e042c58f42b79a1e0a541418d2d02aa05145ce41c581c6039405182451a2634e40a581c503fe07e42df8ab5191612cc252829101b20a2c25b82950506039c36c8409081a133426484c3099e34d414983151a320f4c1d38c7318ea25f40b9836104d30fcc34e41c581c6039405184b3094a0a4414582950506071436c84cd0992133c69a8d2d1a320f4c2ff83a7180507160cd8385038a1b92123c5ff0b05091607180e5014634e4122820502463c34145829502662064783422781ca00444f4414b81c603940518d39048e09140a582270332344a113c0e901c60394073820511962274459890711fa11bc2238253044e1a2403180f482970a2c07180e5014634e40748245052a052c68982050266239a0a5c28b095a038c07280a31a7203a4123814b034606aa123c0e301ca028c69c80e9051612b44818923040a16ec68989210caa06aa122c0e301ca028c114c12b1a1906fe0cc84130705052e0a585bd0b72241a0a5c9050b7e24a2060c4a5050608f402cc4c5042100fe060803f01c603940518d2901d20a2c25b84ad052a04dc0978059061a2cbc474405981c60394051803f01820a5414581371a5204bc07488e711da052c2db88af0446111c02c846f05be0bfa0a5c0e9051612b40d78d390b7a23ba060c03f01c6039405180c1164a347417a82f08183038c07280a3007e34a409784b7095a052c186828b052a04dc07180e5014600fc02c81bf0182206479e41bf837e089409086bb10423dd20dfc8211976006c77e40c180b211bc12282df01c60394051803f1a52030465d80c50d2615fc0df863b044b03a4071813c837f11142de841e818300fc07180e501460164694801b02421acc3a985010b7a038c07280a3018234e20a5c03f01c60394051805905160a5409b89b916662c9c223846f048a088c0a583e5051612b40d78d390b7a2cd20a5c6a501070314041869280b300fc07180e50146052c02c81bf1a5204bc07480e305160a5426485350a66343c01a8cbb026e050c524420186361cea0dfcd29094a0a0c69682970a7e12fc69240598ba600fc07180e5014612941418d3900b206fc11e81d583aa16f42dd8ab083ab1cfc53a41bf81c60394051803f1a7201640df81d514ea29442dc853514f9075607185bd0b76296429a8ab0837f038c07280a3007e34e402c80e9037e16f42dd88d1156204e42998a92837f038c07280a3007e34e402c80e914ea232c2dc813914fa14cc538405981c60394051803f1a5212b414581af00b2038c07488d51006003400786bc827304ec07480e3062604e20a5c03f01c60394051828b096e12b414a814b035e34e40df81d505c506fe53b8aab0b7a2aca0a5c5d3037e038c0a581d50a662a520eac4b7052a09ea0a5c5d3037e016401f80e301ca028c0608d291a5a038c07484b7052a0b8c46985fd0296147a0dfc059007e038c07280a30182174c25b8295073e0c4c07480e311a606fc52d8139806a04e20dfc0e301d2234c2fe8d29027606fc29a8d2c837f14840a5c75b0ea6003c27e40839f0602b202cc0e301ca12dc14a8059073e266a02cc0e301ca26644c780a3007e020c02c899e827b04ec017408381c60394051803f1a52020c696853f04023492041c0e501d2038c455803f01460a2c2568083133e06bc2e985350a66262c01a89930273007c65d408381c603944cc898f014600fc2ea80598b7a174469c403f89660a4407480e301b2039414584ad01ce00fc02c80830126024449588ab0272266c317817306c2052c09e8515037e1a2c2e98247035e183c4cf87af0f661eac222822503c61db425885e916860fcc2ac84d3053226720dfc13d01ca0164041809301c6024409c899b01ca03a407188ab0fbe12cc14884bd098e132426285350a660a4c4c580351326267400f8ce51996335c66184d509ae0adc62f413d81c6039402c80830126024409c899b01ce24ac2528283027a0a5c2c884bf0b2601f44cb898d00ce33fc67d853f19ed04f609e85590296039402c8083012603a40718091115604e44cd836102e618bc073892b0fbe00fc06c828b095a1a2c2e98247035e3824708899f0a7e111411285e91c021e9c3d484c309821d040808d7d1bae0f9c1f881e103b2261209ec14b01ca0164041809301d2038c04888ab0272266c1b081730c5e039c495803f09660a4414584ad057a06fc4cf85d10d1611141128e091c22091c29f813d1c020fcc25f828d133904f607180e701ca24ac25980d9096204f43d581d903ca18344c6899d0aea07520dfc4ad05160af425282830ba208f20a5c0590106024c07280e301221294141846908da265c345814b01ca016404180910126038c235899308da14cc345415b8fe201720a5c591052d021e25f82968107020c07180e9119603944c784b7095a003c1888a6e810712b41458083035e021c2e94083829603a40728059011e22cc09c89f306c205cc07180870d1618a4041846f04d200fc06c84ed0b9e11147048e110a7e38040ad879103ca0fcc09e87410bca1e342d2415b81d203944598cb7000a000c4f384ef134d052e07480e500b2023c459813913e60d840b980e3010e) (q (ReplayFast.packedGroup 6 0x5940a285db1682343c0e38bac81e3038c07280a31a5a16ec5c880ad828a06f4687408381c603940518d39051612b414a8283037e052c08181ab015a047c07885bf01fa34b40ac85ff0032020a07ec28b095a06fc08181ab023e038c07280a31a72052c05680f10b7e16ec259829101fa31fc09fc4bd053103f628a828b095a06fc08181ab023e038c07280a31a72052c05680f10b7e039c2dd897f03f207fc645803f09e603640f280fd18f605cc1b08f73048903f6071828b095a06fc08181ab023e03940518d39029602b407885bf0b762abc698803f0a62151c6298d25003a1674041c0831a6903c60fc81ff01c603940518d31007e12cc14880d901ce062c69a828d01e216f42ec81d511222604640859d07e6079469280fd0a2a151c63e81730ced03f609d8c8b01b20a541418d2d02b2022400c847906aa3c52078c0e301ca028c69a80e7130e32242ce81e51a4a0a5414180f1097a0552078c0e7130e322c06c80f1033603f458f800302de04fa08fc0e5037e052c09d811f01c603940518d39037e040c698828b095a06ac0a5813b09660a440cf8d35051a17fc30081a70b720652112c33f05e5069e07180e5014634b4645803f09e603640738c0913ee258c60984470b3a0fcc69282b70a8e303a0cfc0ad03170a5414184c5037a0552056c28b095a06fc08181ab0296038c07280a31a7202b407180e50146344c102813b09660a44146818b023f27e44308eff023d062e07180e5014634d4689820519160a4414185ff1a5a062c65d81511a1e07340d9868c831718042ff813b007e13cc07180d901ca039c0ca85b913ee258c53d8c13088e00741f98bf7056e14c460740ad81c603940518d391a2608140df81031a620a2c25681ab029604ec14a828301ce15d42628d2d02b2055400c80f1044a069c23685b90c0e27dc4b18a7b018a111c08f86930d2a1ae47c185af1e72089c0c5819f0159089e03181d90381069e6898d3105220a2c0d38d0c823f003408f4225837e020c60541bf894a0a0c29a823c837b071c0cd40838aea038c07280a31a720a2c25682950506039c2fe81030356020c0ff82050b76344c4bf8aaf08f6031434a86250b5e1ed47c2851502aa03c40e38bd503b206f2041c0e301ca028c6988a7513e23024129847b08a2176c041419590b23c3a081c1390296038c07280a31a72065409d8102832b038c07280a3094a12dc0ca8019188206fc696814717262dcc2ff834b099634d20dfc4b30522132426384c5097a343c68c8d350526050c5c98b8f0aee15e4165419581c60394051819501d232ec01a8313037e0cfc2bd8d1c837f038c07280a3197608945c980e301ca028c69680e9197600d401f84b3094a12dc2dd85ff1a6a133425f84cb1a1e349468c8345028a272c5c882f11a2e0b5c0068509058e2cb2081c0e301ca028c69c814b0ab204e40ca82051a2607e40ff81bf044e0064081847b08f228ac62a8537001a34b409086cf0a49089e14a82831f4d06fe07180e5014634e425984a505220a2c14a828303aa2abc55881bf044e1b6469684c7098a346469a83d3074e2a8a081c2ff032a00fc27980e5018a1a4c0f18103092e0d6c1b085ed188631ec5128509001a2cf217fc4b7052a0a0c295831509860552081c0c50d2e1db407180e50146322c01f84f301b20a5414180e705fe260463e8173048a2d0428a8bd70206055217fc6250f6a1a5c3b680e301ca028c69c803f09e612cc2528291051616ec1138d2d1f0a131c26284bd0526091463d8c79037e15dc1e98c6a848b05cc2a04227852a0a0c28a85ff02aa133469a4195807e13cc14880e3052a039c53a895d181611ec1298195180a05cc1b08227018a1a5c328876d008215042a280030a32134c5738fb116b5089e0718a75052a0a0c00c801d00362fc45ad853702b1065607289f1007e065459481c58a0e06b60078bea832b039400689f0827300fc0a580e301ca028c69c82451a2607140ca813908da16e41f282ff1a1e0a5414182271a5a05540a281ac85ff038c07280a31a1e052c69c803f094a12dc14a828305fe34b40aa81450bfe2d745b089c11a6a145c2658b57068a0bc4006850916410bfe07180e5014612cc14884bd098a349414982fe87cb038c07280a31a720a4414582950506111c20489f7037e1b6217fc0e301ca028c2628d350a2a052c645803f09e6036407382ff12c2257c2cf82b685ff038c07280a31a1e052c1f2851501c603940518d39191600fc27984b30522036414a8283098e131425e8d350526180c17f815300320fac53c8c0d018a05cc1b08cab0a810fae01f84f30966129406c828b07e615dc15b8bff181e06fc1e942ff96ba0bfc5af43e581c603940518143061b089465d42ff87e60ada113cd0f01d2038c14a85470a5606b40a18cbb15c600d20d6cb610a0a140c1138b208273322c27984b30522038c06c80e501ce29f44fc896508de111c0d68515097a13141498c1507e60adc60885290a562fe409c8b62856f05cc1b08658835b343c14a82831a5a05543ca419581c6039405181c51a1e09146898d390296322c25984a505220a2c14a828303fe07e42df85bd05fe1b64204840d061a34b40aa82b7028a065425f84c11a6a06b468c419581ce254c259829101d2036425b8295062a2e6447d836104d22e6c2b282930b1a) (ReplayFast.packedGroup 6 0x1072048c1670121056e14f8000827f07742ae41398c56191a016c29f0059047e1b08244820b11f43d0410388a218fa041c25b010501d612f807481e30ffc57b40d9853e2afa062c3f91189030612d8a36817b118411f40b988ca0902056c45d035d02a60e48196813306142708ae28123146c5a140838b92120411e403f810600fc04c80910126038c07287df00b9026601f80830132023c071815a813303943f1805c810f19a4020403f81ca00fc3f38f7501ca00fc3f384ba807f020c04380ad007e07f404c403f81d2038c0418087011a234401f862f0c5604e45578503015102b607480e30106021c04688d102e604e401f80e502d61d8428380a9801e2a3a04cc0e30106021c04682230e8e0364072828b095a02a4248849507ce0fb41f983f115462a740628a8501320aec3458101020a16dc59c8563035502a60718083010e02343a3803f09e6039405481d903ca077453480c514be088434580ad01e21e2c2e78b390c7e1e9c3ce87ab017211cc551858f023e09ac09c40b981d2038c0418087011a234406c874106c2183409c8575023d02b614584ad0aca174c0d540a981b2021c11180a902021ea4255876d01d2038c041808d11a200fc27984a501ca0a0c1ba848f001a003c3b087750a12141c07881390bd609142db81d50a2a08f2054c0e901c6020c043808d11a200fc072835b06c21dd409c8507001a1d82043c083007e03a407180d901ca0a540738a7512ba240c054819f035a040c062862d07e6021c57280c10d16094c05e8c050316134c0568ae317e102b606c808301c629d4074890301ce257408180c50c5a0fcc0d680a901ca00fc0438ae501821a2c12980bd180a11ec0cf84f306aa0dd40b58b290a0a03c422887410f4e17b2043c0e712ba040c06283f30c5a06b405480e91206038c53a808301b2021c602817306c202f405c80b5049e092c1ee8b5b015a000c0028ae717c6139c0bb408781c629d404184a501ca12dc14a8283027e094c127868b16b614bc0438314827f039c4ae8103018a0fcc0d6819f015203a4481803f01b212dc14a818b09a60c540b2813f034d065622885ec82cb039c4ae8103018a0fcc316819f015203a448180e314ea020c01f84f301b203940b5816516522d6c0ca85070a5e03c45f5868b08a217b41ad847b0e2d062e31684f30c921694604878f0a0a04040b58b28820706b40cf80a901d2240c073895d010600fc27984b3052203641d8810319220a64269818b180a18d45738003195d040e04183b1035a067c05480e91206039c4ae80e314ea00fc27980d901ca2b94060868b0c52040c6028173017a040424a83ed0f522fec2f685631811040e07180e5010600fc57280c102061a2a0d6c19f015203a448180e712ba038c53a8083007e13cc06c80e504ea07640f281dd015a03145d082210d1611ec0d685650ace03c45fd845107da17b43d3800d001e1d04594877506c2141c60241ad81ce25740f280c503b202b425988e0833f03a4481819f034f0034594419f8ab203a4481803f027e05cc0cf413f832a03c40748903007e04fc0cfc1c5180904fe228862b015203a448180e712ba038c53a8083007e13cc259829101b203941588361018a0a641d884d306f21dcc3b68101027e076457380ad03e208845f1868b07e211ec24d419581d2240c01f8509035902a60548082831705cc1b0857282970d8432b83788273038c0728a25011a2aaa08fc0e301ca020c252828304221a2c259829105261d1c01f80e90a8e13ac2748139023e000c004890e8273038c07289b1011a2902081c103027104fe0f080a9020104e62598291052603a448180e712ba00fc2a384eb15ce000c08fccb7196617fc6564103896e0a542d380fd898a0c52062c083018a301a078c08301c603943c940c581c603944a140ad8106038c0728bad14c2023c4eb40a381c6039c03c40838146020c2e984a5050613342648296814702b407180e5014600fc0418ae51a62345c14e80c505e20bd415540c585220a2c14a8283070e0e2c1c186d8815b038c07280a31a3a02b435780e301ca028c68e8d0f0452038c07280a306260a8477f80e901c619e40908cbb027600d2056c0e301ca028c68e82f91a2d020e2528283015a020c02c81028107038c07280a3010602b469c84b3094a0a4414584ad050606ac69880c51a6a084414684bd1a4a167439a8c80818b13140564083851612b406281ab0105031605684a50506016409c4083815a1294141808300b2052a041c0ad0106038c07280a31a72129414180590a2a03f407180e5014634c464584b3052203c409f816501c60364073818b03fe07e42de8987156e3224237801b023e03120c5c16501c603640738a7d12ca305c60a846f0036093c06285db023f079434740fd81c603940518d3109660a442fe85bf08da16e43c48a7b04a2006c06286250f6a3e142ba828d034d02b604180e301ca028c69c84a5051612b4141823d0296040c0d580ad01fa1e242df80f081fb34b407480e3028e00bc65d40f18f1216f45ce40ad81c603940518d2d015a34d42ff80f1172502b607180e5014634c469680ad1a2608143c480f1828e0c32056c0e301ca028c69680f1015a2e4a078c0e301ca028c69680f1028e1c52078c0e301ca028c69686050c0e322c06c80e701e21e2453a895d1812))) (q (ReplayFast.packedGroup 6 0xa4408a84ad096e0c242978c93197e330c6678cc90256042417c8ab881472b3c5808021148d01be02d818d01c6039c03b81a900f20e8416d82950506028c3a681530966129417882f30626053c19b83d307060e1c55a836706ee12f4166829900de35841548d5c80df03a4071826b00de23645608a390036332a135c109021a353a0a7c05b01c60bcc07380790146129425b82c10695028e02d803f01d2038c072828b052a0a0c0178031067e05543a680a1029d016e07480e3052a0a0c0c6874d014614b40c6874d01460ab41b98785086610d4141828b0432066c0d4826b00b60b2c1678c93197e13a466442cf855a063402d874d01460dcc3c28433086a0a0c1458219033606a4135843505060a2c2198219033606a414f83dc80b70b2c0c682ad0e9a028c1b98785086610d4141828b0432066c0d4826b1986343c6be8207053e016c07480e3059e232c0108b46859f007c5a342cb81c6039c570426b959a332c6eb820704d50ab607180e715c206343a682cb059e0ab465242cf831a0a54141874d02a60b3a1c5c03902562392167c0e301ce01dc0d480e9055a334c0a1803901f61f047b242cb880e139c6b442ad880e139a0fcc0e901c603941678d3303f22c8c00689c283f3006c00f8a8c8147063425280e301ca12b4051843d1f8e10ea051c18d0e9a038c073878503f237046b280a300f201dc1d081a90591028e071818d0e9a1e140fc8dc11aca0a5414180e702a6333c0a180a3074201dc0d482cb0aa6333c25e82ac859303a4071802f0a7200c20fcc18d0e9a07e414a82830592055429b8ade8593038c153c0e9005d07e63c280e3031a14bc3a68407096e0a5414180e703f2054c15382c91ac22b841c542c9880e0b2416782e485931bdc37e8ef31efa050634281411e310a9e3c284071996332417c82e50dea3c8464982c9054d09ae6b081918a823c620c6c18d035e36020c6c18d07561e1407180e700ee06a40c485311a32080c0c886c71e1a3514095826a8a5b00c4296802e831b0eac2ab80e301ce01dc051837b03520a7c072805f033a06322abc18905160a0c01f82130a6b038c07280a0856b0c5c15a43ab83120eac2678750875712cc25280e301ce028c03b859707a506b60d680e301ca0a2c14189cc835b12940d64347853a0a846ce42db81c6039c2ae42cf81d2038c16782db068e004c464802111c90d1e07480e301ca22c401088aa85b7038c0728011003a003c4c442cf8a6a03a407288eb002622da156cca3055a3702166c557059e365a156cddd0966129425b82ad059a0d1c16d83aa8abb072403b4557859e369c1668c9a8aa70c6418f8de28a8f19e42a0cef50d0914e609d87368a6b003c07180e5138a006c4c94441894a0a2c256828308810d0e07480e3068600c2298c0e301ca0a2c141876f1399110610c8441007d14be1458295026514a600488a4875703a40718528853312cc148829901d2038c6498ca7196632bc2ce83aa8a5b0cfc0aa42cf859e329c1648dc88a53294c29488f300422332294c0e901c633f227ec25909f90e3e2d9838e8a0f0e742b7418387f610041c0404b8306012a24cc07b01a5124e0c986f087df0fbc00384db0e92010220fc4b50afe107a1f2c2af05a909de157832884db126413b826d0926145c5a187130c1d089e0f3822686cb0f9409040a986ca14c438640558c6e0f2c0e480a900aa01f2282c5070d51140620c8c2289fb097c0cd425d84ba05ec10e44ef8ae215ac20181ef052506f60de82f089db0be4172436f86de142a275c5ad080a01ec03c825f039913a6164810900dd139e1518f60829703840a541778c5e05da0b5c62902d502461a9809089c318ac2f044d1897e39ca119c233042512ee2f785ca8237042c08d44ab86260baa254c2810425126e2f78510892b121c0fe42e3830a0b8a245c5a70ad511be2ff85c088db121c0e1446b8bde2b942e689bf08d30a0420a44658bfe1cba22ec267052d10362f7840d15c9114e2f78570888f0a747ba44458166025a214c14702491076196833505360c1c21482f0842f175428841ad850612b41458217035908fe11f80ea882f121c11e43a781660e9c7a344139f0a031c32687b6834f2b6c19c81a714d910462e8840d8b96102612d829687e707bc3d643eb84ca14e424543e59b4a13fa199c34106660a6a15dc2bb03210f767b28684876310e4178403d807a1d921d3c555012d0e9612c80d287170c64343865c86eb17dc24d435b8dde1c82114c29f04510d1614f8728861b04ac5e0411d8216047439c42ff8302155a163c67f0f51044608886b10ee50aee04b86210d950ae621c82f2856f0a7c7ba42b19ce2080c74d42ab86d60b72135c203024508fe11f84fe84d306d4362426387520ae2129c26301a5091617982ef08fa115421f4135847204d2120c5d70b8508fe2a9869e8453080c79e422784aa08720d5c5c7046e06aa111c2f315d62402110c48301a1063e7a1818e83ff05e402341fd84ca08f20fcc34708fe12141c241c7838e065a0f8c255043107a6229845b05e1077608580f883ab0ffc14240f9837203e402883a4838b0eec1c041bf88661e5c0dec91305e5056e0ad86f2835f0a7402e41ad887e00fa0d3c9e505e5067e0a286fa8317037c134414b8c5e052a0bbc0e1056d05ae06d878682cf03840f441658496) (q (ReplayFast.packedGroup 6 0x92c23c80c6810b00140ec83f10109056613e828902b1071e7d6817504fa05620dfc47f069103ee564876b01f506f6139827504f2021a0cac22f0329068606e84510e2e040a0c6c0db06aa00740c5c4790d35056e24680d282ab116c1b4802c82a70db415941518afa18320a7c47104ed04f62c38682825311d4034868881f70d8407d412384d21b7a08accab018d043e1f384b481f705cc02040ef890612241c240eb81f619cc03640e9840e1cba073c1430d59039611880228003000412e40e38002088a062c001037902d60008226813f000420e408980020cca03bc001037d01be00089e480530004014405b8002082a01fc001097100be0008fba805b000414d40238002087200bc50b0a22060418740118392066a006c4cb07ad00060d7800d096e12b418480010626004420382f28003003402d80e901c612dc256830900020a8c10a8da115b602246648d170166005c3de4001895a12dc006830900021bac008840700b600b40118adb1b2e2d1c13183a1070a3682016c011080e14d2011ccc91e0e198c02d8d170166008c00bc039193500460088da1095a12dc00683090112345c02d80171b2e2b6c66480b3005a01dc0fa8217086600fa016c0111b420224071828b05061ff4219821704321fc200bc0170022368425684b7001a0c242198a09074206341794017895a12dc0068309053e00446d08089042e00bc03b4011801a0a8c17a80111992326c6a1812b0aa1004625684b7001a0c2402d8adb00de365a006c52f035e00b400683b11a2e016c04f80b319922b6c56f82f10f2e365c189840713a23682006c01701d6039c20381af01d2039401680ef199214bc02d8d17013e02d405b8d9d068e3234071811500023dd40fa81f7011a1bf435d819b001a0b94173806505fa0bdc17d83131b5a00d424d813b024204a4008818b1176031446040e7835e0d1c01f81f51eea1aec091812b1a85003607480e501ce00344968011113503be0d780eb1a2e016c059852f013d03ae016801701c603947e34017835e326c0d78d9d0a5e350c6c083471eea18e4350865b01de36b417e813101d60034001801681df06bc016849b1b6a0684186409f813e043a006c0e501ce24cc07480e7129e0034450409f81d2038c072809f13220034467409f81d2038c0728013002222aa037c3a909cd00b6037809f005a0d1c2208d9d01de332429a8407022b03a407180011e1e1bf409d82e7062600d2077c02d068e01bc04f80ee821f03a407180e5149a262400788c881df3c3c0a181471aba13246d8402d80de027c02d80e305160a0c0178cc9005a0a8c6d080890432345c05987f0805b01bc04f802f19923c3c09d8147029e36c418983371b2e016c00086eb005a13146dc402f80b62b6c6cb80e901c60a541418031005e0c4c19f813b02aa049435a8f13005a13346dc406f813e045407480e3027a054c0878deb199e00c4017813b024a1acc7a28313194604ec14e8d49025603bc34c819d1aca071c0a8806e821f1104297829d05f23cf40fc810f02b507e607480e3062609ac29a8035080e04ec7b784ec82b703a40728917166200345034153827a14bc04f84a5096e0064114813b14fe07e209ec09f045204ec09e829d013e056c0a7815284d704ac65f414f829e07e20adc29d062609ac19b815b0286132402d8d6100021bac01684c51af1056e09e829d02b6332a135c13d094a12dc1a5826b028e05142678cc284d7337c0a184cf1ae504f604f80e901c604f4114c29d1e1d053e0938f3c813f07d401f809f04520224203826b1a860d1c0a78d4884d704540fa809f045202241a3812b0cbd08a60d782179a2e081c6de4215853e0a746cb41ad8bfe20120c6c313168d027e01f84a501c60394256809f087d04560d685310229053e17c8f28822b0a2c1418215022a36046c88d13053a3dd435d81db025634fa08ac05b007e101c08a814f1a2e34e414e8b2b1a1e06342ea85c30f32133c15b8d18831b016c14e8b2b1a1e0a2c25b8295031a049c09b86430246132428581b50d760c5415b84cf09a106360c685111a51053e08a803f080e08a46de852f04d6053c10b85c284d71e643cd86211efa0254091801310a23dd2114c441022a0a2c14a82290266045401f840701d2039428885d504d6356409589b684d7170c2238798845300fc203829d05160a5409b818d045204ac6a8422980b60e9c66d8adb045237320c6c301025e2c9a0a7c05b01c6039c6d6812f01ea292c031894c822b080c1028d3880b7016c0d78cee821f0c4c5e5408981c6039421a80a080ef016c68b8cc9074e33ba037cde30112379a02dc05b007e0a2c141853504261d3407180e700ee06a402d803f03ea09ac09d806f1dee3262037c295050609ac0aa813b00b600fc0fa806f1a7a04ac09286b31e8a043c25e8d6c80df0a54141826b02aa0a4408a80e301ce01bc0a78077035201e41d0852f00b603940508adf06860b241898d45025604240c6426b81c60a9c0a7418d807e07d407480e301ca2aec51989a311ae003c04786411a39054e65f812b1e79053e037852f00b600fc0fa80e9096e12b414a8283061206343a68153029e07e418982a904d6359465182991a9109ae17c826a855303a46ae8c9b1a860a660a1838a84d703a41358d3d192e050c01c88f484d704ac320414f852a) (ReplayFast.packedGroup 6 0x142c2d480ed007e0546229814f9f2e015a076c305060e00b421786150975030e4c988b70036271201fc5ef0ad600fc2c285cc813b0f840d7403f813a00fc02b817d02ea17bc2b585a90aea142c27985590b6e1614265858d0b1612ec07681df0856026c111808b06120d340618c63186231dc16483e902d5030e06d8139135e27fc50689dd142a287c4e48a2303ae0fa423c824b0a36138204ec03f0bde15ac2d4850b09e616dc2c284cb0b1612ec07681df0856027404d822306122a94548899715522a0c5538a9b069a18bc23b807d87d2068201fc5ef0ad6142c1d081df0b0a015c2f7856b0dfe022c0bf817d02ea057c2d485750a1613cc2ac85b7097604542158431013600b4111803f069a16340e083e100fa07dc0618249049a05443d787b303c617e40948a8b14ba2a5c46a801f0a3a053a0fbc3e101b611d403481af17722b745e28b5117b623fc5f082af0a3a006c26c81f680fb0f8403e824901b611d40d78bc516a20adc5f04249861e263203ec07d018609340a8847307c21ebc3d881e30b6a0ecc0948a8b055e2a5a094c44b0bcd030e55b8139134101f61f080db08ea092c0d780c300fa3284226812904e212c20e0c24908ea09ac034824b01861a5431285af0f6a054458581c1170509ae4ed8139179109264ca8139154106be315844b035d077e2f7856b0702077c2c284ba84870a041074231894e12bc18440ed81da0da41b7420f834608ca0efc455087a06ee2508308835f12d40f185e6834b127422a840c831f01a4048416383ae03cc12481ba822f0994014411183ae03cc08841158bde173425d84550906027421e40fd88aa11f401640ed88060b5a072c1a308a502d625d8ae50c36039202bc5ef0a1a15ac26f84530346126c07684bb08aa015c2f7850d06d600b42b5845303de0a4c21884c50b9a08c4186407d942628c44cf89cf13c6093408a405788a6068c02b4067828a03aa02bc5ef0ad60fe4201840507be126c07684bb08aa114c2e6823100fa14341b581ef033a13cc2ac85b700ae0c2407e843905d2018418688f70a2a152c264852b016a008c0338243022e058c16481df035e0e4a07ec5a907f2126c22a81f5054617bc286836b05ea0c2421c830d098e1324275818f1c9639241a28e4e81db126c2f7850d06d615ac22981ef01fa115407640fd893617bc286836b03de2b94118825b004615342a580fd0b0a103207ec49f051d03b6240802d0b5616a406086190a96069401140c188d20c5203ec5ef0a1a15ac26f807d0ba217342c280c080fb17bc2b5850d09be126c1b584530462068c03e840503e6161407e84bb050211540168431042501f613583a10702114c0d182310bde15ac28684df09360dac0f7819d09e616dc159828104b6083c12c831501fa2b8c25d84c905262c3c12a83a100fa0b3c7268e451cc2398c0768e468567114c0d182310bde15ac28684df093607bc011854b06020acc25d430186d60c0410942cf87be100c033c2cf00d2019c49f893d12560bec4a242cf8ef60c3c23a8065059e25544ab89590c520d440d0430f94ca298c53582fb88e20d4431581a085671614149849f081909ae2f7850d0ad6114c0f781a504d60f7c15984bb15ca096c011854d0b0a0a4a159c26b093617bc286836b07be115414dc02d085e0c22135c4530346069413584530346069424d85ef0a1a0dac2b581ef09e615642db82fb08aa00b42d5840507f216a406085cd06020c3428a84c90a9614ac58782b30046090c12c816305360b26226844b14410a6e0ef839082c72df41648c631536319458289751676058c116847b03c20a6a0efc71b0e461eac3d385e7154e077c63b430d89520c52180c45505fb10e418440c18bde1434060852708d50bee22981a50bde14342b581ef09762b9412d80230a96161414b426b893617bc286836b0ad6114c0f7849f04d612ec30d828f0a9a008a135c49f093617bc286836b0ad6114c0f784310902173426f8293095203f2078c47f084e0cb40164083832e0e141c08083097e03c202fc1a303321cf41ce8ab500be09ac22c823485f310cc17542f790721f340ffc36d03fd0b9e1b5850485cb10a40a385010d690b6e38f8ef50e95094e018825300650b3e4ad8069128d0a9622482a4850715f414142cd855e0d4419042cb93b628542be8a1a8593036c06f8940854b0d5c1528302851f185430b8293051e0c5215bc24f02290ace0c28116855b058c00186e685530a7c14e8e74854f06bc710429b8c521b4214cc47108e62c0a0eac56303a907ce20281f305250a567d1824d04922b42148c8f109310a2e145852912150a2e003800312d10a0e126861084f311241ba42778b8e29120c3c371030e0e7a13ac4a1095e0f52139c3ff01e21c3c0cb408383361664262808284d70dec04d805e84d310cc55a426386620bba12ec1a3032d08be0cc819703ea06a40c842298c461e02075c1b901d5043e06f810e816b08c405a422789621c9c1d7422388fe0d8c016421d87060e0421183b90059031621a80c48327064c36142178b6a1ec2076c10b03662d4c0764215872e00b20adc26702b505462398150841708c412a864e8383075c07981c083f3037c226866a8223128c00384d90221045623d80210a3a104a048c0910042093c08a41f786a61b5a0e4c3530a3602447888328818f)))) (q (q (ReplayFast.packedGroup 6 0x2652034c79d0f4a32843b68069011705c42a24069942227844cd88bf00b70074063403f8bde15ac22981ef00ae142c001848b010a00240a984c3097a00a426984f30ab216dc034809d069a1284182840d0b92026c01f808b059604a43d2876d02e6016c0af8545145e27842be8a1e811717bc28580030916021402b8153097a027418284a1081a01a42798559011500fe2f7850b0ad6000c2d5848b010a00bc22981ef00ae054c25e803f006a103426180290982139403e82f5024e13cc2ac80b50146022e09c808b02e502d67498e91040238ba051c035014638fc76c8edb02920c6c4e240a3806a028c7738e430632030a051c0a31c820c5c15a88b71422276408889c48147052418f89c4813b17bc285809d0006122c042856b0b560a6a04ec5ef0a1615ac00185ab0916021401684bb0c360c242f7850b0ad6000c2d5848b010a00bc229805704720ae40d1821280d3114c2f7856b03de015c00480030916130c25e802909c6142c2d58085005e139403e84f301be01a40168467013901a627985ef0a1615ac00185ab09160214017845300ae139403e84e303de130c25e80290012037c26084d3069a1284182840d007e172401a80a318e22e5c5ed8ab3190e01a42be82b6814705c405a85450ee2189c05180e18a36007c07d8e2d021238a206fcc21178a2de448c811118b1027600185ef0ad6138c28585ab0916021401784e500fa134c04e8c35124a31c46338b9707d20d44003816f003e0f943378040813b17bc229856b03de000c24584c3097a00a427184c10a1616ac042802f09ca01f426984f3013a02d648a891f11fe23e415780f30a363a3204ec171010e1dc431387670e0e0d4c04e80a397022e245b683e1000e0f9204ec3530a36007c19382df0611021e1a98544810b12f40d2402f86c6088c01784ba80fb17bc2b580030b56122c269850b08a6015c11c81ef09e615642db807d098212f426184e30052069404e85cd0976002404d80fd08fa0d341b683db00c2021c03882590046057c04280a316122c7c57a8add1366252c31483e903b22c0423b81f8814704a40ca89ac810b1e8c3d2867b0eda1514579894911be021456c409d89a613cc2db8631022e121c3bb802d07b61bfc1a6836d00c2055c043c087091e02743b481e30bce2c0423c8a46813b027423c88db06f22bf204eca430c7a28d2043c08713562bbc46d8afd15f22c0422883e90295021e04e8087162e2b3c0488a46813b28f45628091160d021e0438129035e1e741f48ca114722b0456388d880fb000c2f7856b09c617bc2b580030b56122c285805708a607bc25e81a500fa0c1415c802d085e02d41218ae480fb17bc229856b03de000c24584c3097a00a4269850b00ae13cc2ac85b7007e03941a6836d00fa045c043809d15f628fc5788b05162211e408a409d813a11c423a8a3a813b037c04e8b01162e2bd456780a3055e072206fcad7147a2b1457c818f160d021e06d80e1118d01f6072834d010e000c25e803f0bde114c2b581ef0916130c01484d30a16015c27985590b6e1734004809b052a047c14c80ed01be18ac099857d134a2b5403e8ad6826705ac585411f95f62c4c5788b0516222c341368477022b0fa40d740e5800612f42f7850b0916069418440df963e15f456e4087800612f42f7850b091606940dd840c807f000c2f7850b0c620e0408a402983261b0c12a81cc8013095c01440038bde142c2298057047215ac0f784f30ab216dc01f829303e60fcc27784af093e0f7c0a8811702ea03941188a090572055c04380031f32047c28a8297050204ca001c157000605dc06f800902fa05fc0d0818d08e20d440d781c112490636508818d18b1070606f8471035e28b45cb844d003e06f20d0ca1f18e2063632282c7020505fe48d8a1918ce3184624835f0c5605fa0bec00909b20a9a0bbc17d06be05dc49a897712f225d44b8862f02ff11c40d0417786be03840bf898312f605dc4b9417f800e0d7c0b780e10c5e13642518e271c4a386c7108771071219b4313874100820b54207831d1e05000e0ab800302fa25a44b7896b12da259c07081c0810f05fc023802304ce00da001c0df02ae021c0ef800309921172043c0df02ae077c001826702b6293c0e682908007000c613890b184a306c6148b67150218bc2288086800711340018911185a30d460e8b69150e18ac043c24f00ca0632001c62f000623cc48488cd06a6093c010890d01be11c4032869a800705c40f0800314a60d8404341df916a280c4fd89ff140a27f40e0c36102ef11c404e411f83be047c46c8af515e22bcc577845102ed047e0fb81c106be18ac0ca81a10f4a1db408f8b0d08e22bf20fbc8dd11b60bec47141df935626a445689ad135e26cc238835101c206ba0e0cb0916222c0458b844d02ef11c40bb417d914e226c451889f05f622a20bac5ef007e114c2b581ef0526142c0ba85d105d208c20bac1510bde15ac22981ef007e0a4c24f825b0a660a5a04dc09b02ad05462f785cd097615ac22981ef007e0a4c25784a70a16015c0a8828105fa083a0b9c381087904460b9811081db05d45828ad7147a01a4076417582d618343d787b503c618940948b1115ba291c0518b0100d2031a0b5cb13163e2c0c58c89b507c218ac1a981a081db2c2c51e8ac5056e2be201fc5ef0ad6) (q (ReplayFast.packedGroup 6 0x1ae402685c50b8617fc2ea8ea50a92142a07cc29d053e10a478c8ea501a7132473e40b780320a7406c829f00d62ba473383050942005403080b3124e0f6c05b87f1017e0bcc17c84070436111426686810aaa39f477986b9028102fe14e829f06260cbc35681471d4902de14e829f03ea081c1018eab1d2a10cc0fd85d280d7036400a808700d60c1c071406b81b2005404382f080cf0a7474e403d80d608a42c04015807a0a8c14e8015076e0efc2638ebf1caa0ef476183a1099e019c74040758b3a018e2608eba807b0a8c14e8015076e0a8475684c71d7e0fdc03a82f30ca638d4042803d0f8e00ac0a3882e807b00541db829d05460a8475683bf098e01d472a86531c6a02cc24f82f3010a034c05f83131d7e367c6d183bd1d860fd41fc83df053e018c2db840d1d8200f421080b70e66221c2d8859d05a1034e14e82a305423ab417886531c6a3afc0a382f6816f110c20f408580722c7201ec2a3053a0a8475686531c6a0d741af8147162a00f4012406385460a7475f8d9f1b463b0c1fd83f507be0a841d08ec508da17fc44488910fba110c031841b048e15a43bc84b103620d7428f407585460a7400a83b7077e0a8475684c71d7e39546cf8da3077a3b0c1fa83f707be13cc03a833905d238d405980bf1cd610e4762846d0bfe21dc444886f06ae09e41524075880e0a8c14e8015076e0efc1508ead098e3afc72a8d9f1b460ef476183fb07ea0fe41fb83df093e129c1d084cf1d0201d415c8ec508da17fc441888910de1f740288351029204a203ac2a3053a133c74080b105423ab4735843f0166000c71a8ec115a629b401b84c102f23aec4a8859d01f2224c26c886a802b0fec1fa83f907ee0f7c24f84f305420a74151829f0742036474f83bb0772394475481171cce045417984070866047c00c82ef00ea145425e8ea101a604cc05b801510d62194431859d06563a9c38487070ad61c743b385030a120e34434881b092e05b200ac29f053a399c05b82f51b320a8409c859d0fb6221c43f806306560d442c0870b0e0e1dfc2d880850bf60b4c002801482730a7c14e8e671b3236541508ea70ad6140c2fa8b0f027213541ae888710fe1fac1928707010904e614e87e910fa221405583511f3d04ce14e829f10021fcc2ce84d51d4e1ffc281856a81a70a7c14e8e671ca202c406984c909fa39f474a810303720aea03ac29f053a3aac1518e9f07723aa41dd8e511b3236541fd83f507ee0f7c24f83a11d4a11b42ff8883111221bc3ee83510252201403a80d3109a13f40da8e9482530a8414f847900c60c8c12387070ef212c47a8844b08dd047e14f829d01b20a8c74f811505e610cc75581171cce0ee475483bb1ca2088471880b3023e3a9423681ac823f036408a82f3022e0a7414f82a31d3e0eec1108e671ca238c405983f70fe60fe440083b91d520fd425e8ea10b3a135426d8ea70ffe1fb42b7854b099207b208ac29f053a045c73382a31d3e0ee475483bb1ca203641fa83f907ee0f7c27982a1022a047c09484bd067e3a841108e3101661fe43fa88010fe61124152859d0e0216cc1c64129853e0a7406c82a31d3e0fd43cb8eab07723aa41fb83df05423a9423685ff10ee222443782a508920e3c380411f81b204541784117853a0a7c1518e9f018a036208ac2e907ea0a7c14e82a307063a7a088c29d05460e8426783b7077e0ef406e4087885a021a084c307060a00b2081c2b1040e081473240518372014434840fb83721b8c028c0510b0503ce016831108fa0baa06ece551c6a3b0c7358e810d6e0372077c2a305423ab2076c1e907fa00b2075c0ef07490396096871881c306742b040df873600b206ec0b301d5031e12b81590425030e1b680fc801b12bc250800d04e902d623882af07c6089a051caeb05e20c1c016409d867a00b204dc20705c9024619d802c811705ec170400981160024715408b8286051c7434087884600b2042c0dd089a12c203ec35f07dd01c623882cc80d30954249405b846e09da02bc3fd02a9010622b81aa807f123422e402f86da1be2004c1451c71000e02b800308a606047cb40038bde114c001848b097a00242e885cd082a0a040a74029890e1022004c003097a17bc245803f001212ec243840c801300fc2f7856b08a607bc02b82390a16000c2d5848b010a00bc0048153098612f401484e30982139403e84d309e615642db80fd08fa172404d834d07a60f6c1b986ff00c2010402d80df010e1134034807101220e443928721188a1db40458925172e0ab44c1409187da0fa44b74069806a01a2043cc2918ce2f2448e8111170101a606e8559089a01a40b880870ee21c8c1c883e916da038448a4069956630d44928b97190e093c00e83e90c52062a02dc06109e61144081879d0f461e9465086cd0b661db4034808b00b60e4424883e912222da45638a8680b7312454f8bc700b6246a034c06109e601c412c802302be1514119818900d22dfc0b18bc680d30e441f683e912d90106030855900d201c412c83c5004600640af8041142228b45178a03117e286449c847707d2001c22581bc808315143b387710ed21eac33681e3008204a404880de808322e41458040812328c44f1824d08ee145c30740698ab200d4034809101be230c51680e1139d02462f38129091e286450589c70122) (ReplayFast.packedGroup 6 0x3da021c069053a0a7c04480430117133473e4043853a0a7c04480151d46041c04580431d49022e26280688113132c034c29d00d20054767829d053e3aa42638ed3053a0a7c7548107025e0b6c2678e8880d3041c0068015053a0a7c0348eab1da202242678e8a81130a7414f8eab098e3b543718145015e1a9a034c061007a0054034807701160f6c24e84a10111022e0348185002a12bc13d82e280ef061400a84c700db13041704069820e0a7415183a100d201b403b8ebf0bfe03ec3644089890a03ca040c51b108101de034806d001a11b401e83c1076e018416084cf03960a7417982ef0186094c0398927001220cc3e088410fde17fc00e8e3880eb194c0618ad280db0034034846d020e005414e829f07423a8c75285ff01f6225c73e853f1d42044c154829f053a3a8c0968719105207d4102813503323a52034c00d053a0a7c1d084c700d217f43cf84870422096c0cd8e95040a048a034c29f053a00f4263806107b2041c1d08069067e38c406984c70dc606e4355861f00da02cc0628e6680d3131c14e829f039614ec73384c9027639f437180678d4e3c343ae403d853a0a8403180d9078e3adc1e48e53020e0a8414e800d1d720e8406c82a1053a133c2638e7f1d6617fc07d400d80ce133c03384c7001a01a403384c105460a8403580231dca3b8400a8edf007a3b8c76e8a5705ba1d5a034c4cb00cd010e09782da801b008c15182a100d63a3c033804307a2008c006404380ce131c02184c105460a8403580231dc23b9400a8edf007a3b8c76e8a570a7e167403b404385460a84035802300ce131c0a28ee08047019c2638022806b00d4449886b09b2204201ac03510161354407403589b6135c43440238102008a014c0b30fee1ef400f87ee8047019c260806700460f041e38297007a09fc09e828100e9008e00a803d00ce0f041e3802906f610dc20383b7005a0f2403583a10116173447b85cd05420a747598eb51cd23adc72980350046010c267829d0542394c75b8e7f0372027c0cf81d080870a8414e81ef03ce010a011c29d0542394c75b8eb50b9a0a3401180690087133c73f81b91092212c2ad8846806b0a8414e820d099e3a5c3768e7e80470a741508e530b9a07d40518197041206a40e980230ce238cc044814d008600d2051c29d0542394c75b8e97039e06d404fc84b108e157c421408b802a00f403382bd05120a1c260803d00ce0f1c1db828d00eb005403582e105420a747578eb31d6a3adc3ab8eb080d7019c01e8015098e01ac03a83c1078e10cc014c6c100521afa03ac06705460a7403a84cb1d8501d61518067098e0a7475f80151d7a00f42ba8075011629b42608ebb14ae14fc155889281170a8c14e8e3500ea15d41518067098e0a7475f80151d7a00f426784c11d023aec52b81490a7e01de41e808b112501d6151829d007a3b0403a806680d7019c21384c700d6172c2e884cb005101ae033842708c20b041754067822a0a7c150807700cd00f604f80d9007a027c03583c7090e0054150829d057e133c26084c7052e09fc14087ad05c23ac47578eb30a7e21a444984db0232203a04fc26900d700f42c88487002a0a74151829f1d7a3a7c26384c1099e0b0475f8297007e3aec14082650a7e0b8401b8009107500f601e806b002a0a8414e8eb101b20f241e384c1099e04bc14e82a11ca63adc73f81b91d5e046c73b406b84d200f601e84c7022900f614f82a3016e0a74077803d05820ae425784a7002a0c445368110807b0054150829d054600f424e84a1090a03cc756403d853a0a8c01e82f51d7e1b2414e82a3002a3af42608ebb0a7e39e4098810b047d00f601e8063853a03ba01ec03d05d6172c19685f1005900f607882ee802b0054035803d0146027c03184bb08fa03c408482ee813f028c01e8015090e04243cb806b09960054035803d090e042414e82a3098e3afc5368e35028e027c7358a89052e00a4132819b105a080c74c4063802a01ac01e809f053a0a8c1d0806302120c1407e83cd07820f3c32984cf01b9018e01e806b002a028c265829d05461e5c2638ebf14da38d40a38ec11d86018c26384d30b3a0a1441e80e3899e01ca051c01500d600f404f814107820424051811f05dd027e071809e828301ac01e82c10489027e04f82ee8253081c3ae8f8d0889038e183830501fa038a08fc32d010d04162608e5680bf086c416403d874201ac14e82a101de0f2472983c71d6e017c0828eb5053a0a842608eaf0b3a00f40dc8128820b01ac14e80ef078e0f041e4811f098e000c082840c823f0a74077805f054201ac1e38eb70792394c1d0811f04ba068c0d4803d0b36141a09cc4c11d5d04ce1ba8302810310941cd405f853a0a84035805f1d6a130475780810253133c73f4081853a0a8403580ef078e3adc1e48e530742077473b405f853a03bc1ce829d01de0204001805f023f0a74150806b01de0f2472983c71d6e3a5c0da8eb9099e131c0e8846d1d6617fc4264117828a2022035c06b022b0a7c15180b7853a3a7a035c29d053e0364035830504c602dc71840f990a21f1400787e2816f0a7406c829f00d62ba47338305016e394407c81f5040e080c7558e9508660be42e9819b065e2a2207cc0d9053a0a7c1e58ea900d62bac14f80d9053a01ac20384331d560c1414e829f01f2))) (q (q (ReplayFast.packedGroup 6 0xfa01ec5b10e1500b644685171115000e0248369008a0a74151829f1d3e131c75f8011099e3a0401e8e350ca6132c26084551d862c6c1888003163a012c37c810d022d000e203829d053e0a8c74f82c5098e3afc5698033090604ec0168403163a04343af86a30d4e144c7a884dd0b3a3b04001856b1d8a1754237403d853a0a8c70f829d05460a7c74f84cf1d02131c75f8149003201241b4803c80930a74151829f1d3e004400382c2808b0a7414f82a31d3e004400382c309823e3a021c7cb10f200743fd401180220a7414f82a31d3e0ba400383848023004419a82e906c6001c01f82e90022001c1cb837e8013131c004403f805a116c1be4011899e00442db8339066a0a8c14e84c71d7e38d4740814909963b0c2ff80730386210201ec045007201cc3e0401185d2001c1c28010806b0ce4013c4cf0011004601a833905460a742638ebf1d8a38d401e8147094e010c2fe829d06720a8c71a84c71d7e0ba418985250ec61d9401d8f7d004e00fc73587311caa08d414e82a3024a080c0498e9910720044388403f86260a7419c82a31c6a131c75f80430bfa14943b1803b004e02c4174803f014d010e14e8339054638d42638ebf05d20c4c2e9803f83ea051c21486b50cc20214012403d800e0ba414e8339054638d476284c71d7e0cd418984cf09963a047618149007a174c0fa804300a200fc05880e6807f052401f88050ff615f40244051853a0a8c75f8e351d02052403987e080870a741518ebf1c6a3a040a48073107100fe14e82a3011e0284735403d854600fc14b871104c21fbc41c87e1106e05944154035866a0a8c14e84c705d20d8c003802d08c2116c1bf8ec509961042003c035058200f4151829d006a131c00380591d7d001e01e82a3053a00d426380510bfa02bc00680070a7a010c0378ec50bfe3b0c1de80bd01fa01dc040406f806a00f402cc3c1076e01ba003c035098e014405780070a3a207c173887c800f02bc00382f506c900f6151829d006a131c0288007015e003417a834d06c60da41b584cf007a02f402c809f1daa3b1474583c71dae01f427f887d0eaa1474779869080fb0a7429f84c11d9500f601e82a1053e201c411881f1036010c23b80c480b30dac1b18035098e01442fe80af002a016403e8043016e145c28c85bb10a60e8c419407d80b200d41b18369099e0d34151829d098e0144057803d0742022475f8e87078e3b4c30081b9019216ec2dc80c300fa2082064c2a1053e204c440886d018b0c8478882d881870a8c14e8035098e02241b18369099e3a1c75f83c71da606e40288601015e00f400a83a1053e16ec2dc807d101a216443d8867074613642a381c9107101f6030836d06c6128421a8e6f0ce2094c71c405986da0dac1b184a105460a7401a84c700a202bc00a8895104621f43e785bb0b72216c44783a31076147400f80891d7e38e4030843504a500d602886290bfa001c057800d053a0a8c14f8d951d563a7c01a8ea50bfe181475483c30772016403e834d06c60da402180bd016e175c2ee80771d4e0dec2458ea10a7e21a444283e91f3d010e4118043103d01de2dc8077111d02de040889480fb0a7414f82a31d3e01be07e80de80b30dac17380fd005a208423085b9104d00d614e829f000e02bc17a8059006a14f41b584ff01fa1d641128f7d1c6219e40694035897a016414f829d001a3aac02885fd015e00f4750806f006a02dc19784c50a763aa438783f3099204ec0cb807d1cf902de01e829f053a3a8402c806f006a003475580af01fa089471884c509923aa438783f31cfa065c0a1807d97763a52037c36905ad016600a803d015e0a7c14e84af07ee0fe41518e9f077639441dc8ea9053a0a7c25e84c91d4239f401a81b90daa061c17f854702be201c412881b00fa1efa028c051016e01bc14e829f001a3aac243879f015e016414e829f0c3a096c754819b1d2a081407a81b301a501be006806e816f121c00680af002a0a7415184c7099e105c0fe846d04fa0a041e38ebf1d0204dc0a2881680df16442364051815e00544148051112e0dac17f84bd05cd014600680af105202f444c8007053a0a8c14f80511d563a7c2eb8ea7156a00340578829017a2264003829d053e014475585dd0bae0a8c74f803d102a0ba4037837b110621bc444835309b20fa4168835b0719014601e881507420a7426380b705d201bc267888310de136426084cb16363b1c7648e830792146c0288e56816f02bc41480150ca60a7426381c7099e00244204007815e0a8c14e8015053e3a8c263800d1d7a0f1c2368ed11d9a3b3c2ff8829007a205471181530fa600e40038e37034e21ba057c29d002a04bc0958e7a814717fc02840819132145c44040778b72145c43d40758a2e0202034c4f51045010e00685170a3620a424a8816807b003414e82a3008601a42638089013e01dc72a83d108da3b0c2ff803d1c6a051c0718840807b010c034803d054601dc14e8e55001a0efc19c807480ef010c03480a3013e131c044800d053a0f1c1e4846d1cba01dc2ff88970a7e041203aca6d048a032403a40a3802a0a741518ebd0792396204fc00d053a0a8c76283c91cbd022614e82a31d7e0f2472d4069801a0054034829f053a041c7518eab1cce081c0728e7480d30a7414f82a31d3e031401e406780ce) (ReplayFast.packedGroup 6 0x81c008882c802f06040364015800e131c00180150982005c161401d808a001a009c00300260bba00dce5b1cbe17fc72e4019853a0a8c2248fa08027004c003832d010e0edc1c0401380060bc2003c0030e8a001c005c00305dd001e00983130016001c0028003053a0a7c7558e670eba1ad43308419003239443988e3114ce0cf47528c23043a3aa200cc013001600640e280868033002c1c140138626002c003829d053e0cbc1988eab1cce3a947188207013602fc75480b30c6e3942008c25b0479002e0038003053a0a7c755800b03ea08141038e951cce066c21a80a7014a0e1417680d708be0fd4008400b853e0a740058ea3000e3aac00281250d720134009840704820e747534013800a0a7c14e81250d6a10640058ea3000e3aac00180130032006c2eb8ea707320e5400e8ea50956001400185230a4a13d42dc8870803b0bac197809080370a74005829f1d460014001883f05d602a41d18008803308dc056401390b20014416829d053e3aac00182eb07d600ac43080f90b7202e442f400f8aee01941ab826e80170a7c14e80071d56000c3a28e67040e004c428801510ae001400c875d0d72013435d86210d6a153c6cc8d9509e60a841cb8385010e101c1a680e9012a170c2398451060615b408784b51c3a003c1f1800a80270a7414f80131d4e001c001874500320e1c75580051cce1d7435985430d76188435a8ef3040e005410d8385080e03a404b80b1072e021c1318e310252394403f80551cfa3aa4342822f0af2038200cc0150701004e00a873c8013000c004801309ee13ec4394013800621d427c889480230cc404e40098006209c034881c800b002414e829f000a004400c8013028a39f400d829d053e0a8c74f80071d56145400184c309e2133413182f1062a399c75480c105020a2410385ff0432218200dc019053e0a7400481451cfa00140088515000600542618a5505dd006600d8004802300140048515053a004428c851d10fa00d40048011000a0a74151829f1d3e001c0a28eab1cfa17fc2668ea88023001400880190027002414e829f028e38c2008c00500121454001829d05460a7c0088a6d05de0bc474f833d080e10d400381c31cce3aac43b82070b8a1e643cd86211efa025400981da802300140048003053a0a7c53681450115001614e82a1001200140a28e7e80130a8414e829f0012004474e4009853a0a7c0048ea50037000c536801980120a74013400980060a7414f84c714ce38c40a180d2800f000c3cb400585420a7414f84cf1d39000e0028363000e000c14e82a105463ab414f8e9d00120e1426381be8023131c75940078006001a004c003000e00241c0800505420a74001829f1d3a0d04004836308b60852004c00300c50016001829d01de000c0028007802a0c2a002c2a1053a000c14f8e9d05860da436e83088007001c0088003070a0e04004800500660db41cb808680130a7414f801d0012007400c80070022000c0e58a99070a10b41c0805705460a7c00f88790fee218c23a80db049e006c1f187c906da0eb4043881f03060ffc0b087d910fe019431681e5075e1cb4080821f0456118c3f2401f803a006400380110006072c54c8385085a0e0402b801f00420db43fd87f3010e0ffc400803102ba1ffa018c35107c60a8414e829f0a361354038803d05a1007600c80070022000c0e58a99070a10b41c08057000a282414e82a3053e20cc41b87ef105e11d41f18351006200743e0836d010e060c1ff87d5107a01941d7872b0dde0b4426a815d107500c614e829f1c6238f426384cb1c72070c71d802f8bfe210200cc0050022001c0018a0903960a7400c802f0206086c018401f8042007c3de4031853a0a7c3f8882d10a60084004ce31099e0022017c019000a004400380031412072c14e802f0436040c0308a4f0062211412f8abc80630a8c14f8861105a214c42b851d0afa11c41418217076900be00c80070022000c0e5800514120a7406880cf1f1200bc2508281020620b4429801f008e1f1200cc005002200cc002801106da00dc00c80050022001c0018a09039600bc03080cd019600fc1ef821b05420a74151829f020620b4429885708e20ebc39585f90656145428e823d10c100be150829d053e056c10d8103105a2184429885704a21474238832b0c661ed47c282830aea15dc422885d04be07ac0e74005805e00e414f829d0092387400880070006282475581cb1cce010c02583850702101c1bb8031040e213c00287d6806304ec0fa875d0d76188404b80b10061012e003800300a60e02021c0030092001c00881cb053a0a7c7338a091d56012c0218385030610b4043810906d63a8c02d83a30f9e1f4427b87be8097081c3e24043802200e401880030396010c03080ea8087004402480070f961ee41f387c908e2000c50481cb053a0a8c14f8e51075e01ec396820b0cfe04fc3e14039800e0124001803906ee0e0201cc007000600e42168384807307fc14e8049053e38c470e80070022000c0e587030086012c01c83e30f8d012e0038011053a012414f8e31008638740018a091d56072c7338d991b2a04ec15082a300721f1c3e487bd06a211c405983af016a1cac20580ab0bf20bdc3dd8071161e14540ac40498006001c00884c105863e3c1c04045899e131c039403f810e)) (q (ReplayFast.packedGroup 5 0x9cc00a8eb9033e005c29185210012126c28785111d6a01042f9859d033620f40f38000802f0a8414e8007053e3a742678e7f09823abc00287651eda1ce473b401580160a741508007053e3a742678e7f001e3a5c0068385080e132c75b84c71d66004c00285ff08ca14840fa876503363db4792400d85420a74003829f1d3a132c75b84cf1cfe131c759800b000a0e8400683c91d72028c729400f800a0a7400382a1002a03fc14f8e9d0366003a00ac29d000e0a840058203040a39a475c80230dc10026005829d000e0a8414f8e9d09963adc2638eb30bfe3ae40118313002613047588009125e0b0a004c00b053a001c1508eb70bfe3ae401185fd0022049c004802d03aa15dc4494013853a001c150829f1d3a130475784c71d66004409380030a7a14fc2878eb080230a8414e80071cee0a8414e8007053e3a7400284cf1cfe047409c400f89963ada005c063000f001c08a800314da133c003800f00160cd4263807309960a741518ec51d7e001476181c3005d003e00182ef066a0c4c0078003076201ac151829d098e001c0028ebf1c6a39ac008801301620354356825904be080c36d4013853a0a8c7358e351b46367c75f80050006004c05d801503ea049435a8661083200942918361002e20d441b83e1003220c200bc07300fe031a00ac29d054638d47358013017601846d1800500060a7c00a885510ae214409283e10d6a0ebc33085b502ce009200ac29d054639ac0028203011a3a6403f8079033201cc02787e080270a741518e35000a1fbc356807303ea080c33a8e9880230a741518e6b1c6a368c6cf800500060a840688e5501661cc43fa87fb0ff2198401d844907c21ad43b181210a4614941ac84f908e604ca007c4c7099e01cc003800305de0cb419a800501da20bc17880f107fe20f414e82a309823aec00284d509b620ec04c8808800f000c0038a6d0f2e001c263800f01c6004c11d80030e8a00540cc8197046e07c2007c0030e8a007400a8005003a001c15184c700061d14009883f00220cb419a82c1106e20c4227862b070a2a6404387ef099603b41ef83ff0802036c23a81c3105e20f43ea800f10810056002829d0206017a008c005003a20fc0098003000e1d1414e84c71066005400b83c707820f241bd89270386004441c88411076006c2dc815d1c7a00a47384017802a000c002801d107e001c3a284c7002e10b41754017899e000c002883110660d3c227862b05420a74008883b002e205c27d822d1b563b447368e3706063a1438282070322019c41681a903ae05a410d8083020206dc767401180060014418829d09ea3b447368ecd00ea) (ReplayFast.packedGroup 1 0xba0a7c14e82a100060014003800b1d3a004409384c7099e132c26080131d6639fc75b8eaf001e3a5c0068381070a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26776 : (runProg 6 (evenMask 217) (s26776,get4 s26776 0) p26776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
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
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  intro h3 h6 h9 h21 h50 h51 h53 h57 h66 h67 h70 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s26776 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z4243,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1482,Z5152,Z1482,Z1482⟩,⟨(R u112 Z2281 112),Z5740,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3223,Z6670,Z3223,Z3223⟩⟩,⟨⟨Z565,Z4643,Z565,Z565⟩,⟨(R u96 Z1645 96),Z5270,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),Z5867,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3443,(R Z7590 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R u115 Z971 115),Z4848,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u6 Z1943 6),Z5395,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6280,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3674⟩,⟨⟨(R u96 Z1242 96),Z5050,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5570,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6494 u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3857⟩⟩,⟨⟨⟨Z320,Z4351,Z320,Z320⟩,⟨(R u32 Z1521 32),Z5181,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2321,Z5766,Z2321,Z2321⟩,⟨Z3260,(R (R Z6842 u68 68) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4742,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5296,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2474 112),(R Z5996 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3495,(R Z7735 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4896,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1998,Z5420,Z1998,Z1998⟩,⟨(R (R Z2809 u51 51) u53 53),Z6322,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3712⟩,⟨⟨Z1316,Z5072,Z1316,Z1316⟩,⟨Z2189,Z5603,Z2189,Z2189⟩,⟨Z3075,(R Z6542 u98 98),Z3075,Z3075⟩,Z3875⟩⟩,⟨⟨⟨Z378,Z4419,Z378,Z378⟩,⟨(R u96 Z1561 96),Z5203,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2345,Z5794,Z2345,Z2345⟩,⟨Z3322,Z7150,Z3322,Z3322⟩⟩,⟨⟨Z746,Z4765,Z746,Z746⟩,⟨(R u115 Z1808 115),Z5330,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z6116 u82 82),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3540,(R Z7751 u98 98),Z3540,Z3540⟩⟩,⟨⟨(R u21 Z1159 21),Z4930,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2021,Z5505,Z2021,Z2021⟩,⟨Z2864,(R Z6360 u82 82),Z2864,Z2864⟩,Z3762⟩,⟨⟨Z1385,Z5104,Z1385,Z1385⟩,⟨Z2226,Z5683,Z2226,Z2226⟩,⟨(R (R Z3126 u53 53) u57 57),Z6570,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z3995⟩⟩,⟨⟨⟨Z512,Z4551,Z512,Z512⟩,⟨(R u96 Z1605 96),Z5247,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z5839,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,Z7377,Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4796,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1873,Z5363,Z1873,Z1873⟩,⟨(R u115 Z2661 115),Z6156,(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3620,Z7799,Z3620,Z3620⟩⟩,⟨⟨(R u32 Z1203 32),Z5009,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),Z5540,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6414,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3823⟩,⟨⟨(R u32 Z1430 32),Z5134,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z5707,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3168,Z6612,Z3168,Z3168⟩,Z4135⟩⟩⟩,⟨⟨⟨⟨Z161,Z4259,Z161,Z161⟩,⟨Z1499,Z5160,Z1499,Z1499⟩,⟨Z2301,Z5745,Z2301,Z2301⟩,⟨Z3228,Z6686,Z3228,Z3228⟩⟩,⟨⟨(R Z616 u68 68),Z4671,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1649 96),Z5274,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z5872,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3451,(R Z7595 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z992,Z4860,Z992,Z992⟩,⟨(R (R Z1972 u70 70) u98 98),Z5401,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2780,Z6290,Z2780,Z2780⟩,Z3682⟩,⟨⟨Z1254,Z5058,Z1254,Z1254⟩,⟨Z2141,Z5575,Z2141,Z2141⟩,⟨Z3032,Z6512,Z3032,Z3032⟩,Z3861⟩⟩,⟨⟨⟨Z335,Z4367,Z335,Z335⟩,⟨(R u32 Z1532 32),Z5185,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,Z5772,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7091 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u6 Z679 6),Z4749,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5302,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2478 112),(R Z6008 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3503,(R Z7739 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),Z4903,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z2002,Z5459,Z2002,Z2002⟩,⟨(R u115 Z2819 115),Z6330,(R u115 Z2819 115),(R u115 Z2819 115)⟩,Z3719⟩,⟨⟨Z1360,Z5078,Z1360,Z1360⟩,⟨Z2204,Z5655,Z2204,Z2204⟩,⟨Z3081,(R Z6548 u98 98),Z3081,Z3081⟩,Z3879⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4503,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1577 32),Z5208,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),Z5819,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,(R Z7343 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z761,Z4769,Z761,Z761⟩,⟨Z1822,Z5335,Z1822,Z1822⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z6130 u98 98),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3559,(R Z7757 u98 98),Z3559,Z3559⟩⟩,⟨⟨Z1167,Z4948,Z1167,Z1167⟩,⟨Z2027,Z5524,Z2027,Z2027⟩,⟨Z2869,(R Z6370 u82 82),Z2869,Z2869⟩,Z3769⟩,⟨⟨Z1402,Z5109,Z1402,Z1402⟩,⟨Z2230,Z5691,Z2230,Z2230⟩,⟨Z3147,Z6578,Z3147,Z3147⟩,Z4019⟩⟩,⟨⟨⟨Z531,Z4575,Z531,Z531⟩,⟨(R u32 Z1628 32),Z5253,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),Z5849,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,(R Z7445 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4804,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1899,Z5369,Z1899,Z1899⟩,⟨Z2671,Z6168,Z2671,Z2671⟩,Z3649⟩,⟨⟨(R u32 Z1212 32),Z5014,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),Z5547,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,Z6422,Z2991,Z2991⟩,Z3827⟩,⟨⟨(R u96 Z1444 96),Z5139,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z5716,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3181,Z6624,Z3181,Z3181⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4303,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1511,Z5168,Z1511,Z1511⟩,⟨Z2311,Z5749,Z2311,Z2311⟩,⟨Z3236,Z6698,Z3236,Z3236⟩⟩,⟨⟨Z628,Z4707,Z628,Z628⟩,⟨(R u96 Z1653 96),Z5286,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),Z5943,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3460,Z7610,Z3460,Z3460⟩⟩,⟨⟨Z1014,Z4864,Z1014,Z1014⟩,⟨(R (R Z1976 u70 70) u98 98),Z5406,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6300,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3699⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5064,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2159 u10 10),Z5579,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u115 Z3042 115),Z6530,(R u115 Z3042 115),(R u115 Z3042 115)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4387,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1546 96),Z5192,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,Z5777,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7128 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z724,Z4754,Z724,Z724⟩,⟨(R Z1786 u51 51),Z5306,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2482 112),(R Z6020 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3515,(R Z7743 u98 98),Z3515,Z3515⟩⟩,⟨⟨(R u6 Z1114 6),Z4910,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z2007,Z5473,Z2007,Z2007⟩,⟨Z2823,Z6338,Z2823,Z2823⟩,Z3735⟩,⟨⟨Z1374,Z5083,Z1374,Z1374⟩,⟨Z2212,Z5660,Z2212,Z2212⟩,⟨Z3101,(R Z6554 u98 98),Z3101,Z3101⟩,Z3883⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z4519,(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨(R u32 Z1581 32),Z5224,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z5828,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,(R Z7353 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z772,Z4779,Z772,Z772⟩,⟨Z1839,Z5339,Z1839,Z1839⟩,⟨(R u115 Z2626 115),Z6140,(R u115 Z2626 115),(R u115 Z2626 115)⟩,⟨Z3579,(R Z7762 u98 98),Z3579,Z3579⟩⟩,⟨⟨Z1193,Z4971,Z1193,Z1193⟩,⟨(R u48 Z2035 48),Z5530,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2888,(R Z6382 u82 82),Z2888,Z2888⟩,Z3793⟩,⟨⟨Z1410,Z5114,Z1410,Z1410⟩,⟨Z2235,Z5696,Z2235,Z2235⟩,⟨(R (R Z3156 u117 117) u121 121),Z6588,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z4043⟩⟩,⟨⟨⟨Z545,Z4603,Z545,Z545⟩,⟨(R u32 Z1635 32),Z5260,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2406 48),Z5858,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3424,(R Z7452 u98 98),Z3424,Z3424⟩⟩,⟨⟨Z936,Z4812,Z936,Z936⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5376,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2680 u114 114),Z6260,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3658⟩,⟨⟨(R u32 Z1219 32),Z5029,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),Z5560,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6432,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3831⟩,⟨⟨(R u96 Z1457 96),Z5143,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z5727,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3190,Z6636,Z3190,Z3190⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨Z300,Z4327,Z300,Z300⟩,⟨(R Z1516 u85 85),Z5174,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2315,Z5757,Z2315,Z2315⟩,⟨Z3252,Z6712,Z3252,Z3252⟩⟩,⟨⟨Z648,Z4731,Z648,Z648⟩,⟨(R u96 Z1657 96),Z5291,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2469 48),(R Z5978 u68 68),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3465,(R Z7690 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R Z1040 u68 68),Z4881,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1990,Z5414,Z1990,Z1990⟩,⟨Z2796,Z6314,Z2796,Z2796⟩,Z3706⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5068,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2168,Z5583,Z2168,Z2168⟩,⟨(R Z3048 u121 121),(R Z6535 u98 98),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z3871⟩⟩,⟨⟨⟨(R u6 Z354 6),Z4403,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u96 Z1556 96),Z5198,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,Z5786,Z2341,Z2341⟩,⟨Z3317,(R Z7133 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z738,Z4761,Z738,Z738⟩,⟨(R (R Z1791 u3 3) u51 51),Z5318,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),Z6108,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3522,(R Z7747 u98 98),Z3522,Z3522⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4917,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2016,Z5484,Z2016,Z2016⟩,⟨Z2833,Z6346,Z2833,Z2833⟩,Z3758⟩,⟨⟨Z1380,Z5093,Z1380,Z1380⟩,⟨Z2218,Z5670,Z2218,Z2218⟩,⟨Z3108,(R Z6562 u98 98),Z3108,Z3108⟩,Z3975⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z4535,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u96 Z1601 96),Z5230,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z5833,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3352,(R Z7357 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z777,Z4789,Z777,Z777⟩,⟨(R (R Z1866 u68 68) u98 98),Z5359,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2647,Z6148,Z2647,Z2647⟩,⟨Z3616,Z7774,Z3616,Z3616⟩⟩,⟨⟨(R Z1198 u85 85),Z5000,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2044 48),Z5536,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R Z6398 u82 82),Z2946,Z2946⟩,Z3817⟩,⟨⟨(R u32 Z1419 32),Z5130,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2239,Z5702,Z2239,Z2239⟩,⟨Z3164,Z6600,Z3164,Z3164⟩,Z4091⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z4627,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1640 32),Z5265,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2410 48),Z5863,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,(R (R Z7524 u82 82) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4824,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u6 Z1931 6),Z5390,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨Z2750,Z6272,Z2750,Z2750⟩,Z3665⟩,⟨⟨(R u96 Z1235 96),Z5040,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5564,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3006,Z6442,Z3006,Z3006⟩,Z3853⟩,⟨⟨(R u21 Z1475 21),Z5147,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2274 112),Z5731,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3208,Z6656,Z3208,Z3208⟩,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4247,Z158,Z158⟩,⟨(R u21 Z1483 21),Z5153,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2285 112),Z5742,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3224,Z6672,Z3224,Z3224⟩⟩,⟨⟨(R Z588 u10 10),Z4647,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1646 96),Z5271,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z5869,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3445,(R Z7591 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u115 Z980 115),Z4854,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1945,Z5396,Z1945,Z1945⟩,⟨Z2774,Z6282,Z2774,Z2774⟩,Z3675⟩,⟨⟨(R u96 Z1244 96),Z5052,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5571,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6500,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4355,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1522 32),Z5182,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,Z5767,Z2326,Z2326⟩,⟨Z3261,(R (R Z6843 u68 68) u98 98),Z3261,Z3261⟩⟩,⟨⟨(R Z668 u69 69),Z4743,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5298,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2475 112),(R Z5998 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3498,(R Z7736 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4897,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1999,Z5422,Z1999,Z1999⟩,⟨(R (R Z2810 u51 51) u53 53),Z6324,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3713⟩,⟨⟨(R u74 Z1343 74),Z5073,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2191,Z5607,Z2191,Z2191⟩,⟨Z3077,(R Z6543 u98 98),Z3077,Z3077⟩,Z3876⟩⟩,⟨⟨⟨Z389,Z4423,Z389,Z389⟩,⟨Z1572,Z5204,Z1572,Z1572⟩,⟨(R u48 Z2349 48),Z5807,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,Z7168,Z3324,Z3324⟩⟩,⟨⟨Z747,Z4766,Z747,Z747⟩,⟨(R (R Z1813 u67 67) u97 97),Z5332,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6118,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3543,(R Z7752 u98 98),Z3543,Z3543⟩⟩,⟨⟨(R u21 Z1160 21),Z4932,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2022,Z5508,Z2022,Z2022⟩,⟨Z2865,(R (R Z6362 u82 82) u98 98),Z2865,Z2865⟩,Z3763⟩,⟨⟨Z1386,Z5106,Z1386,Z1386⟩,⟨Z2227,Z5684,Z2227,Z2227⟩,⟨(R (R Z3130 u53 53) u57 57),Z6572,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z3999⟩⟩,⟨⟨⟨Z518,Z4559,Z518,Z518⟩,⟨(R u96 Z1606 96),Z5248,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z5841,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3385,Z7381,Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4797,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1894 u5 5) u53 53),Z5365,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨(R u115 Z2662 115),Z6160,(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3632,Z7800,Z3632,Z3632⟩⟩,⟨⟨(R u32 Z1206 32),Z5010,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),Z5541,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,Z6416,Z2984,Z2984⟩,Z3824⟩,⟨⟨(R u32 Z1431 32),Z5136,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z5712,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3175,Z6614,Z3175,Z3175⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4275,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1502,Z5165,Z1502,Z1502⟩,⟨Z2305,Z5746,Z2305,Z2305⟩,⟨Z3233,Z6688,Z3233,Z3233⟩⟩,⟨⟨Z618,Z4679,Z618,Z618⟩,⟨(R u96 Z1650 96),Z5275,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),Z5895,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,(R Z7596 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z993,Z4861,Z993,Z993⟩,⟨(R (R Z1973 u70 70) u98 98),Z5402,(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6292,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3683⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5059,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2144,Z5576,Z2144,Z2144⟩,⟨(R u115 Z3033 115),Z6516,(R u115 Z3033 115),(R u115 Z3033 115)⟩,Z3862⟩⟩,⟨⟨⟨Z336,Z4375,Z336,Z336⟩,⟨(R u32 Z1533 32),Z5186,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,Z5774,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7097 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u6 Z680 6),Z4751,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5303,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6012 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3505,(R Z7740 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z4904,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z2003,Z5462,Z2003,Z2003⟩,⟨(R u115 Z2820 115),Z6332,(R u115 Z2820 115),(R u115 Z2820 115)⟩,Z3721⟩,⟨⟨Z1362,Z5080,Z1362,Z1362⟩,⟨Z2205,Z5657,Z2205,Z2205⟩,⟨Z3092,(R Z6549 u98 98),Z3092,Z3092⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z4507,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1578 32),Z5211,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z5824,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,Z7344,Z3328,Z3328⟩⟩,⟨⟨Z767,Z4773,Z767,Z767⟩,⟨Z1824,Z5336,Z1824,Z1824⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6134,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3560,(R Z7758 u98 98),Z3560,Z3560⟩⟩,⟨⟨Z1173,Z4950,Z1173,Z1173⟩,⟨Z2028,Z5526,Z2028,Z2028⟩,⟨Z2870,(R Z6372 u82 82),Z2870,Z2870⟩,Z3771⟩,⟨⟨Z1407,Z5110,Z1407,Z1407⟩,⟨Z2231,Z5692,Z2231,Z2231⟩,⟨(R (R Z3152 u117 117) u121 121),Z6580,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z4027⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z4579,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1629 32),Z5256,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),Z5853,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,(R Z7446 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4805,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5370,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2672,Z6244,Z2672,Z2672⟩,Z3651⟩,⟨⟨(R u32 Z1215 32),Z5015,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),Z5548,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6424,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3828⟩,⟨⟨(R u96 Z1446 96),Z5140,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z5720,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,Z6626,Z3182,Z3182⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u6 Z267 6),Z4307,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R Z1513 u85 85),Z5170,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2312,Z5750,Z2312,Z2312⟩,⟨Z3248,Z6700,Z3248,Z3248⟩⟩,⟨⟨Z634,Z4711,Z634,Z634⟩,⟨(R u96 Z1654 96),Z5287,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2460 48),(R Z5958 u68 68),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3462,Z7628,Z3462,Z3462⟩⟩,⟨⟨Z1022,Z4865,Z1022,Z1022⟩,⟨Z1977,Z5407,Z1977,Z1977⟩,⟨(R Z2786 u114 114),Z6306,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3701⟩,⟨⟨Z1281,Z5065,Z1281,Z1281⟩,⟨(R Z2162 u10 10),Z5580,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u115 Z3043 115),Z6532,(R u115 Z3043 115),(R u115 Z3043 115)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4391,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),Z5193,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,Z5780,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7129 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z735,Z4757,Z735,Z735⟩,⟨(R Z1787 u3 3),Z5308,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2483 112),(R Z6022 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3517,(R Z7744 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4912,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z2010,Z5476,Z2010,Z2010⟩,⟨(R u115 Z2830 115),Z6340,(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z3737⟩,⟨⟨Z1375,Z5086,Z1375,Z1375⟩,⟨Z2214,Z5661,Z2214,Z2214⟩,⟨Z3103,(R Z6556 u98 98),Z3103,Z3103⟩,Z3884⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z4523,(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u32 Z1582 32),Z5225,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z5830,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,(R Z7354 u98 98),Z3337,Z3337⟩⟩,⟨⟨Z773,Z4780,Z773,Z773⟩,⟨Z1840,Z5352,Z1840,Z1840⟩,⟨Z2628,Z6142,Z2628,Z2628⟩,⟨Z3613,(R Z7764 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R Z1195 u85 85),Z4978,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2038 48),Z5531,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2890,(R Z6384 u82 82),Z2890,Z2890⟩,Z3810⟩,⟨⟨Z1411,Z5116,Z1411,Z1411⟩,⟨Z2236,Z5697,Z2236,Z2236⟩,⟨(R (R Z3157 u117 117) u121 121),Z6592,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z4047⟩⟩,⟨⟨⟨Z548,Z4607,Z548,Z548⟩,⟨(R u32 Z1636 32),Z5262,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),Z5859,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3427,Z7459,Z3427,Z3427⟩⟩,⟨⟨Z941,Z4816,Z941,Z941⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5378,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2734,Z6264,Z2734,Z2734⟩,Z3660⟩,⟨⟨(R u32 Z1221 32),Z5032,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z5561,Z2083,Z2083⟩,⟨(R Z2998 u114 114),Z6434,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3832⟩,⟨⟨(R u96 Z1458 96),Z5144,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z5728,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3193,Z6640,Z3193,Z3193⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨Z308,Z4331,Z308,Z308⟩,⟨(R Z1517 u85 85),Z5177,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2317,Z5761,Z2317,Z2317⟩,⟨Z3253,(R Z6787 u68 68),Z3253,Z3253⟩⟩,⟨⟨Z654,Z4733,Z654,Z654⟩,⟨(R u96 Z1658 96),Z5292,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R (R Z5990 u68 68) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,(R Z7696 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4885,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1993,Z5415,Z1993,Z1993⟩,⟨Z2797,Z6316,Z2797,Z2797⟩,Z3707⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5069,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u74 Z2169 74),Z5585,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3052,(R Z6536 u98 98),Z3052,Z3052⟩,Z3872⟩⟩,⟨⟨⟨(R u6 Z357 6),Z4407,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u96 Z1558 96),Z5200,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2342,Z5787,Z2342,Z2342⟩,⟨Z3318,(R Z7135 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z739,Z4762,Z739,Z739⟩,⟨Z1796,Z5322,Z1796,Z1796⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6110,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3524,(R Z7748 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z1148,Z4926,Z1148,Z1148⟩,⟨Z2017,Z5488,Z2017,Z2017⟩,⟨(R Z2837 u117 117),Z6348,(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3759⟩,⟨⟨Z1381,Z5097,Z1381,Z1381⟩,⟨Z2219,Z5671,Z2219,Z2219⟩,⟨Z3109,(R Z6564 u98 98),Z3109,Z3109⟩,Z3979⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4539,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1602 96),Z5231,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z5834,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,(R Z7358 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4791,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1869 u68 68),Z5360,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2648,Z6150,Z2648,Z2648⟩,⟨Z3617,Z7792,Z3617,Z3617⟩⟩,⟨⟨Z1199,Z5001,Z1199,Z1199⟩,⟨(R u48 Z2045 48),Z5537,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,Z6408,Z2958,Z2958⟩,Z3818⟩,⟨⟨(R u32 Z1420 32),Z5131,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2240,Z5703,Z2240,Z2240⟩,⟨Z3165,Z6604,Z3165,Z3165⟩,Z4111⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z4631,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1642 32),Z5266,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),Z5864,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R (R Z7526 u82 82) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4825,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u6 Z1933 6),Z5391,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨Z2754,Z6274,Z2754,Z2754⟩,Z3668⟩,⟨⟨(R u96 Z1236 96),Z5043,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,Z5565,Z2110,Z2110⟩,⟨Z3009,Z6444,Z3009,Z3009⟩,Z3854⟩,⟨⟨Z1476,Z5149,Z1476,Z1476⟩,⟨(R u112 Z2275 112),Z5733,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3210,Z6660,Z3210,Z3210⟩,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4251,Z159,Z159⟩,⟨(R u21 Z1484 21),Z5155,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2287 112),Z5743,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3225,Z6676,Z3225,Z3225⟩⟩,⟨⟨Z590,Z4659,Z590,Z590⟩,⟨(R u96 Z1647 96),Z5272,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),Z5870,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3446,(R Z7592 u98 98),Z3446,Z3446⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4857,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1953,Z5397,Z1953,Z1953⟩,⟨Z2775,Z6284,Z2775,Z2775⟩,Z3679⟩,⟨⟨(R u96 Z1245 96),Z5053,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5573,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u115 Z3030 115),Z6504,(R u115 Z3030 115),(R u115 Z3030 115)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4359,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1523 32),Z5183,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z5768,Z2327,Z2327⟩,⟨Z3262,(R Z6863 u68 68),Z3262,Z3262⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4744,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1723,Z5299,Z1723,Z1723⟩,⟨(R u112 Z2476 112),(R Z6002 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3500,(R Z7737 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4899,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2000,Z5453,Z2000,Z2000⟩,⟨(R (R Z2813 u51 51) u53 53),Z6326,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3715⟩,⟨⟨(R u74 Z1352 74),Z5076,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2200,Z5649,Z2200,Z2200⟩,⟨Z3078,(R Z6544 u98 98),Z3078,Z3078⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z4471,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u32 Z1575 32),Z5205,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z5813,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,(R Z7313 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z748,Z4767,Z748,Z748⟩,⟨Z1818,Z5333,Z1818,Z1818⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6120,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3555,(R Z7753 u98 98),Z3555,Z3555⟩⟩,⟨⟨(R u21 Z1161 21),Z4935,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2024,Z5513,Z2024,Z2024⟩,⟨Z2866,(R Z6366 u82 82),Z2866,Z2866⟩,Z3764⟩,⟨⟨Z1400,Z5107,Z1400,Z1400⟩,⟨Z2228,Z5685,Z2228,Z2228⟩,⟨(R (R Z3131 u53 53) u57 57),Z6574,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4007⟩⟩,⟨⟨⟨Z519,Z4563,Z519,Z519⟩,⟨(R u96 Z1607 96),Z5250,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),Z5842,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3388,(R Z7434 u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4799,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1896 u5 5) u53 53),Z5367,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨(R u115 Z2663 115),Z6162,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3642,Z7801,Z3642,Z3642⟩⟩,⟨⟨(R u32 Z1209 32),Z5011,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),Z5543,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,Z6418,Z2985,Z2985⟩,Z3825⟩,⟨⟨(R u32 Z1432 32),Z5137,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z5713,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3176,Z6616,Z3176,Z3176⟩,Z4159⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4295,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1505,Z5166,Z1505,Z1505⟩,⟨Z2307,Z5747,Z2307,Z2307⟩,⟨Z3234,Z6692,Z3234,Z3234⟩⟩,⟨⟨Z621,Z4691,Z621,Z621⟩,⟨(R u96 Z1651 96),Z5277,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R Z5915 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,Z7601,Z3454,Z3454⟩⟩,⟨⟨Z999,Z4862,Z999,Z999⟩,⟨(R Z1974 u70 70),Z5404,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6294 u82 82),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3684⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5061,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2157,Z5577,Z2157,Z2157⟩,⟨(R u115 Z3034 115),Z6520,(R u115 Z3034 115),(R u115 Z3034 115)⟩,Z3863⟩⟩,⟨⟨⟨Z346,Z4379,Z346,Z346⟩,⟨(R u32 Z1534 32),Z5188,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,Z5775,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7103,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z694 u10 10),Z4752,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1765,Z5304,Z1765,Z1765⟩,⟨(R u112 Z2480 112),(R Z6014 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3506,(R Z7741 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u21 Z1102 21),Z4906,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2004,Z5468,Z2004,Z2004⟩,⟨Z2821,Z6334,Z2821,Z2821⟩,Z3724⟩,⟨⟨Z1364,Z5081,Z1364,Z1364⟩,⟨Z2209,Z5658,Z2209,Z2209⟩,⟨Z3094,(R Z6550 u98 98),Z3094,Z3094⟩,Z3881⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z4511,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u32 Z1579 32),Z5213,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),Z5825,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,Z7346,Z3331,Z3331⟩⟩,⟨⟨Z768,Z4774,Z768,Z768⟩,⟨Z1828,Z5337,Z1828,Z1828⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6136,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3572,(R Z7759 u98 98),Z3572,Z3572⟩⟩,⟨⟨Z1180,Z4955,Z1180,Z1180⟩,⟨Z2030,Z5528,Z2030,Z2030⟩,⟨Z2879,(R Z6376 u82 82),Z2879,Z2879⟩,Z3773⟩,⟨⟨Z1408,Z5111,Z1408,Z1408⟩,⟨Z2232,Z5693,Z2232,Z2232⟩,⟨(R (R Z3153 u117 117) u121 121),Z6582,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z4031⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z4583,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1630 32),Z5258,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2404 48),Z5854,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,(R Z7448 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4808,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5372,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2673,Z6252,Z2673,Z2673⟩,Z3654⟩,⟨⟨(R u32 Z1216 32),Z5017,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),Z5549,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2994 u114 114) u121 121),Z6426,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3829⟩,⟨⟨(R u96 Z1450 96),Z5141,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z5722,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,Z6628,Z3184,Z3184⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u6 (R (R Z269 u2 2) u5 5) 6),Z4311,(R u6 (R (R Z269 u2 2) u5 5) 6),(R u6 (R (R Z269 u2 2) u5 5) 6)⟩,⟨(R Z1514 u85 85),Z5172,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2313,Z5751,Z2313,Z2313⟩,⟨Z3249,Z6704,Z3249,Z3249⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4715,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1655 96),Z5288,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R Z5972 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3463,(R Z7688 u98 98),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z4866,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1978,Z5412,Z1978,Z1978⟩,⟨Z2787,Z6308,Z2787,Z2787⟩,Z3703⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z5066,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2165,Z5581,Z2165,Z2165⟩,⟨Z3044,(R Z6533 u98 98),Z3044,Z3044⟩,Z3869⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4395,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1548 96),Z5194,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,Z5784,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7130 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z736,Z4758,Z736,Z736⟩,⟨(R (R Z1788 u3 3) u51 51),Z5309,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2484 112),(R Z6024 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3519,(R Z7745 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4914,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2014,Z5479,Z2014,Z2014⟩,⟨(R u115 Z2831 115),Z6342,(R u115 Z2831 115),(R u115 Z2831 115)⟩,Z3741⟩,⟨⟨Z1376,Z5087,Z1376,Z1376⟩,⟨Z2215,Z5668,Z2215,Z2215⟩,⟨Z3104,(R Z6558 u98 98),Z3104,Z3104⟩,Z3885⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4527,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1599 96),Z5227,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z5831,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3339,(R Z7355 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z774,Z4782,Z774,Z774⟩,⟨Z1843,Z5353,Z1843,Z1843⟩,⟨Z2645,Z6144,Z2645,Z2645⟩,⟨Z3614,(R Z7765 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R Z1196 u85 85),Z4992,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2039 48),Z5533,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2891,(R Z6388 u82 82),Z2891,Z2891⟩,Z3811⟩,⟨⟨Z1412,Z5122,Z1412,Z1412⟩,⟨Z2237,Z5700,Z2237,Z2237⟩,⟨Z3158,Z6596,Z3158,Z3158⟩,Z4067⟩⟩,⟨⟨⟨Z557,Z4615,Z557,Z557⟩,⟨(R u32 Z1638 32),Z5263,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2408 48),Z5861,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3428,(R (R Z7522 u82 82) u98 98),Z3428,Z3428⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4817,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1924,Z5380,Z1924,Z1924⟩,⟨Z2748,Z6268,Z2748,Z2748⟩,Z3661⟩,⟨⟨(R u96 Z1229 96),Z5036,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2104 u57 57),Z5562,(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨Z2999,Z6436,Z2999,Z2999⟩,Z3842⟩,⟨⟨Z1466,Z5145,Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z5729,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3202,Z6648,Z3202,Z3202⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨Z309,Z4335,Z309,Z309⟩,⟨(R Z1518 u85 85),Z5178,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2318,Z5764,Z2318,Z2318⟩,⟨Z3255,(R (R Z6839 u68 68) u98 98),Z3255,Z3255⟩⟩,⟨⟨Z660,Z4740,Z660,Z660⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5293,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2472 112),(R (R Z5992 u68 68) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,(R Z7733 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u21 Z1044 21),Z4887,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1995,Z5416,Z1995,Z1995⟩,⟨Z2807,Z6318,Z2807,Z2807⟩,Z3708⟩,⟨⟨Z1307,Z5070,Z1307,Z1307⟩,⟨(R u74 Z2172 74),Z5586,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3054,(R Z6538 u98 98),Z3054,Z3054⟩,Z3873⟩⟩,⟨⟨⟨(R u6 Z366 6),Z4411,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u96 Z1559 96),Z5201,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,Z5788,Z2343,Z2343⟩,⟨Z3319,(R Z7136 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z740,Z4763,Z740,Z740⟩,⟨(R u115 Z1797 115),Z5328,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6112,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3525,(R Z7749 u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u21 Z1149 21),Z4927,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2018,Z5499,Z2018,Z2018⟩,⟨Z2840,(R Z6350 u82 82),Z2840,Z2840⟩,Z3760⟩,⟨⟨Z1382,Z5100,Z1382,Z1382⟩,⟨Z2223,Z5679,Z2223,Z2223⟩,⟨Z3115,(R Z6566 u98 98),Z3115,Z3115⟩,Z3983⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z4543,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R u96 Z1603 96),Z5233,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z5836,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3375,(R Z7360 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4793,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5361,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6152,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3618,Z7797,Z3618,Z3618⟩⟩,⟨⟨(R Z1200 u85 85),Z5007,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2047 48),Z5538,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R Z6410 u98 98),Z2959,Z2959⟩,Z3820⟩,⟨⟨(R u32 Z1425 32),Z5132,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2241,Z5704,Z2241,Z2241⟩,⟨Z3166,Z6606,Z3166,Z3166⟩,Z4119⟩⟩,⟨⟨⟨(R Z563 u67 67),Z4635,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1643 96),Z5267,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z5865,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3437,(R Z7588 u98 98),Z3437,Z3437⟩⟩,⟨⟨Z967,Z4827,Z967,Z967⟩,⟨(R u6 Z1934 6),Z5393,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6276,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3670⟩,⟨⟨(R u96 Z1238 96),Z5046,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5566,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3018,Z6446,Z3018,Z3018⟩,Z3855⟩,⟨⟨(R u21 Z1480 21),Z5150,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2279 112),Z5738,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,Z6664,Z3211,Z3211⟩,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4255,Z160,Z160⟩,⟨(R u21 Z1486 21),Z5157,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2295,Z5744,Z2295,Z2295⟩,⟨Z3226,Z6684,Z3226,Z3226⟩⟩,⟨⟨(R Z591 u10 10),Z4663,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1648 96),Z5273,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),Z5871,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3447,(R Z7593 u98 98),Z3447,Z3447⟩⟩,⟨⟨Z989,Z4858,Z989,Z989⟩,⟨Z1958,Z5399,Z1958,Z1958⟩,⟨Z2776,Z6288,Z2776,Z2776⟩,Z3680⟩,⟨⟨(R u96 Z1247 96),Z5056,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,Z5574,Z2136,Z2136⟩,⟨Z3031,Z6508,Z3031,Z3031⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4363,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1531 32),Z5184,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,Z5770,Z2329,Z2329⟩,⟨Z3264,(R Z6872 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4745,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5301,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2477 112),(R Z6006 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3501,(R Z7738 u98 98),Z3501,Z3501⟩⟩,⟨⟨Z1095,Z4900,Z1095,Z1095⟩,⟨Z2001,Z5455,Z2001,Z2001⟩,⟨(R u115 Z2818 115),Z6328,(R u115 Z2818 115),(R u115 Z2818 115)⟩,Z3716⟩,⟨⟨(R Z1355 u82 82),Z5077,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2203,Z5653,Z2203,Z2203⟩,⟨Z3080,(R Z6546 u98 98),Z3080,Z3080⟩,Z3878⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4487,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1576 32),Z5206,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z5816,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,Z7325,Z3326,Z3326⟩⟩,⟨⟨Z749,Z4768,Z749,Z749⟩,⟨Z1821,Z5334,Z1821,Z1821⟩,⟨(R u115 (R u113 Z2613 113) 115),Z6128,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,⟨Z3557,(R Z7755 u98 98),Z3557,Z3557⟩⟩,⟨⟨(R u21 Z1164 21),Z4936,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2025,Z5521,Z2025,Z2025⟩,⟨Z2867,(R Z6368 u82 82),Z2867,Z2867⟩,Z3767⟩,⟨⟨Z1401,Z5108,Z1401,Z1401⟩,⟨Z2229,Z5689,Z2229,Z2229⟩,⟨Z3141,Z6576,Z3141,Z3141⟩,Z4011⟩⟩,⟨⟨⟨Z522,Z4571,Z522,Z522⟩,⟨(R u96 Z1608 96),Z5252,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,Z5848,Z2401,Z2401⟩,⟨Z3390,(R Z7444 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4802,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1897 u5 5) u53 53),Z5368,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨(R u115 Z2664 115),Z6164,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3644,Z7813,Z3644,Z3644⟩⟩,⟨⟨(R u32 Z1210 32),Z5013,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),Z5544,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,Z6420,Z2988,Z2988⟩,Z3826⟩,⟨⟨(R u96 Z1440 96),Z5138,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z5714,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3179,Z6622,Z3179,Z3179⟩,Z4171⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4299,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1508,Z5167,Z1508,Z1508⟩,⟨Z2308,Z5748,Z2308,Z2308⟩,⟨Z3235,Z6696,Z3235,Z3235⟩⟩,⟨⟨Z622,Z4695,Z622,Z622⟩,⟨(R u96 Z1652 96),Z5280,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),Z5938,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3456,Z7605,Z3456,Z3456⟩⟩,⟨⟨Z1005,Z4863,Z1005,Z1005⟩,⟨(R (R Z1975 u70 70) u98 98),Z5405,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6298,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3686⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5062,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2158 u10 10),Z5578,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3035,Z6528,Z3035,Z3035⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4383,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),Z5189,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,Z5776,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7105,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z721 u70 70),Z4753,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1770,Z5305,Z1770,Z1770⟩,⟨(R u112 Z2481 112),(R Z6018 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3510,(R Z7742 u98 98),Z3510,Z3510⟩⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z4909,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z2006,Z5469,Z2006,Z2006⟩,⟨Z2822,Z6336,Z2822,Z2822⟩,Z3733⟩,⟨⟨Z1371,Z5082,Z1371,Z1371⟩,⟨Z2211,Z5659,Z2211,Z2211⟩,⟨Z3099,(R Z6552 u98 98),Z3099,Z3099⟩,Z3882⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4515,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1580 32),Z5217,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z5827,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z7347,Z3333,Z3333⟩⟩,⟨⟨Z771,Z4775,Z771,Z771⟩,⟨Z1834,Z5338,Z1834,Z1834⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6138,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3575,(R Z7761 u98 98),Z3575,Z3575⟩⟩,⟨⟨Z1191,Z4957,Z1191,Z1191⟩,⟨(R u48 Z2032 48),Z5529,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2887,(R Z6378 u82 82),Z2887,Z2887⟩,Z3774⟩,⟨⟨Z1409,Z5113,Z1409,Z1409⟩,⟨Z2233,Z5694,Z2233,Z2233⟩,⟨(R Z3155 u117 117),Z6584,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4035⟩⟩,⟨⟨⟨Z544,Z4587,Z544,Z544⟩,⟨(R u32 Z1631 32),Z5259,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2405 48),Z5857,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,(R Z7449 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4811,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5374,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2674,(R Z6254 u98 98),Z2674,Z2674⟩,Z3656⟩,⟨⟨(R u32 Z1218 32),Z5019,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z5550,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6428,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3830⟩,⟨⟨(R u96 Z1452 96),Z5142,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),Z5723,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3189,Z6632,Z3189,Z3189⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u6 (R (R Z270 u2 2) u5 5) 6),Z4315,(R u6 (R (R Z270 u2 2) u5 5) 6),(R u6 (R (R Z270 u2 2) u5 5) 6)⟩,⟨Z1515,Z5173,Z1515,Z1515⟩,⟨Z2314,Z5752,Z2314,Z2314⟩,⟨Z3251,Z6710,Z3251,Z3251⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4719,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1656 96),Z5290,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R (R Z5974 u68 68) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3464,(R Z7689 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R Z1037 u82 82),Z4868,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1989,Z5413,Z1989,Z1989⟩,⟨Z2795,(R Z6310 u98 98),Z2795,Z2795⟩,Z3704⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5067,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u74 Z2166 74),Z5582,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u115 Z3045 115),(R Z6534 u98 98),(R u115 Z3045 115),(R u115 Z3045 115)⟩,Z3870⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4399,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1549 96),Z5197,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,Z5785,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7132 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z737,Z4760,Z737,Z737⟩,⟨(R (R Z1789 u3 3) u51 51),Z5312,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6026 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3521,(R Z7746 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4916,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2015,Z5480,Z2015,Z2015⟩,⟨(R u115 Z2832 115),Z6344,(R u115 Z2832 115),(R u115 Z2832 115)⟩,Z3756⟩,⟨⟨Z1378,Z5091,Z1378,Z1378⟩,⟨Z2217,Z5669,Z2217,Z2217⟩,⟨Z3105,(R Z6560 u98 98),Z3105,Z3105⟩,Z3886⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z4531,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u96 Z1600 96),Z5229,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z5832,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3341,(R Z7356 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z775,Z4784,Z775,Z775⟩,⟨(R Z1865 u98 98),Z5356,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2646,Z6146,Z2646,Z2646⟩,⟨Z3615,(R Z7768 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R Z1197 u85 85),Z4994,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2041 48),Z5534,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2892,(R Z6396 u82 82),Z2892,Z2892⟩,Z3813⟩,⟨⟨(R u32 Z1418 32),Z5127,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2238,Z5701,Z2238,Z2238⟩,⟨Z3163,Z6598,Z3163,Z3163⟩,Z4079⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z4619,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1639 32),Z5264,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2409 48),Z5862,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3430,(R (R Z7523 u82 82) u98 98),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4820,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u6 Z1928 6),Z5381,(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨Z2749,Z6270,Z2749,Z2749⟩,Z3663⟩,⟨⟨(R u96 Z1232 96),Z5038,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5563,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3005,Z6440,Z3005,Z3005⟩,Z3852⟩,⟨⟨(R u21 Z1474 21),Z5146,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2273 112),Z5730,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3207,Z6652,Z3207,Z3207⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨Z310,Z4339,Z310,Z310⟩,⟨Z1519,Z5179,Z1519,Z1519⟩,⟨Z2319,Z5765,Z2319,Z2319⟩,⟨Z3258,(R (R Z6841 u68 68) u98 98),Z3258,Z3258⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4741,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5294,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2473 112),(R Z5994 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3491,(R Z7734 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4892,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1996,Z5417,Z1996,Z1996⟩,⟨(R (R Z2808 u51 51) u53 53),Z6320,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3710⟩,⟨⟨Z1314,Z5071,Z1314,Z1314⟩,⟨(R Z2183 u98 98),Z5597,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3060,(R Z6541 u98 98),Z3060,Z3060⟩,Z3874⟩⟩,⟨⟨⟨Z372,Z4415,Z372,Z372⟩,⟨(R u96 Z1560 96),Z5202,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,Z5792,Z2344,Z2344⟩,⟨Z3320,Z7143,Z3320,Z3320⟩⟩,⟨⟨Z742,Z4764,Z742,Z742⟩,⟨(R u115 Z1799 115),Z5329,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z6114 u82 82),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3536,(R Z7750 u98 98),Z3536,Z3536⟩⟩,⟨⟨Z1155,Z4929,Z1155,Z1155⟩,⟨Z2019,Z5501,Z2019,Z2019⟩,⟨Z2841,(R Z6358 u82 82),Z2841,Z2841⟩,Z3761⟩,⟨⟨Z1383,Z5101,Z1383,Z1383⟩,⟨Z2224,Z5681,Z2224,Z2224⟩,⟨Z3121,(R Z6568 u98 98),Z3121,Z3121⟩,Z3991⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z4547,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1604 96),Z5242,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z5837,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3378,(R Z7361 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4795,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,Z5362,Z1871,Z1871⟩,⟨(R u115 Z2659 115),Z6154,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3619,Z7798,Z3619,Z3619⟩⟩,⟨⟨Z1201,Z5008,Z1201,Z1201⟩,⟨(R u48 Z2048 48),Z5539,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R Z6412 u98 98),Z2965,Z2965⟩,Z3821⟩,⟨⟨(R u32 Z1426 32),Z5133,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z5706,Z2242,Z2242⟩,⟨Z3167,Z6608,Z3167,Z3167⟩,Z4123⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z4639,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),Z5269,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),Z5866,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3439,(R Z7589 u98 98),Z3439,Z3439⟩⟩,⟨⟨(R u115 Z969 115),Z4847,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u6 Z1937 6),Z5394,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6278,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3672⟩,⟨⟨(R u96 Z1241 96),Z5049,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5568,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6448,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3856⟩,⟨⟨(R u21 Z1481 21),Z5151,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2280 112),Z5739,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3222,Z6668,Z3222,Z3222⟩,Z4239⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26776 ok26776)
