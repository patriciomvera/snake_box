import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s27180 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 6862963493724590800912) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 945844441829752844) (lf 1417261) (lf 1417261)) (node (lf 52232104534031) (lf 7748371179367729233934) (lf 52232104534031) (lf 52232104534031)) (lf 68727329415253)) (node (node (lf 43433863553039) (lf 6715398556030482104350) (lf 43433863553039) (lf 43433863553039)) (node (lf 11437512784544570728470) (lf 10805788698) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 119311307415701) (lf 91269397528596) (lf 119311307415701) (lf 119311307415701)) (lf 139105067180253)) (node (node (lf 5838725143) (lf 9371765740242601426990) (lf 5838725143) (lf 5838725143)) (node (lf 4228309023) (lf 1044942876494856260) (lf 4228309023) (lf 4228309023)) (node (lf 138003407790235) (lf 135250265948186) (lf 138003407790235) (lf 138003407790235)) (lf 3309861)) (node (node (lf 105014032031887) (lf 9371900862525073948744) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754527527676485877768) (lf 9395421196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941701) (lf 108864805060676) (lf 1941701) (lf 1941701)) (lf 3375457))) (node (node (node (lf 84122371432583) (lf 6198817661073102192664) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709976289488437388) (lf 9529729038) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999913480378695822) (lf 9529802766) (lf 999913480378695822) (lf 999913480378695822)) (lf 2023543)) (node (node (lf 7600842263877932630150) (lf 8043681222930297585694) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639529) (lf 17248321572) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 891802890870751254) (lf 119311441748167) (lf 119311441748167)) (lf 1056895)) (node (node (lf 50029859676187) (lf 9371900848231422787630) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 1107996569813041226) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 115459727441956) (lf 16980353243) (lf 16980353243)) (lf 3457325)) (node (node (lf 1351717) (lf 9372026969911710318676) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 134149814779916) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016073) (lf 127556905664586) (lf 16712016073) (lf 16712016073)) (lf 3309929))) (node (node (node (lf 10403029131) (lf 6641539521041959993372) (lf 10403029131) (lf 10403029131)) (node (lf 3288703017) (lf 141303083024398) (lf 3288703017) (lf 3288703017)) (node (lf 16174948553) (lf 135249460641806) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445950812216)) (node (node (lf 6493974569610265067656) (lf 8855220874082240544808) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67623924883483) (lf 1318954) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901705) (lf 13153894422) (lf 8120901705) (lf 8120901705)) (lf 3514795)) (node (node (lf 981886983952621706) (lf 7896134304032744914996) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9445588753034933305504) (lf 5682236760618164142088) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 108862791794726) (lf 14967038111) (lf 14967038111)) (lf 3522881)) (node (node (lf 96218610196615) (lf 725160912994074632) (lf 96218610196615) (lf 96218610196615)) (node (lf 119860459298954) (lf 9002677718788222386190) (lf 119860459298954) (lf 119860459298954)) (node (lf 132507057627309) (lf 16779149434) (lf 132507057627309) (lf 132507057627309)) (lf 3277173))) (node (node (node (lf 112709673787531) (lf 9371846795140289593372) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 90170758299670) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 1062964970310483982) (lf 64327135158341) (lf 64327135158341)) (lf 67627683373115)) (node (node (lf 99516339658901) (lf 9372026945722454507560) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009373) (lf 14093533217) (lf 4094009373) (lf 4094009373)) (node (lf 104575551798932480008470554) (lf 747682203357724698) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3457297)) (node (node (lf 8117288054694580748428) (lf 8043699252721969889338) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 179226167328839) (lf 108860778528776) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810641) (lf 13288128554) (lf 1810641) (lf 1810641)) (lf 3244363)) (node (node (lf 128104984289447) (lf 141303082975240) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886871693) (lf 6125012664882062114830) (lf 130305886871693) (lf 130305886871693)) (lf 1974385) (lf 3416479)))) (node (node (node (node (lf 13355786375) (lf 8855220860888101011472) (lf 13355786375) (lf 13355786375)) (node (lf 11068316686594672508940) (lf 1157559254048997388) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6375989263) (lf 9076536752677232869390) (lf 6375989263) (lf 6375989263)) (lf 66528305913909)) (node (node (lf 1216014783430770703) (lf 8043564129339985739806) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135252682408119) (lf 1157533966220705818) (lf 135252682408119) (lf 135252682408119)) (node (lf 9003002018649834406084) (lf 107762072190996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445872510601273245884)) (node (node (lf 84628054252200188107210772) (lf 8855337970971087274030) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 1157562556342026308) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 9224470999834437779482) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227943)) (node (node (lf 999903581619609754) (lf 9372062992111659581512) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 128106595147973) (lf 6125012663782550487052) (lf 128106595147973) (lf 128106595147973)) (node (lf 1613989) (lf 15839297604) (lf 1613989) (lf 1613989)) (lf 3490145))) (node (node (node (lf 110511187370119) (lf 7895963151853741735960) (lf 110511187370119) (lf 110511187370119)) (node (lf 3154468903) (lf 1157532865903755278) (lf 3154468903) (lf 3154468903)) (node (lf 7583965261) (lf 945833992576647182) (lf 7583965261) (lf 7583965261)) (lf 13798732086116386258998)) (node (node (lf 1187857) (lf 8043708244528061857822) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 1157552658589745188) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 882796790993436694) (lf 135804653068499) (lf 135804653068499)) (lf 2105599)) (node (node (lf 3959676955) (lf 9298276001523035996206) (lf 3959676955) (lf 3959676955)) (node (lf 1564833) (lf 1157562557281550418) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 135250937036836) (lf 14832803997) (lf 14832803997)) (lf 3424565)) (node (node (lf 160532187643941) (lf 9372063002007264231514) (lf 160532187643941) (lf 160532187643941)) (node (lf 1663051) (lf 1062964970176266252) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 137452510462026) (lf 132506789159081) (lf 132506789159081)) (lf 3260783))) (node (node (node (lf 13624369291) (lf 9371657643955939688476) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 88520618491924) (lf 7583703081) (lf 7583703081)) (node (lf 6107603027) (lf 8560181040999756775438) (lf 6107603027) (lf 6107603027)) (lf 9445854497302812360920)) (node (node (lf 7674638256168252833928) (lf 9371765736944066543656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104466222637210) (lf 111061479538730) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384969) (lf 15570108438) (lf 14564384969) (lf 14564384969)) (lf 3211529)) (node (node (lf 51129237069845) (lf 9372026952319524274228) (lf 51129237069845) (lf 51129237069845)) (node (lf 178125984563269) (lf 7453124191697502322696) (lf 178125984563269) (lf 178125984563269)) (node (lf 778333) (lf 15839051814) (lf 778333) (lf 778333)) (lf 3227973)) (node (node (lf 100067236438150) (lf 1157515273314795528) (lf 100067236438150) (lf 100067236438150)) (node (lf 51132458688581) (lf 747675606019391502) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399170220) (lf 7748542345840383574084) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 8855419025868775440412) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025301) (lf 270358) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 9076842997451894620174) (lf 64327135043605) (lf 64327135043605)) (lf 139654890217690)) (node (node (lf 98966516727957) (lf 9371729710346070769708) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685107373) (lf 15570575464) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 9002758790178584969242) (lf 121510733439131) (lf 121510733439131)) (lf 3424537)) (node (node (lf 1302559) (lf 9150566947541339553850) (lf 1302559) (lf 1302559)) (node (lf 118211393151111) (lf 15838806024) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105561) (lf 1933354) (lf 2105561) (lf 2105561)) (lf 3457357)) (node (node (lf 101716168319113) (lf 1125988426656464904) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629901) (lf 7305604285601620901902) (lf 130306960629901) (lf 130306960629901)) (lf 9445818463007429755056) (lf 3539325)))) (node (node (node (node (lf 891803995215036551) (lf 7600959357463881646096) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 103915460010125) (lf 141296773808142) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439695047) (lf 7231871352502177021966) (lf 122609439695047) (lf 122609439695047)) (lf 13724918087124272185396)) (node (node (lf 113809185431687) (lf 7822230222052832739358) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655861) (lf 141303083122714) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 127553281785876) (lf 48934106488855) (lf 48934106488855)) (lf 8523800671)) (node (node (lf 119307280490633) (lf 7822347324439237607470) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292335) (lf 1157552660871446598) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 11006197796) (lf 6241820749) (lf 6241820749)) (lf 3424553)) (node (node (lf 270367) (lf 9372062994310682837068) (lf 270367) (lf 270367)) (node (lf 128107668906183) (lf 91268860657676) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 111063962566726) (lf 66528037642281) (lf 66528037642281)) (lf 3195235))) (node (node (node (lf 110512261177481) (lf 9371765728147973521432) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015105872015) (lf 1157536164438687758) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 1125977980355821582) (lf 7583965201) (lf 7583965201)) (lf 140204310192311)) (node (node (lf 82209907429036952849072140) (lf 9150566932148176764958) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 17248337958) (lf 16711622837) (lf 16711622837)) (node (lf 999917878962176198) (lf 1044926379994693654) (lf 999917878962176198) (lf 999917878962176198)) (lf 3187075)) (node (node (lf 120407194837147) (lf 7379535397975390371892) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 1157562558757945448) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 9224281854147646013476) (lf 6375989279) (lf 6375989279)) (lf 3391803)) (node (node (lf 12148121765) (lf 88520082333708) (lf 12148121765) (lf 12148121765)) (node (lf 1486246157188956235) (lf 6124985643284297842702) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 876619) (lf 135254024044626) (lf 876619) (lf 876619)) (lf 3408241))) (node (node (node (lf 42333143965709) (lf 6862999529118679597084) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 9933168660) (lf 16174686383) (lf 16174686383)) (node (lf 7718264915) (lf 9224263827654508593166) (lf 7718264915) (lf 7718264915)) (lf 2056315)) (node (node (lf 221207) (lf 9150485872852442087464) (lf 221207) (lf 221207)) (node (lf 137451571470490) (lf 141303619682346) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885013) (lf 16778215446) (lf 16711885013) (lf 16711885013)) (lf 3293453)) (node (node (lf 85837127663781805736280076) (lf 9371864823832450269238) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758963909) (lf 9076437670186895654920) (lf 13758963909) (lf 13758963909)) (node (lf 761937) (lf 7748515307749944885286) (lf 761937) (lf 761937)) (lf 3211591)) (node (node (lf 22542605918217) (lf 882794046778015752) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 891790796242731022) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523751471) (lf 9224480033421971603530) (lf 8523751471) (lf 8523751471)) (lf 3424633))) (node (node (node (lf 774704907479523466) (lf 9372026939125384740892) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1098981675520925860) (lf 111061479538710) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771155) (lf 9076897040647423164430) (lf 134704738771155) (lf 134704738771155)) (lf 139654822838458)) (node (node (lf 116560313417877) (lf 8855364991469339918380) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685058205) (lf 17248977012) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 1125984577425588250) (lf 138003676356819) (lf 138003676356819)) (lf 3473693)) (node (node (lf 34636696870927) (lf 9372062984415078187066) (lf 34636696870927) (lf 34636696870927)) (node (lf 117661570228358) (lf 1062958372837965832) (lf 117661570228358) (lf 117661570228358)) (node (lf 9445732885817342951584) (lf 945863679390810154) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391829)) (node (node (lf 8560081976655523119240) (lf 88520081621004) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132620) (lf 1062934183984447502) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8255365235) (lf 7526956208386795044880)))) (node (node (node (node (lf 40134926016521) (lf 9372026932528314974224) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877965025444) (lf 747686058359308302) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 999913480378728646) (lf 8560036925811680657422) (lf 999913480378728646) (lf 999913480378728646)) (lf 136905641074869)) (node (node (lf 113810124955783) (lf 8043618172535514284062) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639465) (lf 1125984577425514522) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 137448886583316) (lf 52232641372183) (lf 52232641372183)) (lf 9445881521099733975230)) (node (node (lf 7969822190145161560200) (lf 9371873826633658515502) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325151) (lf 1044946175029739594) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 1125990074983727140) (lf 6241755165) (lf 6241755165)) (lf 3244331)) (node (node (lf 1319071) (lf 9372026966613175435342) (lf 1319071) (lf 1319071)) (node (lf 128106595131529) (lf 111060070252556) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098088) (lf 134153707094086) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342691))) (node (node (node (lf 900812294115631238) (lf 9371864807339775852568) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 104465417232526) (lf 1157552657113350158) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448465) (lf 115458251046926) (lf 14027448465) (lf 14027448465)) (lf 136356019486902)) (node (node (lf 97316511015053) (lf 9372062969021915398174) (lf 97316511015053) (lf 97316511015053)) (node (lf 1531963) (lf 1044926383820439590) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 108856349114390) (lf 5973401625) (lf 5973401625)) (lf 3350935)) (node (node (lf 837756402579759242) (lf 9371846808334429126708) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2105529) (lf 1157562559697469558) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 891803990382428198) (lf 17114587355) (lf 17114587355)) (lf 3408193)) (node (node (lf 161631296618535) (lf 725156514947497992) (lf 161631296618535) (lf 161631296618535)) (node (lf 120410282221707) (lf 7453151216593801478158) (lf 120410282221707) (lf 120410282221707)) (node (lf 7181262891) (lf 135255500439656) (lf 7181262891) (lf 7181262891)) (lf 3506545))) (node (node (node (lf 1207006484530069517) (lf 8043618171436002656284) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686353) (lf 1157552657516003348) (lf 16174686353) (lf 16174686353)) (node (lf 14363033811) (lf 9002920913168100835342) (lf 14363033811) (lf 14363033811)) (lf 68727731871803)) (node (node (lf 3557007381) (lf 8855364989270316662824) (lf 3557007381) (lf 3557007381)) (node (lf 4094124061) (lf 17248583748) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 909835981346619414) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 121506572230805) (lf 9372026953419035902006) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468220762757857351) (lf 90169080578056) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 9076689888258703278118) (lf 1827025) (lf 1827025)) (lf 3408201)) (node (node (lf 89464347826477860678582280) (lf 909815644542287880) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130305886871749) (lf 129751901716494) (lf 130305886871749) (lf 130305886871749)) (lf 8523472943) (lf 3219847))) (node (node (node (lf 918828892453732493) (lf 8043537107742221467678) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9002857885867424645268) (lf 17248911382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330785941) (lf 945837291111366676) (lf 121510330785941) (lf 121510330785941)) (lf 14020102025499227422780)) (node (node (lf 30238650343447) (lf 7600869301964008489006) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341807) (lf 891820489163980868) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356763) (lf 115459056353306) (lf 138003676356763) (lf 138003676356763)) (lf 3522847)) (node (node (lf 52231030431767) (lf 9150512912042392404040) (lf 52231030431767) (lf 52231030431767)) (node (lf 57729259987013) (lf 8559928838321111941132) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007273) (lf 129755928674346) (lf 2007273) (lf 2007273)) (lf 3539287)) (node (node (lf 58827026571307) (lf 882794047046451212) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535523139655) (lf 738668407033200654) (lf 44535523139655) (lf 44535523139655)) (lf 2007157) (lf 7526983229984559317008))))) (node (node (node (node (node (lf 1130630) (lf 7527046280379342618640) (lf 1130630) (lf 1130630)) (node (lf 26941055131685) (lf 1157540562351046668) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214671) (lf 8560027918612425900046) (lf 5302214671) (lf 5302214671)) (lf 64329148440629)) (node (node (lf 43433863667727) (lf 6862972508620426952734) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 17248239642) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 9932455956) (lf 134704738771093) (lf 134704738771093)) (lf 139105067180221)) (node (node (lf 47832447049751) (lf 7896044228741662457902) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 1157552660737228868) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 137449289236506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326245)) (node (node (lf 122606218076303) (lf 8855419050058031251528) (lf 122606218076303) (lf 122606218076303)) (node (lf 99135754527527676485861384) (lf 882782497342144524) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941669) (lf 111063828348996) (lf 1941669) (lf 1941669)) (lf 3408225))) (node (node (node (lf 92918464454791) (lf 8043492068447412797464) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 10805690382) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 882783596853936142) (lf 999912930287337614) (lf 999912930287337614)) (lf 13798732086666477846614)) (node (node (lf 7600842271574581174410) (lf 9371846796239801221150) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639513) (lf 882795697723179044) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 909817289648668694) (lf 135804250415315) (lf 135804250415315)) (lf 1056893)) (node (node (lf 3959660571) (lf 9371927869829187059758) (lf 3959660571) (lf 3959660571)) (node (lf 1564861) (lf 1157552661676752978) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 127554355527716) (lf 14832853149) (lf 14832853149)) (lf 3506477)) (node (node (lf 29140078370853) (lf 9372062998708729348180) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262138234951729288) (lf 135249326424076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638012073) (lf 15839346762) (lf 15638012073) (lf 15638012073)) (lf 3342697))) (node (node (node (lf 13624254603) (lf 6862900449926877265948) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 1098966829294845966) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 137448483930126) (lf 14027399313) (lf 14027399313)) (lf 113643749955258445145505848)) (node (node (lf 7674566190327676371080) (lf 9150368779262130241576) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104751533025091610) (lf 141300398063658) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 13288128534) (lf 5973286937) (lf 5973286937)) (lf 3547567)) (node (node (lf 1286173) (lf 8855392017465150701620) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 6051171642093026263048) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 111061815083046) (lf 17114587343) (lf 17114587343)) (lf 3547567)) (node (node (lf 100067236446375) (lf 1157506477221642248) (lf 100067236446375) (lf 100067236446375)) (node (lf 119860593516682) (lf 9076464695083194810382) (lf 119860593516682) (lf 119860593516682)) (node (lf 16980484301) (lf 135256305746036) (lf 16980484301) (lf 16980484301)) (lf 3342709))) (node (node (node (lf 95118293049483) (lf 7822338307344378200092) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363716799950966136852) (lf 141298384551958) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 46734814781461) (lf 9002956941965119864846) (lf 46734814781461) (lf 46734814781461)) (lf 114248139091603013227069530)) (node (node (lf 117108525703317) (lf 9372062974519473537064) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389107757) (lf 14094180434) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 91269800181786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490065)) (node (node (lf 8117414157133615939732) (lf 9371864826031473524794) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393167559) (lf 111059801817096) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 13556596778) (lf 2105565) (lf 2105565)) (lf 3293515)) (node (node (lf 101716168335497) (lf 1157559253780561928) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724033677) (lf 693632410759413774) (lf 114912724033677) (lf 114912724033677)) (lf 13577380161131920359472) (lf 3441021)))) (node (node (node (node (lf 11208351879) (lf 7822230214356251344912) (lf 11208351879) (lf 11208351879)) (node (lf 11068316686594672459788) (lf 1157560353560641548) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300615) (lf 9224110705267177717774) (lf 114912858300615) (lf 114912858300615)) (lf 68727329169461)) (node (node (lf 87420906365067) (lf 8855220868584682405918) (lf 87420906365067) (lf 87420906365067)) (node (lf 135252279746726) (lf 909815645750247450) (lf 135252279746726) (lf 135252279746726)) (node (lf 8117540287063797563540) (lf 108861583835156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2089087)) (node (node (lf 84628054252200188107210760) (lf 9150485876150976970798) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 909835987185123398) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 91270471270436) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260711)) (node (node (lf 8191210140627843104910) (lf 9371873843126332932172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 110514274869385) (lf 84671790792716) (lf 110514274869385) (lf 110514274869385)) (node (lf 1099008067021340836) (lf 134153572876356) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 7527046284777389129752) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154468879) (lf 891801246435426318) (lf 3154468879) (lf 3154468879)) (node (lf 5436448785) (lf 1044913185855193102) (lf 5436448785) (lf 5436448785)) (lf 140204444672215)) (node (node (lf 9346855575561) (lf 8043735266125826129950) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 91270269976614) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 891803990382395414) (lf 135804116164807) (lf 135804116164807)) (lf 2105597)) (node (node (lf 6107160603) (lf 9372062977818008420398) (lf 6107160603) (lf 6107160603)) (node (lf 2105535) (lf 141303083761768) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 137449960325156) (lf 14832738461) (lf 14832738461)) (lf 3506485)) (node (node (lf 160532187676709) (lf 9298276037806919712880) (lf 160532187676709) (lf 160532187676709)) (node (lf 50033081294923) (lf 666610811652964366) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 127557442535506) (lf 136904835670185) (lf 136904835670185)) (lf 3285391))) (node (node (node (lf 909811796654784651) (lf 8043537106642709839900) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7583703057) (lf 141297176625172) (lf 7583703057) (lf 7583703057)) (node (lf 7718215763) (lf 1062958373240619022) (lf 7718215763) (lf 7718215763)) (lf 9445854497302812229816)) (node (node (lf 188437) (lf 8043618178033072422952) (lf 188437) (lf 188437)) (node (lf 137451705696443) (lf 141301337702442) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 1933334) (lf 16711885015) (lf 16711885015)) (lf 3293449)) (node (node (lf 33537051025421) (lf 9372062981116543303732) (lf 33537051025421) (lf 33537051025421)) (node (lf 178126521434181) (lf 8559928836122088685576) (lf 178126521434181) (lf 178126521434181)) (node (lf 778329) (lf 134151559610406) (lf 778329) (lf 778329)) (lf 3293509)) (node (node (lf 1384489) (lf 1157516372826439688) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 78068144324622) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584178255) (lf 9076843030437243453514) (lf 7584178255) (lf 7584178255)) (lf 3277175))) (node (node (node (lf 112710479126669) (lf 9150566931048665137180) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915996881045) (lf 1318934) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 9224416950041839468558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139654890217658)) (node (node (lf 116558702772373) (lf 9371765739143089799212) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685107357) (lf 17248878696) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 9076545766473557393434) (lf 138003542139083) (lf 138003542139083)) (lf 3490073)) (node (node (lf 17044242358287) (lf 9298140900131284402234) (lf 17044242358287) (lf 17044242358287)) (node (lf 117661570236615) (lf 134149546344456) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777825) (lf 16375513130) (lf 1777825) (lf 1777825)) (lf 3490125)) (node (node (lf 128104447385737) (lf 725157614727577612) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 7453178238191565750286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986913395) (lf 3359103)))) (node (node (node (node (lf 1122313) (lf 8043681215233716191248) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 725164211931660302) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 7305658328797149446158) (lf 113813078204559) (lf 113813078204559)) (lf 13724936101522781667380)) (node (node (lf 96217938927759) (lf 8043591150937750011934) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655849) (lf 1098966830100152346) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 15838904340) (lf 65426781003847) (lf 65426781003847)) (lf 8523800639)) (node (node (lf 972865490711117960) (lf 8855364992568851546158) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819292319) (lf 141303083483206) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 891802890870800420) (lf 8389369941) (lf 8389369941)) (lf 3522857)) (node (node (lf 270365) (lf 9372081008709192351820) (lf 270365) (lf 270365)) (node (lf 119310502125705) (lf 9395585036) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 115462009143366) (lf 62129453998121) (lf 62129453998121)) (lf 3228003))) (node (node (node (lf 110512261243017) (lf 8043618169236979400728) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 1044913185855119374) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 107761669537806) (lf 14027448525) (lf 14027448525)) (lf 139654621749462)) (node (node (lf 82209907429036952849072136) (lf 9298140884738121613342) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 1157532867514368038) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101266) (lf 1107976775717404694) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3219847)) (node (node (lf 102814874558603) (lf 7822257255745224917044) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105533) (lf 141303620665460) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 1062964971786879012) (lf 8523603999) (lf 8523603999)) (lf 3473723)) (node (node (lf 98967590600869) (lf 141302814277665) (lf 98967590600869) (lf 98967590600869)) (node (lf 1486246157188972619) (lf 666610812995141646) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 876587) (lf 137453047332946) (lf 876587) (lf 876587)) (lf 3441009))) (node (node (node (lf 42334217707533) (lf 7822230220953321111580) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 17248190484) (lf 11879686313) (lf 11879686313)) (node (lf 12470512453668972429395) (lf 7748542316153569624078) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 69827377979507)) (node (node (lf 679959) (lf 9298059825442386935848) (lf 679959) (lf 679959)) (node (lf 137451705688218) (lf 141303753916458) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368537) (lf 891820483057057814) (lf 14564368537) (lf 14564368537)) (lf 3326221)) (node (node (lf 85837127663781805736230924) (lf 9371873831031705026614) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295867589) (lf 81372987424776) (lf 14295867589) (lf 14295867589)) (node (lf 106390194915959185433296928) (lf 1062957275339587622) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227975)) (node (node (lf 57727112241189) (lf 1157532865501102088) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323595) (lf 909805195020648462) (lf 130306155323595) (lf 130306155323595)) (lf 7583948847) (lf 3449251))) (node (node (node (lf 918820095555379338) (lf 9372062967922403770396) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1098981675520925844) (lf 141300800765974) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119311307530389) (lf 9224470993237368012814) (lf 119311307530389) (lf 119311307530389)) (lf 2072701)) (node (node (lf 2080579607) (lf 9371873825534146887724) (lf 2080579607) (lf 2080579607)) (node (lf 16980091061) (lf 17248993398) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066907) (lf 107762474844186) (lf 122610245066907) (lf 122610245066907)) (lf 3490077)) (node (node (lf 52228882915343) (lf 8855355999663247949896) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 1062977064535916552) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 129755525972010) (lf 942187) (lf 942187)) (lf 3424597)) (node (node (lf 8560118005452542083208) (lf 9395511308) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707854107422429315212) (lf 9002704740385986658318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986896979) (lf 5829873768000938803216)))) (node (node (node (node (lf 40134926082057) (lf 9372062961325334003728) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 1157516373229092878) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8191291231262545068174) (lf 1062940781054312462) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980549845)) (node (node (lf 113811198697607) (lf 9297996769550045495326) (lf 113811198697607) (lf 113811198697607)) (node (lf 3825639449) (lf 1125984577896005658) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907479) (lf 7748542319452104507412) (lf 65427317907479) (lf 65427317907479)) (lf 1153061709118423230)) (node (node (lf 1269787) (lf 8855392014166615818286) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 1157552661139882058) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 107763145932836) (lf 8389369885) (lf 8389369885)) (lf 3309867)) (node (node (lf 1319069) (lf 9372062995410194464846) (lf 1319069) (lf 1319069)) (node (lf 128107132035209) (lf 115458116829196) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621357445551554600) (lf 135253218738246) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178857))) (node (node (node (lf 900812294652502150) (lf 9372026936926361485336) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 855780697969049742) (lf 129751901806606) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 127552879132686) (lf 14027432137) (lf 14027432137)) (lf 139654554370230)) (node (node (lf 114908697059469) (lf 7379481348182792060968) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638576050203) (lf 1157552658723962918) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 111055640805398) (lf 5973385289) (lf 5973385289)) (lf 3416479)) (node (node (lf 981871590655615114) (lf 7822338320538517733428) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1450145) (lf 76974940848136) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 945847186716180518) (lf 14967070879) (lf 14967070879)) (lf 3440961)) (node (node (lf 161631833489447) (lf 1157502079175065608) (lf 161631833489447) (lf 161631833489447)) (node (lf 119860593524939) (lf 7748299121773691174926) (lf 119860593524939) (lf 119860593524939)) (node (lf 16175177901) (lf 137454523727976) (lf 16175177901) (lf 16175177901)) (lf 3539313))) (node (node (node (lf 1207006484530167821) (lf 9297996768450533867548) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1482805) (lf 1098966829697499156) (lf 1482805) (lf 1482805)) (node (lf 14631469267) (lf 9076707889463073259534) (lf 14631469267) (lf 14631469267)) (lf 69827243696219)) (node (node (lf 5704687637) (lf 9150512894450206359592) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 13288874054) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 945866977925742614) (lf 67626072694859) (lf 67626072694859)) (lf 3326223)) (node (node (lf 121506572230797) (lf 9372062982216054931510) (lf 121506572230797) (lf 121506572230797)) (node (lf 1468220762757857351) (lf 91268592222216) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 8560235097389424853030) (lf 2105567) (lf 2105567)) (lf 3424585)) (node (node (lf 92919941079177) (lf 1157540562082611208) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 1098956382188781582) (lf 112713566560397) (lf 112713566560397)) (lf 1648386740367212590) (lf 3244411))) (node (node (node (lf 1171471) (lf 6862963501421172195358) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 141303619682326) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 84672327663636) (lf 134704470319301) (lf 134704470319301)) (lf 14020102025498824769596)) (node (node (lf 47830836387863) (lf 7822230230848925761582) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341791) (lf 1157533969039278148) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 127553684439066) (lf 138003407855819) (lf 138003407855819)) (lf 3178789)) (node (node (lf 86441664369572614550798358) (lf 9371873840927309676616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 40136939708425) (lf 81373255860236) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908933) (lf 1126010965704917034) (lf 1908933) (lf 1908933)) (lf 3359067)) (node (node (lf 1342130966160048171) (lf 1157532865769537548) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5302214727) (lf 90169483231246) (lf 5302214727) (lf 5302214727)) (lf 68727597867123) (lf 8043492064049366286352))))) (node (node (node (node (node (lf 9597689991) (lf 7379481334988652527632) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 1157552656979132428) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 1062939681542668302) (lf 6375989319) (lf 6375989319)) (lf 68727597867093)) (node (node (lf 1215997190170869775) (lf 7379481342685233922078) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 135802505322663) (lf 882794047985975322) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 129752304533524) (lf 121510330671253) (lf 121510330671253)) (lf 9445872513900345000124)) (node (node (lf 1253401) (lf 8043618181331607306286) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 141303083466820) (lf 8523341871) (lf 8523341871)) (node (lf 8191345281055680184474) (lf 9224281848650087874586) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162407)) (node (node (lf 855771900802187406) (lf 9298239987019668127816) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 114912455614661) (lf 891789696731103244) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007237) (lf 115461874925636) (lf 2007237) (lf 2007237)) (lf 3440993))) (node (node (node (lf 110510650499207) (lf 6715371531134182948888) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637770743847) (lf 9530515470) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965263) (lf 891790796242894862) (lf 7583965263) (lf 7583965263)) (lf 13798732086666477846582)) (node (node (lf 7600842271574581174406) (lf 8043699237328807100446) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639157) (lf 1157532867380150308) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 945846087204503574) (lf 135804250415303) (lf 135804250415303)) (lf 1056889)) (node (node (lf 6107144219) (lf 9150666020136072118318) (lf 6107144219) (lf 6107144219)) (node (lf 1564857) (lf 1157559258746617938) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 15839035428) (lf 14832804045) (lf 14832804045)) (lf 3375413)) (node (node (lf 1315079681447624741) (lf 9372026971011221946454) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8560262142083443769480) (lf 137448349712396) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 134153975529546) (lf 136905372803273) (lf 136905372803273)) (lf 3211631))) (node (node (node (lf 10403045515) (lf 7526983236581629083676) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 1157559254183215118) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 7453376396575170412558) (lf 16174948497) (lf 16174948497)) (lf 113643749955257345633878072)) (node (node (lf 7674638256168252850316) (lf 7379508369780556333096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001394393243) (lf 108862456250410) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 13556596758) (lf 8120901657) (lf 8120901657)) (lf 3383707)) (node (node (lf 15944730714125) (lf 9150539922645040398388) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 78074452492296) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 115459861659686) (lf 14966972575) (lf 14966972575)) (lf 3178821)) (node (node (lf 95668787273862) (lf 88519813021704) (lf 95668787273862) (lf 95668787273862)) (node (lf 1679437) (lf 9224038647673139658766) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 137455329034356) (lf 15906480301) (lf 15906480301)) (lf 3162487))) (node (node (node (lf 112710479093899) (lf 8043699236229295472668) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593222676) (lf 10804871190) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610181) (lf 9076743918260092289038) (lf 64327403610181) (lf 64327403610181)) (lf 114248139087094465260372026)) (node (node (lf 117110136316053) (lf 7600842279266732589100) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107741) (lf 14093918290) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 7305658335394219212826) (lf 121510733439179) (lf 121510733439179)) (lf 3522833)) (node (node (lf 8117414157133615939724) (lf 8043735281518988918842) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113812943986823) (lf 115457848393736) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810593) (lf 14093533226) (lf 1810593) (lf 1810593)) (lf 3342667)) (node (node (lf 128105521160359) (lf 1107974028146950152) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323533) (lf 84671925010446) (lf 130306155323533) (lf 130306155323533)) (lf 1153054011597390000) (lf 3473789)))) (node (node (node (node (lf 13355835527) (lf 9371765723749927010320) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 1157562552583929868) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 747675606287958030) (lf 114912858300559) (lf 114912858300559)) (lf 13724936103172250681428)) (node (node (lf 87420906365063) (lf 6862999530218191224862) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107989974287311014) (lf 1044923634571608090) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9003002018649834291348) (lf 111060607123476) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8523833463)) (node (node (lf 84628054252200188107194376) (lf 9371846805035894243374) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 1157536168196784198) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 7231871364596804927524) (lf 6241869901) (lf 6241869901)) (lf 3309863)) (node (node (lf 999903581619609742) (lf 9371900864724097204300) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128107132035271) (lf 1062934183850229772) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 135253084520516) (lf 1908841) (lf 1908841)) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 7600842268271616311320) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154436111) (lf 1157533965415399438) (lf 3154436111) (lf 3154436111)) (node (lf 7583965257) (lf 129751901880334) (lf 7583965257) (lf 7583965257)) (lf 140204444672183)) (node (node (lf 82208726765350394861289480) (lf 8043744273325080887326) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622761) (lf 141298384584742) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 909818389160312854) (lf 135804653068487) (lf 135804653068487)) (lf 2105593)) (node (node (lf 50031738740763) (lf 9372080992216517935150) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 1157559260223012968) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 7305793448880598712356) (lf 6376087583) (lf 6376087583)) (lf 3522871)) (node (node (lf 99517413531813) (lf 9372063014101892137072) (lf 99517413531813) (lf 99517413531813)) (node (lf 12175328519692063703115) (lf 5682263785514463297550) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1117024664621220008) (lf 15839412306) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3309935))) (node (node (node (lf 1155085) (lf 6862963500321660567580) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 9932382228) (lf 11879702697) (lf 11879702697)) (node (lf 6107619411) (lf 9002902898769591320590) (lf 6107619411) (lf 6107619411)) (lf 9445854497302006923448)) (node (node (lf 221205) (lf 7600959370658021179432) (lf 221205) (lf 221205)) (node (lf 1126004373065261210) (lf 127554154201130) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 16375513110) (lf 14564384921) (lf 14564384921)) (lf 3326217)) (node (node (lf 51129237069837) (lf 8043618185729653817398) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521466949) (lf 1062927586511929352) (lf 178126521466949) (lf 178126521466949)) (node (lf 778321) (lf 135251071254566) (lf 778321) (lf 778321)) (lf 3342661)) (node (node (lf 26940786663461) (lf 88519813185544) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249052440094493458444) (lf 9529638926) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7584178223) (lf 1126029662771691594) (lf 7584178223) (lf 7584178223)) (lf 3375481))) (node (node (node (lf 112711552868493) (lf 9298140883638609985564) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 2105366) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400518164) (lf 1099008060980887566) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1144052860663316666)) (node (node (lf 954862087519273109) (lf 7527109346167288709164) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16980091067) (lf 2105580) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 10335109146) (lf 121510733373595) (lf 121510733373595)) (lf 3391773)) (node (node (lf 34636696870935) (lf 9371927876426256826426) (lf 34636696870935) (lf 34636696870935)) (node (lf 113263121064070) (lf 135249057988616) (lf 113263121064070) (lf 113263121064070)) (node (lf 2105553) (lf 16509747242) (lf 2105553) (lf 2105553)) (lf 3277139)) (node (node (lf 6789194545579406164104) (lf 141296639590412) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8117504253868195217548) (lf 7748326143371455447054) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8255348851) (lf 3383707)))) (node (node (node (node (lf 22541666230281) (lf 9371846788543219826704) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884109) (lf 1157509776159227918) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439694991) (lf 7453232281387094294542) (lf 122609439694991) (lf 122609439694991)) (lf 139104933028053)) (node (node (lf 113811198713999) (lf 8043600158137004769310) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 1157559254988521498) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 134150351650836) (lf 47834326425623) (lf 47834326425623)) (lf 115457138711704186634616894)) (node (node (lf 972878685320454292) (lf 9150512897748741242926) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 17114325175) (lf 1157559257941311558) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 909817289648717860) (lf 6241820701) (lf 6241820701)) (lf 3162411)) (node (node (lf 270361) (lf 9150666037728258162766) (lf 270361) (lf 270361)) (node (lf 128106595147913) (lf 107761535320076) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 127556637229126) (lf 66527500509225) (lf 66527500509225)) (lf 3260771))) (node (node (node (lf 756688309946753158) (lf 9371846792941266337816) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 104465417232550) (lf 1044923633766301710) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027448521) (lf 108861181181966) (lf 14027448521) (lf 14027448521)) (lf 139654621749430)) (node (node (lf 82209907429036952849055752) (lf 9371927861033094037534) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 1157533967026012198) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101254) (lf 344086) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3252619)) (node (node (lf 120407060603019) (lf 8043618184630142189620) (lf 120407060603019) (lf 120407060603019)) (node (lf 1515697) (lf 141303754883190) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 11140415526) (lf 14967070935) (lf 14967070935)) (lf 3506491)) (node (node (lf 1368103) (lf 17248911393) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 81373390077966) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266891) (lf 15839592552) (lf 8255266891) (lf 8255266891)) (lf 3457393))) (node (node (node (lf 42334217805837) (lf 8043591149838238384156) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 945844442366623764) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 8560199055398266290190) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979483)) (node (node (lf 679963) (lf 9371846801737359360040) (lf 679963) (lf 679963)) (node (lf 4094124085) (lf 141304022384682) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 909834881834975254) (lf 14564270233) (lf 14564270233)) (lf 3211535)) (node (node (lf 86322065875085) (lf 9371900852629469298742) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561924391109) (lf 9126985736) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827037) (lf 7453376409769309945894) (lf 1827037) (lf 1827037)) (lf 3293511)) (node (node (lf 57727112241161) (lf 891801246032773128) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 945833992576483342) (lf 114912724082829) (lf 114912724082829)) (lf 8523702351) (lf 3506553))) (node (node (node (lf 918828891648401546) (lf 6715371534432717832222) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098979476296204436) (lf 115459526115350) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330785989) (lf 693635708220522516) (lf 121510330785989) (lf 121510330785989)) (lf 14020102025499227619388)) (node (node (lf 3691192343) (lf 9372026947921477763116) (lf 3691192343) (lf 3691192343)) (node (lf 12684992669) (lf 16778535034) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 108861986488346) (lf 138003676356811) (lf 138003676356811)) (lf 3522845)) (node (node (lf 52231030431771) (lf 9371864833728054919240) (lf 52231030431771) (lf 52231030431771)) (node (lf 44535120453701) (lf 78074720927756) (lf 44535120453701) (lf 44535120453701)) (node (lf 23757471850) (lf 129755660206122) (lf 23757471850) (lf 23757471850)) (lf 3490133)) (node (node (lf 8560118009301034123400) (lf 10805673996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707854109071898083468) (lf 9076491716680959082510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8255332435) (lf 6346391609265000529936)))) (node (node (node (node (lf 1188989886728896521) (lf 7526974227183351070744) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1062952877965025420) (lf 88520215838734) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 936862535504150670) (lf 9002758783581515202574) (lf 936862535504150670) (lf 936862535504150670)) (lf 16443416757)) (node (node (lf 6420178585566483398790) (lf 9371783745845017919518) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639541) (lf 1157516374705487908) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 10334978070) (lf 65426780905495) (lf 65426780905495)) (lf 1153061708849987774)) (node (node (lf 2080612379) (lf 9150539919346505515054) (lf 2080612379) (lf 2080612379)) (node (lf 516145) (lf 141303083515978) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 108862657576996) (lf 14832853205) (lf 14832853205)) (lf 3326251)) (node (node (lf 1319065) (lf 9372081009808703979598) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443769540) (lf 127552744914956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 137452242026566) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3211625))) (node (node (node (lf 900812294652559497) (lf 9372062965723380514840) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 104465350049934) (lf 129753177767950) (lf 104465350049934) (lf 104465350049934)) (node (lf 16174948557) (lf 15838855182) (lf 16174948557) (lf 16174948557)) (lf 66528440393833)) (node (node (lf 97316510998665) (lf 7527055300772736909352) (lf 97316510998665) (lf 97316510998665)) (node (lf 67624193450027) (lf 1157560355305472038) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901717) (lf 15838035990) (lf 8120901717) (lf 8120901717)) (lf 3449251)) (node (node (lf 981886983952629915) (lf 9371864822732938641460) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105521) (lf 5460875831733246869512) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 129753512493094) (lf 14967038159) (lf 14967038159)) (lf 3473729)) (node (node (lf 161631833538599) (lf 725157614459142152) (lf 161631833538599) (lf 161631833538599)) (node (lf 981897982156300426) (lf 8559955861018387841038) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104396091597) (lf 16376496244) (lf 139104396091597) (lf 139104396091597)) (lf 3473779))) (node (node (node (lf 86321394720907) (lf 9371783744745506291740) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864357) (lf 1107974028952256532) (lf 64325255864357) (lf 64325255864357)) (node (lf 14631485651) (lf 9224281842053018107918) (lf 14631485651) (lf 14631485651)) (lf 69827243696187)) (node (node (lf 29139004497941) (lf 8855392010868080934952) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 13557309514) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 1044946171204288534) (lf 50033349713947) (lf 50033349713947)) (lf 3408145)) (node (node (lf 103914386137229) (lf 9372080996614564446262) (lf 103914386137229) (lf 103914386137229)) (node (lf 179225630408775) (lf 9127149576) (lf 179225630408775) (lf 179225630408775)) (node (lf 1826977) (lf 9076743931454231822374) (lf 1826977) (lf 1826977)) (lf 3162443)) (node (node (lf 128104447402149) (lf 1044923633363648520) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629963) (lf 1107963581577740302) (lf 130306960629963) (lf 130306960629963)) (lf 1648379043382935598) (lf 3375485))) (node (node (node (lf 25840603766799) (lf 7527046288075924013086) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161687) (lf 738678859909857306) (lf 65425170161687) (lf 65425170161687)) (node (lf 117112149942421) (lf 90169885884436) (lf 117112149942421) (lf 117112149942421)) (lf 139105067245805)) (node (node (lf 47832447000599) (lf 7600878309163263246382) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341883) (lf 1157536168062566468) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 15838953498) (lf 120410684874907) (lf 120410684874907)) (lf 3195173)) (node (node (lf 86441664369572614550798350) (lf 7896161336625625464904) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259986953) (lf 693631310174011404) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908901) (lf 1099005860212703274) (lf 1908901) (lf 1908901)) (lf 3539291)) (node (node (lf 1342130966965354539) (lf 891801246301208588) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 43435743043599) (lf 7305649321597894688782) (lf 43435743043599) (lf 43435743043599)) (lf 66528306159701) (lf 7379454313390888255504))))) (node (node (node (node (node (lf 11208302727) (lf 7600842263873569800208) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 141303083008012) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302181903) (lf 9002749776382260445198) (lf 5302181903) (lf 5302181903)) (lf 68727597867061)) (node (node (lf 1216014783430656015) (lf 7600842271570151194654) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 104465954168998) (lf 1157532866709061658) (lf 104465954168998) (lf 104465954168998)) (node (lf 134704470204565) (lf 1098959680723828756) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513899808129212)) (node (node (lf 13745439023113) (lf 7600959373956556062766) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 1157559257807093828) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 1126029659550466074) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211559)) (node (node (lf 999887088878043278) (lf 9372026963314640552008) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 119310502125765) (lf 909804095509020684) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007205) (lf 127556503011396) (lf 2007205) (lf 2007205)) (lf 3473761))) (node (node (node (lf 92919001325703) (lf 7379454317788934766616) (lf 92919001325703) (lf 92919001325703)) (node (lf 25841409253391) (lf 882794047180668942) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 909805195020812302) (lf 5436465169) (lf 5436465169)) (lf 13798705064518622036022)) (node (node (lf 7600842271574514024582) (lf 9371864810638310735902) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639145) (lf 1157533966891794468) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 11140382742) (lf 122609976631495) (lf 122609976631495)) (lf 1056881)) (node (node (lf 50031738724379) (lf 9372026949020989390894) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 1157560358258262098) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 134151425392676) (lf 16980353237) (lf 16980353237)) (lf 3391797)) (node (node (lf 160531650773029) (lf 9372026973210245202010) (lf 160531650773029) (lf 160531650773029)) (node (lf 8560262142083443753096) (lf 1062958373106401292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 135253487173706) (lf 136905372803241) (lf 136905372803241)) (lf 3244399))) (node (node (node (lf 13624270987) (lf 8043492070646436053020) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 1125988427059118094) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 7748524301755060109326) (lf 1728595) (lf 1728595)) (lf 136905775554793)) (node (node (lf 7674638256168252850312) (lf 7896026211044618059816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001528610971) (lf 141300532297770) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 14093533206) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 33537051025429) (lf 9150548929844295155764) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459212463857270853) (lf 7305550239107557474312) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587295) (lf 127554489745446) (lf 17114587295) (lf 17114587295)) (lf 3195205)) (node (node (lf 100066833784966) (lf 1157509775756574728) (lf 100066833784966) (lf 100066833784966)) (node (lf 44535388921925) (lf 738668406630432782) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 137455463252086) (lf 139104127393965) (lf 139104127393965)) (lf 3211639))) (node (node (node (lf 112711552835723) (lf 9371864809538799108124) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 17247322134) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327672045637) (lf 9003056021156922195982) (lf 64327672045637) (lf 64327672045637)) (lf 140204578660539)) (node (node (lf 117110136348821) (lf 8855220876281263800364) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107381) (lf 17248698450) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 8560036932408750424090) (lf 138003542139091) (lf 138003542139091)) (lf 3408153)) (node (node (lf 8117414157133615890572) (lf 8855419042361449857082) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118210990497927) (lf 127552476479496) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777873) (lf 15570108458) (lf 1777873) (lf 1777873)) (lf 3391821)) (node (node (lf 128104447402121) (lf 1157560353292206088) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 7231817309306648477710) (lf 130305886822541) (lf 130305886822541)) (lf 1153054011328954544) (lf 3506557)))) (node (node (node (node (lf 13356032135) (lf 8043618164838932889616) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 725160913396727822) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 91268994875406) (lf 114912858267791) (lf 114912858267791)) (lf 13724936103172250681396)) (node (node (lf 96216999387271) (lf 7600869293167915466782) (lf 96216999387271) (lf 96216999387271)) (node (lf 135252682399910) (lf 1157552657918656538) (lf 135252682399910) (lf 135252682399910)) (node (lf 1761367) (lf 115458653700116) (lf 1761367) (lf 1761367)) (lf 69827243728991)) (node (node (lf 101715094446217) (lf 8855355985369596788782) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 1044943976006484038) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 7305658340891777351716) (lf 6241869853) (lf 6241869853)) (lf 3326247)) (node (node (lf 1318945) (lf 9372026965513663807564) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 90169349013516) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 137452107808836) (lf 66528037642313) (lf 66528037642313)) (lf 3162467))) (node (node (node (lf 110511187435657) (lf 7600869289869380583448) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524477583) (lf 909815644944941070) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 1098956382188945422) (lf 5436416017) (lf 5436416017)) (lf 136905775308983)) (node (node (lf 82209907356971112272592904) (lf 8855419026968287068190) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622745) (lf 11141390374) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 945847186716147734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105585)) (node (node (lf 6107389979) (lf 9371765743541136310324) (lf 6107389979) (lf 6107389979)) (node (lf 1548465) (lf 1157560359734657128) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 1062958374717014052) (lf 8523604055) (lf 8523604055)) (lf 3359035)) (node (node (lf 12148088997) (lf 9372081028500401651824) (lf 12148088997) (lf 12148088997)) (node (lf 1486246156383649867) (lf 6051198666989325418510) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1007723) (lf 134154512400466) (lf 1007723) (lf 1007723)) (lf 3342703))) (node (node (node (lf 24740957921293) (lf 7600842270470639566876) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 10805739540) (lf 11879702673) (lf 11879702673)) (node (lf 7718232147) (lf 9076689875064563744782) (lf 7718232147) (lf 7718232147)) (lf 9445854496202495295672)) (node (node (lf 679957) (lf 8855337967672552390696) (lf 679957) (lf 679957)) (node (lf 1126004373065261210) (lf 141302814277674) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 16509747222) (lf 14564368585) (lf 14564368585)) (lf 3178765)) (node (node (lf 85837127663781805736280084) (lf 9371846809433940754486) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 9002650693891923230728) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 137450094542886) (lf 761945) (lf 761945)) (lf 3162439)) (node (node (lf 31338833174565) (lf 10805641224) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249052440094493409292) (lf 882783596853772302) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8523751503) (lf 9076897073632771997770) (lf 8523751503) (lf 8523751503)) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 9371927859933582409756) (lf 112711552966797) (lf 112711552966797)) (node (lf 846777897163456660) (lf 107762944606230) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307530437) (lf 1126029658745159694) (lf 119311307530437) (lf 119311307530437)) (lf 138555311210682)) (node (node (lf 116560313385109) (lf 8043618180232095678508) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685058221) (lf 16375881844) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 129752707186714) (lf 122610245066955) (lf 122610245066955)) (lf 3440925)) (node (node (lf 52228882915351) (lf 9372026955618059157562) (lf 52228882915351) (lf 52228882915351)) (node (lf 117661167575174) (lf 137448081276936) (lf 117661167575174) (lf 117661167575174)) (node (lf 1712289) (lf 16778215466) (lf 1712289) (lf 1712289)) (lf 3293523)) (node (node (lf 8560118009301034123428) (lf 747686058225090572) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707800064226900869260) (lf 8559982882616152113166) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852679251) (lf 3539327)))) (node (node (node (node (lf 40133852274697) (lf 9371864802941729341456) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 738678859104550926) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 7748380186566983991310) (lf 122609439662223) (lf 122609439662223)) (lf 139104933028021)) (node (node (lf 96217938911367) (lf 9371765731446508404766) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639543) (lf 1157560354500165658) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 135249863294996) (lf 65426781003799) (lf 65426781003799)) (lf 1153061709118619870)) (node (node (lf 972878685320454280) (lf 9298086850338686091310) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819226783) (lf 1157562556476244038) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 129753378275364) (lf 8389369933) (lf 8389369933)) (lf 3195179)) (node (node (lf 270353) (lf 9298239990318203011150) (lf 270353) (lf 270353)) (node (lf 114912455598217) (lf 108861046964236) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098120) (lf 15839313990) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3309923))) (node (node (node (lf 900803498022609030) (lf 7822338305145354944536) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 96768768655502) (lf 1044913187533422606) (lf 96768768655502) (lf 96768768655502)) (node (lf 16174948559) (lf 111060204470286) (lf 16174948559) (lf 16174948559)) (lf 1144050661371592886)) (node (node (lf 79724190736521) (lf 9372026940224896368670) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 909818394999078950) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 107756703268886) (lf 8120901719) (lf 8120901719)) (lf 3318163)) (node (node (lf 120409073885339) (lf 7896107282434980642868) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515681) (lf 1126035157578367094) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 882796790993469478) (lf 14967070927) (lf 14967070927)) (lf 3350935)) (node (node (lf 30239724216359) (lf 141303619682337) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455051) (lf 7305577264003856629774) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266859) (lf 134155988795496) (lf 8255266859) (lf 8255266859)) (lf 3482023))) (node (node (node (lf 1206988891270283277) (lf 9371765730346996776988) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16174686381) (lf 1044923634168954900) (lf 16174686381) (lf 16174686381)) (node (lf 119861130461395) (lf 1062960572263907342) (lf 119861130461395) (lf 119861130461395)) (lf 69827377979451)) (node (node (lf 1220629) (lf 9371864816135868874792) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 13154656324) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 1044942872669356054) (lf 16711884953) (lf 16711884953)) (lf 3244303)) (node (node (lf 103914386186389) (lf 9371909859828724056118) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 84671522357256) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 7748524314949199642662) (lf 1827033) (lf 1827033)) (lf 3342663)) (node (node (lf 57727112224777) (lf 1157533965012746248) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849541) (lf 1044913185855029262) (lf 121509793849541) (lf 121509793849541)) (lf 8523702319) (lf 3187075))) (node (node (node (lf 918828892453707914) (lf 7895963155152276619294) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1098981675319459988) (lf 141302814277654) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007206611) (lf 9932292116) (lf 134705007206611) (lf 134705007206611)) (lf 114852675792889672658288700)) (node (node (lf 5838675991) (lf 9372062976718496792620) (lf 5838675991) (lf 5838675991)) (node (lf 4228341815) (lf 17249026170) (lf 4228341815) (lf 4228341815)) (node (lf 122610245001371) (lf 111061009776666) (lf 122610245001371) (lf 122610245001371)) (lf 3359007)) (node (node (lf 34636696838159) (lf 8855365006862502707272) (lf 34636696838159) (lf 34636696838159)) (node (lf 48933166964805) (lf 7305550241306580729868) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941737) (lf 1126008766681628714) (lf 1941737) (lf 1941737)) (lf 3539285)) (node (node (lf 8560118009301034107016) (lf 9396297740) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695823) (lf 6125057700878335901710) (lf 1695823) (lf 1695823)) (lf 13651140118578579005522) (lf 7379409277394614468624)))) (node (node (node (node (lf 1188989886728962057) (lf 8043483061248158040088) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1062952877763625100) (lf 141296773971982) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 999913480378728590) (lf 9076545759876487626766) (lf 999913480378728590) (lf 999913480378728590)) (lf 1135043461982617780)) (node (node (lf 7600770206283894702214) (lf 7600959365160463040542) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825541145) (lf 141298250367012) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038389123694614) (lf 11006148630) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2105473)) (node (node (lf 32437673631771) (lf 9298113871936450363438) (lf 32437673631771) (lf 32437673631771)) (node (lf 499761) (lf 1157559258209747018) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 111061680865316) (lf 14832853197) (lf 14832853197)) (lf 3391789)) (node (node (lf 1319057) (lf 9150666041026793046100) (lf 1319057) (lf 1319057)) (node (lf 7969930299079227113608) (lf 15838838796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145161) (lf 115462277578826) (lf 16175145161) (lf 16175145161)) (lf 3260777))) (node (node (node (lf 9597722763) (lf 6346391615862070296604) (lf 9597722763) (lf 9597722763)) (node (lf 3288719377) (lf 129751902593038) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 134149948997646) (lf 14027432081) (lf 14027432081)) (lf 66528440393817)) (node (node (lf 114908697043081) (lf 7600842277067709333544) (lf 114908697043081) (lf 114908697043081)) (node (lf 67624193450011) (lf 1157562554328760358) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 134148203560982) (lf 5973385241) (lf 5973385241)) (lf 3482023)) (node (node (lf 981886983818403978) (lf 7822347327737772490804) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105505) (lf 639585915353808904) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 107763280150566) (lf 17114587351) (lf 17114587351)) (lf 3506497)) (node (node (lf 100617059377319) (lf 1157503178686709768) (lf 100617059377319) (lf 100617059377319)) (node (lf 113263389532298) (lf 1062930885449515022) (lf 113263389532298) (lf 113263389532298)) (node (lf 139104396091565) (lf 16510713974) (lf 139104396091565) (lf 139104396091565)) (lf 3178869))) (node (node (node (lf 95117487743115) (lf 7600959364060951412764) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524299813) (lf 141297579147286) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 8560235084195285319694) (lf 1744981) (lf 1744981)) (lf 69827243499579)) (node (node (lf 46731190542357) (lf 9298239969427482083368) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107765) (lf 13557047370) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 90170288537626) (lf 67626072629275) (lf 67626072629275)) (lf 3440913)) (node (node (lf 121506572181645) (lf 8043681238323460374586) (lf 121506572181645) (lf 121506572181645)) (node (lf 179226167279687) (lf 107761266884616) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810649) (lf 13153894442) (lf 1810649) (lf 1810649)) (lf 3195211)) (node (node (lf 97318121824393) (lf 1157552656710696968) (lf 97318121824393) (lf 97318121824393)) (node (lf 121509793849485) (lf 6051225688587089690638) (lf 121509793849485) (lf 121509793849485)) (lf 1648386739964330030) (lf 3391869))) (node (node (node (lf 43432789811215) (lf 8043555122140730982430) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 88521021145114) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 7305649324896429572116) (lf 134704470319253) (lf 134704470319253)) (lf 139105067245789)) (node (node (lf 3691241495) (lf 7896026214343152943150) (lf 3691241495) (lf 3691241495)) (node (lf 4228309039) (lf 1157540566109143108) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855771) (lf 134150754304026) (lf 138003407855771) (lf 138003407855771)) (lf 3227941)) (node (node (lf 86441664369572614550765582) (lf 8855392028460266979400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259970569) (lf 747674506507763724) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007277) (lf 137454792163370) (lf 2007277) (lf 2007277)) (lf 3318163)) (node (node (lf 1342130966965370923) (lf 1157533965281181708) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 6375989323) (lf 7453223274187839537166) (lf 6375989323) (lf 6375989323)) (lf 66528306159669) (lf 6420241635954756255760))))))
set_option maxRecDepth 524288 in
private def p27180 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aac4ae849b12a226d421485170732004c356895b0d3e0cf419c832b0712254c5958591119207d40e489e1009a225c1e783ff0ece1aec36e87830aa6024c406824b1d3e02c2049c6a90ada0cfc19e80c7012a024c74e49e18d52126c4a88399002615b419f833d13c1255e354849b12a20e64009856d067e0cf44ab89e181922c4c406495792ae225e3548e9b067e010401f8e831522290444b816b14f1255e1cc80130ad215b41cf800312a71aa41cc80131d36156c19f833d06720ccc195800d06ce063472c8a7912ae225c07d883089370e640098e9b0d5215b42b48563067e0cf419c83330656126c4648953069e39ec1f583f50086000c00680c71cb2203400a883092a71aac354895d0d5a256c4aa86050d5e256424d88c90b223a6c59584b78af22cca24dc399002615b42b4849b0b1a0d441d3449b9d36168c59543ff8d521ab44ad84b712ae0d9c00143998d521ab44ad86af12b215b42b4833d06720e642c6859111920ffc1d3858903ed0ffe35486af12b21ab44ad83990b2223242c68e9b0d56257434f8eb31d6e00cc0188831101a0654262843113c2254428b8b13009a02d436e86df0dc21aec35e86bf0ece1ba43c383cf079a042c2a9834307fe254c6e989570c6e126c59a4b138d523a6c19e8333140e014c10e88ea93c31aa435789590d5a256c1cc8591119200c44068033106200ac75b8eb31d3615b42b18b1313c13ad60b28eb18092000a589c6a90d5e256421886ad12b613140ca804d016a1b7436f86e10d761af435f86ed0dd21cf43c3810b02f2215c582c065000505e635586a912ba1a7c2ad833f0656146c172855302a20c840bc811b0312225a4f0c35107e90e6674d86a90d5a256c35789590d56257434f89e116560e541cc8eb31d6a1ecc35e87d11d6e2c144aa8605097a1912582c6a90d5a256c74d89e11d6e2cac1ca8399160a2c4c1b9845f1d6212dc75ec35f1d770d2c75ccdf50e9d3ade15082a3119200cc4184eb19d362784595839507321aa435789591d663ad43d986bd0fa21ba44da86ad12b61aac4ae869f0ad2158c32286430bf2181c758848d125e042c07288309d6b3a6c35486af12b21a7c2b685630ab6178c2148425086225444a9880d07ea02dc2104eb38492092c464803110193ac63108e9b0d5215a42ad8b2b072a2c4c25a849d12ad3abe12584310bc53ab616f867a9d571f3c754c7e10fbd378e6f181fc9ccf11ac73387ce9d4b3a941a64ea78d621bec0d54ea58e9a1c0c0d54ea38e023a863bf874a9d3715fc35486ad12b61aac4ae83390666160c1388e9a9d3f01ec11c4e9d92a614c444b4e9b925e181c5784e9986921d162ba87451d2f1f5c3c74e959202174c4a94e938ad20cfc19c81149d2301040014e0b8796382a401c3cb040e02ac40146c78fae1b1a716c66909fe2a0a387c70f1c5a0d7a747c33d0656003c00682329d1b01140014e8b84c206aa744c6a90a8615c2743c523026a0592129c253035a07b273dc43b1cf539b673681529d0b156c2104e838656156c0c541338266000a740c04100e939fe2a986950fd61e0273cc19b0a4639e273ec4590a0939ee1a7839e9cf314dc2b849f993f227ec1a045e98d5e17a273bc3b5083539d639c83209bc315d46f081fa913f0ed41f84885913e020403f8884913f227c03e890686cb0d940014e73808201c2738c6c30f1939be35e87d09cdb154c37687e10f0539ae3f0871e9cd3066c295806f02c9399e3f087708f131b043c485529ccb145c10583cf0e461dae3c5876a8fd71fb43f54e638fc21c9a730c1f5001e0e9272fc3210e4e1f8439c4aa3954a2a8c1a04e5d890e09c22d5c5ab0c9d396e12982ef035a085a72cc19d1c8e15a41a047298fa61ca272bc1ad1cab0bbc1384e538b0639462c483ea830b06640c24aad869e0e9a555caab155a0d02727c309059139360078002949703a407884d31c8d29265248a4b0681392e1d78e499c0e07f208bc19d09aa045a723c19d022d1b5636a87d90ebd1c1e2ba87070371391604486d70ea5390e6ed875e9c830b9472046d78f921b5a397c7ed0e5d3906351851b0642054c39c8e3f8fc21bb271ec3210f6a1edc39e4e3b88fa116a4cec7c90fb5265e35786ab0d5226742e88996943f08a41168a1e8eab1dfc3aa4e39844e07fa38ece1b0e091ae635c871c9c6f16e471ac3b31c0e07fa719cdfd06b938c635c870e9c5f1c3c1b08e2d8d721d5a715c7d90da938a63aa877f0e19383e70785748ec31f243b047038d721c0a713c1ab1c4b386c38a476f8efe1dba3b6c7ab0ed9388e11481fa9c4315d4383c7070fb21e4270fc22d037938761bc835c95072a0c0688a6c9c371f5c37d4e198fae1b3a70bc47d01e1385635b83b09c27377c3b04e11816e001401f80a09c1f1e5c706c7630765382e1d88e099bee0d22703c71b0ec71dfc3b146b78ec615d435b87969c0b00fc701c00d000538061d98dff86c237f63a8875e9bf70ec46fcc34d1bef1d746fac7d70e8937ce35686a9095618ca359c7170d661c1c0dc4df1807e37be00280029bdb00fc0014deb8aea0d846f4c7910ea31f643a84de78aea37840ff47198f921c6235ac6b50f271e4c2ba4de5896218ca6f1c5751bc31c646efc7c90f25377638b8ddb8fb21c1a6ecc22914cd375e11485b303fd37561148ace9ba715b42b483630739) (q (ReplayFast.packedGroup 6 0x25d41f6804912960edc0238a151336031403f881a92eb1aa435686af135a0134033806102a623dc40d86f1048a10c405a84bb8d7e1b82216c6a90d5a1abc4d6869f0ada15a42b1855b073e262425d842d12c60fb4026803f1cda106c298899a92c71ab435485690ada0e7c4c4804912962a1c544837b138d138619e833906660cac72c86a90d5a257445c800110e615b42ad800512c6266c20d83b507c204ec270495d8ad2156c19f83390656391c002818c89c315b42b183ed07521ab4354895d117225d44cd83b5135204842968a87029e118437a84e10efb1b0c3be4975867a0ce4199832b1cb2258e35486ad0d5e26b401080050052009c40d898911c616b403f8593147125762ad833f065606224adc6ad0d5206942c080e110e60b944ac851301ae1a7c2b685630cf61f9c36086f302a6053c02683ed1296000c2bf895a9297046c35686a9067e0ee402389a91d06048445c40e18d5a1aa42b68563067e0ccc30f80e11296182c4ad800300ca0fb4024816492b72c54583856d0ad2256c014839e92b71abc35686a913120dec1bc89e3165a009c2d649598d5a1aa40c9819510e620f430f80e1136e182c4a549578dee05f2367c7ed0ded1ac635486ad0d5e26b42b6855b084a10c44cd881b0122106a300c75d0d621b3c02d41a58b02256435586af0b920ffc09986a90ada15a42ad833d06720ccc2c18577073a06943028b15160e2cb41a2859111aa07bc0fb8007042e000c021803f163e291420d83fd12f506962b68569073a080435686a9067a0ce4199832b12ae262457d8b0716062a8c2c986010c160df40d288e313a61bec0f786b1000e1e3c0018575067a0ccc10b8ac3008616e457e495987fe04cc35786ad0d5215b42b489ad0c0a16045838345130e15dc1ce49578d5a1aa42b6856906860d141ce89888f8f1f643e349558d5a1aa431a493d89360dfc49e49538086000a4a8c59511c1253e2c888d48c3f1ab435580e301c2187a41ac56d0ad20e9c35786ad0d5220ec41e88350b1e126c581893d86f62c42497c6af0d5a15a42b6839f0b5a1aa44c4883d11c6006c24d48eb8d5e1ab42d686a9135a20ec47089870b2a006c4ef426f86720ccc72e826e91af0d34464cea3035104ce0998aec8dcb1b0c37248a7850e024a44bc01513bd219e19c81f703de215e0038002907337a42ba4831846a08e440bc00b1bd920362b68569067a0ce40158e60806315b419f833d0062032238fc5751c260eba099c1330b061aac35786758b920cf4199821685bf0d2415ecea3034d04ce35586af0b921aa435689911326263c34f8563067e0ccc02682130e3e004c4068577106224f416f829d0afe2b4459689b70b1e16444ba88d7006200cc01588171072092c21884c5016a1b7436f86e10d761af435f87df0dd21cf433d8675021a0c8428d80d7057a219c0b1813312c520c62bf804d0d561abc2e482130e3e004c40685770d521ab44c88993131e0cfc19c8333165a26dc13c858f0b22035c4ba88d7005600c40198003102e20e4020803f00c6092c1518e83152a29144338e4102e2229a406c6ad0d522644355899306720ccc2fc86070c0a24f44c6827901ae039c07288671072064c28d82e502a61314151810d0f671bb43f086e68e3f1ab435489910d56264c357898f101a181c49e871f0f66164446b480d8d561abc2e482130d5a1aa44c8898f067a0ce42bb81f711ae16442bf8b2c8f6b1afc3da47b38d561abc2e48213009a1aa435689911326263c34f856d067e0cf419c83330bf2181413c898d01ae039c07288671072064c28d82e502a6131415186ed0d761b9c3d8810d0e3e235c12480150bc6205c212805f018e262c3adc09100051c7e35583390d5e1724109833d0aee07da24dc9d713a60de44ef43ff8afe2bb21ccc02300050e0e005800282f30cf419c8def03e9024e35786ad0d521a7c2b4856312b2256c049894f085a13042c7849b0732225c418819505460ffc47582450bc61ecc35e86e90eb605e408688c9070505e60bc804d0d52225c4188093129e15b419f833d0026005c064880c82f31aa435789590126253c21686ad12b6163c355895d07fe23ac34f82450bc61ed435f87870e7a1ecc35e86e90f621aec38f86ed07323a6c5998607125e0b8c44b88310546065424d84c106720ccc10581a104f2035c073810902f2215a1ffc6a90d5a256c74d86ab12ba0cf419983ff0c0e24bc0d8821891930d0c06b848c8e271b0c38948978732126c35486af12b21ab44ad8093129e163c74d86ab12ba15a42b18b2b1666181c49780e50af612321ccc579073112de0728e9289371aac354895d0d5a256c4aa860507ff3a6c25b83999d361aa435789590126253c356895b0b1e2caa049ce9b0d521ab44ad86ab12ba15b42b483990026024c4aa8605166616142bc83a681271aa435789590936254421486ab12ba145c1cc80131d361ab44ad869f0ada15a42b1833f0666255c1a18093074a16341ff8897101a092c2f187b10d761d9c1e7804d00a2215c0b380e7090e24bc3038b32912f1aa435789590732004c2b6833f067a031c04780911d290ffe2b68399002615a404983a50b1a255c1a186a90d5e256424d895108521aac4ae85170d3e0cfc19e89e1009a0f3c3b386bb0f62178c125880d1bda031a049c95706863a6c35486af12b2) (ReplayFast.packedGroup 6 0x91c019883b002a1ab44d682a3098a0654026855b067e0ce419580050012001c0c688b700d602d436f86bd0dd20e04085406b8d521abc2b6855b084e10844cc406994a6018635486ad0d5e26b4019883b0546131402686ab135e0ccc06b8061063e0b94171887111ea0554734806902662064215861f002e00544c388e10b462032030c0d70d521ab435789ad006620ec15184c5009a1aac4d7869f067e01842a8851b0a26145c43889a102660554073806f00d6252447a88190c0e090c17d8e83116e05dc322858d0c3e005c00a8987101a238230fc195021a02d41dcc6e90fa61b7a0bbc1950fa21f5435e86c10dbe1cec37580b1064205dc08442fb8d561aa435789af0d5a26b407389490c0e20ec2b4800d000a002c73d82fb130e15e400b89e280c31aa435686af135a00cc41d82a3098a1a7c030800d000a002c17d858d0c3e190c32286210bf203841dc461f81ae1aa435686af135a00cc41d82a3098a065402686ab135e156c19f833906561f3c3ea86bb0d821bb4375849b021221c40aa8189116e0e0607c88a686cf2684073894885f715b42b4833d067207d41d288ea81c31abc35485690ab60ce419584b5051a269407e809280c31aa43578033107615b42b485630ab60cfc195818d116e0bec30f80fb134a0d9c20d84b1096a266431083ff00c2038422a847d134e0fac09983ab1639038601986ab0d521abc4d786ad135a2684075860502aa2a540b58a4480c3035c35486ad0d5e26b4019883b054613140ca804d0d5626bc34f80e100c2004c1c089a08d8716141f5461f81ae1aa435686af135a00cc41d82a3098a065402686ab135e1a7c2b1855b14e604241dc86e70bf21aec37687df093619dc438865102aa142452f84df134d0bee35486af0ab60cac19f818d116e035c35689ad006620ec15184c5032a1aac4d782fb134a03ec08483b90dce17e435d883c85f71aa4357855b06560cfc0c688b701ae1ab44d6803310760a8c262869f0ad20d9c25884b5088e188417d85f908fe190473389a089831b043ba42fb8ab61aa4357803310760cac19f818d116e0d9c000856d05f63a141e14381821a2054373860707010d9e35786a90ada0cfc19e836900120d9c4cc80c7130e206400b807f137d0ee606b86a90d5a1abc4d6803310760a8c2628195009a1aac4d78a7b0212181430386e713420e064a486bb01ce1bb424d887085f71aa4357855b06560cfc0c688b70d5626bc35689ad0ad212c422a84fd1342181454a8a4502d629ea120c6a90d5e15b419e833f018e20642b4855b084e10bc2158999130e04cc20d83db073d02be35586a90d5e26bc35689ad0c0a181c4d080e512910196361872c80670cf419c83330656396402686af0d521aac4d786ad135a15a419f8339022a035c0198003004e00a44ae8021000a23842d68137116e206415089b314ee28e4123817702d63904547815510e100ce19f83390ad2045406b86ab0d521abc4d786ad135a156c195803f031a22dc019887101c6187c0328063134217243028b3280670644020804d0d561aa435789af0d5a26b434f83330a360b9424d86ed0d761ce405788f500662384150824106420c0417d80931c9e25ba019c6a90d5e00cc01689871032090c1dc40af8d561aa435789af0a360644026849b0de61b043f386ed0d761d6436e82e50086010401f80130d5a26b434f856d0ab60cf4195805f00ce2064099842b016a02bc11f824700fe249c4708999046600cc20d81bf130e0d5c26083811cda19ec0b9863d12aa2a5a1dcc6af0d5210bc0c986dd0ad20ce405a8013002e391c41d43b78d5e1aa42b68563067e0cf419983ed0772011c02483b7134e03140b28e831332206443888b700fe048450a483d8d3e1f7c33d4835962a29ec35786a90ad2156c59284b1103712544d248158546190408687d50d9f1e2c37546b1849213841bc8dd51575138655a8229158d03862bb80e084932b0c1148ab281c315a42b68581073e15fc03080d70d5e1ab4354833f067a06944c3898913021ac44d98b2d0c0e24e407380e510c220d415184e111aa092407088150192031c026803f1c82000c046808f11460c0c48644e1867a0ce427046b18b0215a4354856d073e06943568989067a0ce409b84e18b0607da1c1c0470705126e1728152884b181c75641a5927a126c57d837d16050186030860502fb15fc57841378d5e1aa409b858f12a104de35786a9129e261a070c591112d01862c081a50a26117c35786ad0d5226b44ac8061107a12fc07080eb084a04dc02683e100de01ac0aa88f71036091427086ad0d521a7c2b6855b067e3a0c20d88b9133614c403f8553016212ec3c34137884a000435686a90d3e15b42b1833f067a0ccc1f681650236138435880c50786266c40d8131026e22e44b8853100fe0bec2a9817d0d9e1e02358c56d1d0913860008005001624bc2bb8178884b1aa435686af135a15b419f833d084a10c4358899b10360f8404880c481c30694070845f0ada158c1f68563067e0ccc75a80ea885b1ba43e9878481c30694582845f01d501864ac86ad0d5216040d2851301ae15b42b1833f01c221cc172895b09c2000c21688b91296258c1f6806700c239cc01f8e829297035c2b685630ab60cfc195801312ea062402483ec885b1ab4354856d0ac60cfc19e842d0026))) (q (q (ReplayFast.packedGroup 6 0x20642b4855b130e23ac00b817713b612c440d89d6813713640358049028604fc04d80e681c3156c195833f031a1abc35686a90ad22574006800b107612c431980e081cf0ccc19582ca81371364045c6ab0d5219a2035c6a90d5e15a419f833900d6022c41d8115015e0ffc54a40978d821f9c33d408b80d21aa4357832b0ab60cfc0c480f3116d01f635486af0656156c034833f031222dc35589af0d5a26b434f85690ac6131415180fb134a115425985070c42194403e85f90c0e12244a4858904dd01f6172851b0cee3aac320406b81a201a635486af00460cf4199806900d6085c47a406b8d561aa435789af0a36064c03586bb0dda0ce4034869f0d5a26b43ef842512920ccc172867b0bf209e406b849b0c0a268403e80230ada0cfc19e804f10320314064800500060d4c1db407d80d2008c35786a9067a0ccc099807d044223d402a8a0680fb01a435586af004619d2034c58300d201ac35d87710d561aa435789af0a36008c35689ad0ada15a42b1833f067201f41fa8343069e268430284bd08da020606b80df022a20ea03ec133004627b401186af0d520cf41998055043a23d2034c06b0d761f7c35586a90d5e26bc172851b0d5a26b434f806901022682034c6a90d5e01a406b807d035e252406e8e93107501f635786a90d5a26b409b85ad14ed01a603e81a100d61aec39386ed0d561aa435789af05ca146c0c980230d5a26b42b6833f067a0ccc195849b029e046c04d8949012e2064062800501ce076c0f5817901160b2403488b681cf1abc356803b026e16b40728a58815b011c00140978d5e1aa4054804f012e23d204dc607053a099204bc1ad096e00f203ec06b0d761bb435586a90d5e26bc28d819300461ab44d6856d067e0cf40648819011e268404d85f90c0e252403e849b009e23d40d680ad130e23ac0728096815b008c35486af0ada0cf419f80c910321aac4d7851b032601ac35d86ed013617e403e849b00a204cc04789a10ad215f4556407d8d5e1aa404789a10ada0cf419f8023019220643b386ed0d5626bc28d85690ac6035c03e848d06860d3c099805108560f3a04dc6af0d5201ac35d87df0d5626bc172851b0d3e19ea03ec6a90d5e0cfc19c856901ae046441d80dd129215b419e8023019220644c388eb00fa06b402788f4812f1aa4357856d067a0cfc01180c9103215a419c81191386005c41d408f8d521abc3ef86ab135e0b9428d86ad135a1a7c040c6050cf501f635486af0ada0cf419f80230192206435589af05ca146c0c985690672054c4dd80d7002e046441d406b8d561aa435789af05ca064c01186ad135a1a7c2b685690ac60cfc19e86e70f9e01f44a4806b10761314151810b0212004c06b80df0192268440c8015002e23844c3808f034206b447a804f012e0e9c040848c812f090c1a1834f026610ac732408f8d3e0cf419c833304f207dc040c5f90b1a1912035c33f067215a408a80af00d501f635586a90d5e26bc35689ad0c0e01ae1ff8a7a80d3047c4b7406189560a22019c7d30dd100ae39d83208047008c00180411505008e35486af006620ec01580230016023c49380611bb2298a030c6a90d5e00ac019883b0046023445b800b06720cac1c040238d521ab435789ad0ada156c19f833d06720cac0638007004a008c0c681370b5a22dc1c08a7680571aa4357833d0656206403580610026001400480070056261c21780690b1a01f411d892680fb1aa4357855b06560cfc0c688b70d5a26b4019883b054613140ca804d0d3e08fc03e80b514221b7c07086bd0c421f4432140698d5e1aa40308007067a0cac002881900d600ac4c3842f0466249c004856d1d0a0204358406180d61aa43578819006620ec0bb8061130e005c03489bf13ae1abc354856d0ab61084203899880d3000419e83390016039c0bc406180d601a435486af1032018435689ad006620ec15184c5032a1aac4d7869f0ac60cfc19c8333101a16340e0807b0016026c4cc842702fe249c04b88b70a6202b418e824311ea094c4a4860701ba191443887cd02c61b1408d8956815b1aa435686af135a00cc41d82a3098a0654026869f06720cac05886df04821af418080ac82ff1aa435686af135a00cc41d82a3098a0654026869f06720cac11f80b10dbe090435e82ff015b1f4404986430c420a3204dc1c1001601ec035880d0b1a1aa43578033107620640bb80690d5a26b415184c5032a013435589af0d3e15a404c809b116e249c181823f048202c4056854d0856041c099817f1cf61bdc4d086c50c0a1f3432242418d521ab435789ad054613140ca86ab135e1a7c19c86df0dc21af435f87d10e7a1914190860705c6252412988f4838301ac0bb85690ada0e7c1208e85010301ac35486af10321ab44d68033107613140ca804d0d5626bc34f89990382249c040823f145a02c420283fb0dc228c435f83db0f0e04cc28b855283830cf419581c1047505de19e8339001e07d4073c57d03d901ae35486af10320004019883b032a01344708015048e01ac47580e70d7a1b7c05a80ad084e01ec4cc83650481039e12380150d521ab435789ad054613140ca869f0ada15a437487110fa2042c03783a50b1a076432181b50c420382037c0010d5e1aa42ad833f06560d940068999137e063403f88b680d71aa4357881911c2) (ReplayFast.packedGroup 6 0x67c0624161833605820b2c19b02c906360cc818c831306640c445e78d5e179a2f2c6af0bc91cee2dc83b08227067408946898d561a22327c6ad0c9d1a76354869c8c9b1ab4326464b8d5a192a324c6ad0c91061e0cc8186831706640c5469b8d521a6a34cc6a90d311a5e35486968d0f1aac34346858d561a1211dc19f04751c460ec83210e761f4c38847418642154c73887408ee7034c64f477186421d0c3a04759807e02dc03a474b83a606ea39cc5b31afd108e2118dc70bea36c2211c5f30be236ca20ec5751bbe1e9a11ec4230ab2107211bc237064e08f2396c5b1075d1bee37d845c8e4f0d742eac7510df9110e22181a68b971e3c2ba40238baa172c01146f995ce034c53646b78d6e0ecc26c86f908b91c3e2d88e0e8df71364707458f8d5a1aa4011899b0b1e25ea37cc48f1bd51bde6fe83b28de70de4377cebb06b91bb675c83488dd71aac354866a89371aac354849a8dd31ab435485690ab63792373c3790dc711841a546e182d2022236fc669157d0d1e1bc83468db71ab435486350c6609ec24783a08db31cdc36d46c58efe1b62360c77f0e960d3235fc49d06c11af65638acf06f22b0a212c2fb0849164e31e8626884b1abc21285930b2a16444bb45938d5e1ab44ca859312f11aee0ea81ba8d6b16c41d9469f8d561aa427d86688cf71eac3e546758012000a236c6ad08d9109635786ad084919963328ad289371404334446d88da126c461858f117519965658493158d19161b086418ea21c5a30ec6af026617444b946058356110e2ba8e970df5024e22180928bb71abc35482bc8b471f243d345318b5e17c434685308aa3376c3a3454d8e8a0d32298c6650d6a1f6a289c5af1bd511b635786ad08d912de4cd89150ba22652259c5b31bcd110e2218ab086cf1abc35686ab06cd10163aa8360826f1ab43548023026e10142c98988893716442c9890a88db24944608595121111163ca857488872bcc13f8a6c885b38840dd44278b721aac3548919122e195c32a8e34884b236446d858f1199101635686a9026e238a1ffc68d0bbd0f3e35786ad122a244c2c78906876f1d7c2ef83a38fb21e921d0ce2f03790e7e3cc857487031e442ba43679356237c2ca898486cb16e4725407f8b9e202403f888a86a7239c2e788e4867f23b4426805110010c7e11581fa863b08ac0ff42ff86f20d2217dc5d90ba6008a171c5751bd20d7215ec90712f617444bb429d910a2042137c19301be0a7c086426584aa031212cc7630f59090629c869c847f176c2c886248477111412c80c684670e842b383a2844310cc73b41eb8876147c2b841c1888603120d7c6ab0562185c32541678336059a0bfc2e50cf105ee2aa855907e105e6264853d086a15c20bbc17b09c61df437c415388fe116a08cc2a3098a154c2168108822b010c1de40e784522aea070c21d0b06085a064c70f037501ae0358354815f0af41a5409b842e0fb42e440978f72023e3c586e28103092c21880b080df01bc437885d025a2122037c06f113a04844b6407d9c7a178a037c127023e22d2013c2c103f9008e1ff8af10666008c2b1833f0d521abc013887102ce1aac4d786ad135a1814303836680d30114701402780461aac35486af135e1ab44d6856d067e0cf419c8333065601a40648e59103220ec013813300a226ec00a88e107fe282430389491cb6172450340278ada008c013856307da01ae2c083f080d31aa435786ab135e146c172801300d62684037806910761ab44d684c5054601f406e89490c3a1aac35486af135e146c172801300d62684037806910761ab44d684c5054601f406b80dd12920ce4199827280fb064c047406980de1aac35486af135e0b9428d81930d3e15a419f8339022a02bc034406f804e008c35786a90ada15a42b1855b067e0ce4195811b031222dc09089a70a0a01f441d8115015e0ffc23e8a09160e2c7c1f683cb026501ae01386ab0d521abc4d782e50a361ab44d6869f0ad2158c2ad833f06720cac30284bd00d6046c0c488b70242269c28485050ca2111c33b87e30d7a1dcc040846a80d71aa435686af135a1aac4d7860505ca146c0c9869f0ad20cfc19c809b10760454034c0d7012d009e35586a90d5e26bc172851b0d5a26b42b4833f067201ac08d806f002601a44d0809b1076009c08a409b897a064c15180df011f04343d9814e804f1aa435686af135a01a44d084bd0d5626bc302806f00d6012408d82e50a36064c0a1869f01ae053c00180eb0dda009c01486bb11c204dc3e782a10c8901a6037806b0d5e1aa404d89a709fa012403485690ac6023c1ff8488812f053c04b86f2811f1abc35485690ab60cfc19c832b00060014004818d096222dc4d280fb107604540578487106901be35786a900d6046c047806f1341023e35486ad0d5e26b419e832b06660ce472c883b054613142b6833f0046032440c86ab135e0b9428d81930d3e15a430280df011e053c35d86ef0dce1f3c35e810d0c8a1dcc00b858d08da261c1a183a680df1aa4357833d06560ccc19c80691cb220ec2b6833f0046032440c806b0136269c27e80490ad2156c00180e700de00544708177096203844d280fb116d01be35486af0ada0cf419f8023019220642b489bb00de014473d813281cf1aa4357833d06560ccc19c8e59107615b419f80230192)) (q (ReplayFast.packedGroup 6 0x1d6c4bb8379147113862b6855b049210642c186dc884f2c5c5848379166104ce2b4856d073a156c124841908861af40d286af0ac6163c270875b084e100c5168e1107da04cc2e7890e8eb715a42b6839d0ab6092420c8b11084a110c35e81a504561ac4516865383b6194a270c5690ada0e742ad82490832110c35e81a507f60de421380e709c208ac0ed8a390ca7384404d458f8ad215b41ce84430d7a16cc57d8b0307f60f3c2c783af0eea1d84329879281371abc355856d0ac60cf4199809a849316042bb82490b06176c36ec333067a085c2b4856d073a1abc35484430d7a1b7c376820706a71b741a988e88ddb0cf419c833306562aa45518379154d1b7e19e833906660cac50289ff06f227e236ec2fb0d5e1aa447885d111e5176e02183e1077d13860d286b108db001c0e24425884a11b2221c6af0d52176c17d89090b9e24321b3c7930aea1c6475081fb15861af41a442498ab615b421085810492160c1b34429840e110a1b3c0470db90926214875b038a09241b386df159e2c4407384e111791b7e2b4856d073a1abc23681370d62233a30ec3790c391b6e75c835c8493156c2b684210ad20e743ad86db085207141fb836704922b3c58880e709c11b6e35786ab067a0ccc2e48583042e1ff446944e1959e16cc1fb86ab0d520ed433486db16622cbc346878f125a248c3d786590d7207fa124c5690ada0e7423686b10492138430ec6ed06b90d9e3ad81c50ad215b41ce84290d5e1aac3548ab315762ad4236813706f218742e883b513060d9c32a86de8eb715a42b6839d0ab610840058005034a1d6c2c188668eb71abc354875b11762354467c5d1119d10a62ad856d0842011c35786ab0ad20cf419983c50b92160c2c08217073a10a436e87fd11a6002c002875b10cd234e0e2886700721d6a433ca9d15522a7c114846c8ffb02dc04881c50eb6272454e81d515511d6e3ad89df03a6272a3adc1d103ae2aea214c6af0d560f142e4833d06660ea40238583042e1b743ad804d0ad215b41ce807b085206943b3c00500711b7619e886688531abc35588cf11a61ff4214851701020f343b386dc82c305840b282f101dd26262af855709a6133473e49858a3a14224c0c00f039125ee11b8239001e09340e34979899e131c1b54977944e28a42b845998c7a16624bac3fb075d25ce1888288814f060411880a68da71b4c3b2497181aa30e24b7cb8b01aa2e6a4b6c48f12c7117c22c495d8c7a19c4337868b0ce6188c306848f08be115a4adc4ff08b92566063807492af034465449519d1a3a445bc494f940628041a0494b8c7a1672307c63d0c1d10f621e85e884af095c2f2470b8cf61c2a4a4cbe706f62d0249ec3fd075d099621f82649273033c640492f86e6123c1b7481b90361d92493c6b90f5d1afe1fd86be92330fec1d984d908ba123c4044913862208e2485c0d1179d0bb6338866905da1a2247bc2f30d1123d6155864a91db0ecc26c845a88ef11dc22d428f81a23292145c28f064a0a2a475c57511c33a8447048e7825a0222472c7930aea1d8475083b111c71364470c45b11bf117c1a641778a5a05da46dc4ff08b5236623c845a918711f422c845b06aa12841c284f091831c6c3d3cea10ec60d243d383ae89e3139c2788570917319bc34483230d3922de13f874a914f11d422d48a388f6116244bc4d908b911263c985750ec23a84224488b817201c23cec04102aa190c09d80eb01e20b1416381990f3910162ba83fd080921ce21b85e490e31d541af486f81a62f1a430c0d317a121760698cc0909b07840e248498276066c0ad8570907b1b1438d47978f261e5c2e5483b81a6330a41ac6d30e99206e35c81fa90330e141b648158f261c64711480d83a2069a404c3fb06c1200611387ed84fe06f23f0c0d3194d1f7e26c83b28fb7089c0de47d9819e2dea3ebc83906bd1f566fb83ae8fa71e4c113871903f51f460e8870688930d3422483b08f9f089c0fd47cd86fa0d7a3e5c27b0396071a3e4c1db03651f0631e86108f7f0ff46ff83ae8f6f0b143db47bd887e031a3dbc2c706811ece0eb81a68f57123c1fb83708f2f1c6470d87968f4b07240e3822303961e923d3c37307ee0db23d2c1fb1c4a069a3cec2af06811e6e70483ae8f331ae43cbc1a70eff07ec3a1c1cb0446071239bc63d0d4b0e043e386268d2b09ec31346438082055409f419587fa0d820c8c15501e105de0c8817680ff176403f4119832a0462137c4bf04dd05fe351817e8b571ab42d541938d4a190a0a8c19302a1053e0c9814e832f1a8434a40b5832e02d2058c1970161178e35385e2821b06540864109832a0422085c195021519de35186768cf31a8c33c46f58e861bd2369c7370da51b3639b86cc8da31dfc36846cb8efe1b2a3b4c7b70ed11c863db87208ecf1f843b347318fc21cc23bdc7ed0ef51e563d587c08f231f643ce46c98fb21b223c6c7d70f7d1e163eb879a8bef1ef42fb45758f2e15d22a9c78d0aa51e0e3c285528f031e0c2a9473f8f02154a190c73f06411cf639e83208f1f1a342d785de8167065c05947398b5e1ce2110c53704410906354824084cb067c13241c1833e0702040c19701011e2e3538eae8f0f066c7434253855a094a3bec2ad1cad1dd617d89968187067c06140c1833e0302063c19f018d058e0cd8162818b) (ReplayFast.packedGroup 6 0xb4a13ac277065a09d2320c64106b91dd61e283f7077d1d6e31288b28de3048442d441d883a177a376c8c906951bae1fb835c8dd3076c0e346df8a660c1c73f46bd90ca229408f89608d6313fc09d46af907e21fc093887a8d5b12ec37846278f221f1c2ce87cb0c4d1aae0ea81b88d531e4c2ba87610ede0ecc3d584528d3f0b040ff40c9893a09fc06446659bb6387a312c96b023e21b2311c4df058238da305c7630e01181e1e5871e8bf739bc3c145d78f1e17c420e45d1801e071a1b3c5f10eb60d9a2b6c04102aa01da2b4c1cb044611b22b1ce211c3d156e0028e8c895f012427e83c08937195444e442780860f6c1df43cf88fa11621dac00f06dd008e0118aec8077001c0ed803a86cf1a34311433d8f1a172a195c1ad043100c60e981b8804700c419e832b0b0220c4011433984c206a2199c2071d1505f60058e8c826f107c1b640938b72024a04dc5b11c29024e40d83ae8047008c2c1809a811704dc2e440238116008c19c808b066615dc2c085af084e0ce4045857306662c5c0498ad481170d9c57b817d06721a7c1e7808a86670ccc19583b4879f17ac2f786e9164d022e2b185810ad205f42fc869f09120ce42bb808b0ada0e7401882230d561aa42ad866b05721ba42578de70d7a2b2c332846112f90ed6375849b05910d9e2c1817d0bda022c2c083390aee00c411186af0d560ed42e483c507c20f3c2e58df506921b7c376820706cd0f3e35e8e98876b05f42f686510b020ce42bb85f900620cf419982170bb60fdc1da8ac70d7a0f3a1dac201044637821a9c37905c5022e2c0817d0062088c35786ab067a0ccc5618583076a1724100821700860f041a9808b161217b46f04353958616dc1a98b08876b160c2c08aa5067215dc561817d0062088c1e283e113f6081c2e883b51611174656185ed0b6e0d9a25bc63d0c45022e2c0808a876b0ed434f8afe876b160435586a90cd2140406a8a868117022c1a9c50109f62a1c06a8afe867300c4747833d065602b411c42fb8b6607ea0d2c75506b904de10081a682670a240e340938b660b8a018c17d0062024c35586a9066604dc09985b30b5e2b4c56a89550cd6126c72741378aee2baa099c133012600c40d2813710ce2b4a0d2c6ab0d5217bc2f688bd0cd213ec57341378d6204cc2c0803115b2172c70d8df5034a18143d981a704b6072c0e9813713ce11b455e41378bf215a42b18df309122b9c230860706960dcc09b41a58d6204cc049858100622b6435786ab067a0ce4199832b0402081c2e483c507c20d3450584611be6253a018c5770126160409986ad0d561aa42b685690ac6156c2f5803115862c0c2d9863d096e104c4bb822b12561a341cf8b090d721dd2073c701034d00c62fc85770126160435686ab0d5215a42b180310b6616bc56a8acf0cd213ec31e8489159611844d185d7123900c62f580930266172c22287850cf60694018863d096e104c1a9800f1302071413d81cb0c4a17442cc40318aee024c0998acf0456039c51c800f038a104c2ed8030834b17ac35887930b460e7c35c85770126160c19e8333034a2b3c1da85db042e281410382fa876b1aac35483f70f1e1dd459841a58bd61ac43c985a3073e1ae431080930d5e1ab435586a90c7a069425b892b0f1e0ed42fd81fb0402081c2e483e114190ed635586ad12521ac42fc80930b021abc35485690ac619a427d83b50912172448e82010c161812358c5831541164e2f585928ca708b40dc46078d5a1aac30344258ede3a842308425125e0d2a212c5ef08c2114a0f6c00906dd024e2b685690ac6156c19e83390b02160c46788d3117607b42bb83a70afe1224049841f06a6109432986b11605024e2c181330b021aa435580930cd2158c2ad88d30a0a026c0068e9091771aa435580930cd2158c2ad88d30a0a16042c1809b117604ca469c6a90d5638b404948cf8d521aac049866b0b02160c04d81330666003c4c08e911c9d024e0498af6917b17ac2f78b391be62ca245dc0410ce91e067548780812f1e2c04b808090cf37cc56580d314cd1be63a2834a8127024c37c47fd9c1a1c6a049c62106720cac14481330c421a344c080928df32bcc0998df30df112de0d286af0d5a1aa425b475b8cf6111236ec3b50a0504de35786ad026e17444cf88dd0b2a25fa358cb2308c22cb2329c6af0d52248448d85cf122100c60238413014200c41b64607923a247c30388fa86a70cf419c83330656287c1a98aaa8bf72b543468ad28b1f16e438f44e187021e442ce41338aee04ca221ce33075d0f3e56a8ad10bda0b8a1a9c22b0452286a17dc6af0d520d4a099c581026509260ed846c834b0bec35786ad0d5224942e7892a826715b42ad8249083215a41ce844302662c6c586837915f904ce2b4856d073a156c124841908861af42d981a50d5e1ab43558133078a172410084e107f60f3c58183cb0dbe38442c7857f03f6245c48a8b2d0e3217ec3c943cf8ad215b41ce855b0492106422181a5084a0f3c35886530b1d13862b4856d073a156c1248419088606945888afb0eb60f3c1e584030dbe384451641338ad215b41ce855b0492106422186bd0b66069435586a90266109c2708e110b1e1b743bac1ff057219aa36ec6ab0d521c6c3b1873b09b219a22c7c5690ada0e742ad82490832110c35e85630456)))) (q (q (q (ReplayFast.packedGroup 6 0x194406f4151833e06640a3832b023e1fec16c8081033610ac21886bd060e16f42e083030d5e013c0a8414d8e7a1d0425d814d01610cae0a38199023a226203ec24b086201f2183c199033621a408f88ae803706640cd81470aba0ca434c806f0ad60cdc3268687033e06742d385a5007a0cac18380150036204a195c1990336212c08f8878860f27a434689e485c3051c17089688607051c0cc819b0eb50b9608f885485c306640cd8822853f010c1e0426f8c7a189a123c2070c0905d62d9881482df12ac22e416d924e177a0b5c68d0c51052e02183e10781051e0cc819b027a2a020a2c47b08b502060cc819b027a0204540411989b63852084c4030456024a06fc69b01be196432b88b481bf126c44c409d801a0272040c0df025e020206fc0810332066c06f81251085037e0958081913615bc19d8247033a226c41980df12d21314151826f033621640cf880f033222640c783310aca0cec125843102321894344810901020b741708147029624d4477861f002a0cac4654109833a20cc0cf880f033222640b8816d06060c041dc8905129a15e4009801512fa232a040c1450862092c3a083210292053404786cf010205ac08441458496051208cc24b098a0a8c1728119028b05d40b9816f0642023c367886a82330b9428d84310496131415187410aa605c40b686e50102051408c40df84de226c0ce8833033621640cf880f0332226432a856b066e063c19885651372037c14f82950536232c4a689350bd218b44b3806f086214cc18386890c9616ac312862112be146c26186de860f0674419819b10b2066444c818f0bf2186430b89650c4a145425f878084df226c2b7833b0d4e091e2f2896681bf226c18389b9048e0674419819b10b2067c4078199113219540c783310aca0c8473a86cf1d52037c465801504de259433b86890c4a146c0bf40df91360c1c4dc8247033e203c32a85e901be10c44b34307833222640cd8307060201bc316894c9373066c44d885903322264198856505ba0b9449a89b90c49037e0ce8833033621640cf880f033222642b5818f064239d43678ea9085e257c2d5867712ca145425f80df0e8205bc084442f8d9e023c261842e8cef17e430a86250a3619da123c19f101e091c12588cb0bd2259a458c56b03320a7c14d8879112618642d547ef8ad60cdc0cc87ef0fd2065c310864b0bf21854458462b8aba0ca4315869c937706640cd82f705fa2254316806e9373185c34441af8332066c08f862d00de067c3fd843105b215ac0c781af11ea207c459866d0bf22cdc33b87e70d221e22316c55d065218b434e48b18cee22ca217c017085e04340a280b49137048c0cc819b108f04a442346558aba0ca4328869b0ca921ae04081450211208e435811f1161207e08f851b11651a1e0cc819b033a208c08f881e8bd315bc19d85a70bd119560cc819b00de159419886510d0e1bc432a81991132066c08e88588de306640cd865f0cae1d6a32ac19903361954378889a936f081c0d3492b886a24aa4dacae101a629a23ebc3790fad177611585b30bb904c6098852302c926ce2698488935f0f641e048dd880608b446e443586de10d41b8435b9d760d6a4d6c3c108660f0a4d5c67d0cdd26a628f83f0934f1e4437e41ed871607b24d2c5b30ae9268e27e845c90f710cc418845d10f6116a4d0c56f0aca0fac4cfc19f033601ca4cdc5af0e0d26660cf819906760ca4051809f001608d24cbc37306b926560cf8199001a104c04f49938e3a069a4c8c37b03a20b7a4c7c73b0b7239224c6c19f033a072c00a803d1371262e1bf837913a9253e00381e3038200f204ac43901290ab615682a5038d02961bf863d0696253c2ce40a3814600040524983872a00241b6421f956e09fc538421b84360cbc10f497f880e38724bac5b112e90ee615184c502160ee4059497d854e09340df81f492ef151c0c6496b899e131c1b7450b801e142c284853712c3129c1b84955841a08441684631862a14fc318869c929f3a843d0492f808e104c1df444184a222ec2208924925b19f4335403b800e00ec0e0c2a9038d00ee01a81c1007524ae1d3836e921f243c3e4c403080e36420c5c3190a8e062a374c0070f920a94374490f986a0fec61b4095849e025406247d58a6a243a3c0c7810ced14ae1e587d50699059e295816692530dfc1a44925801e0db2220c4410bcd248e6ca837b1b0d0fce007837087df0fcc2b083ee9243150c34d46cd8d9a1d3248fc37b06912476083801e90ff21fc2ce491b89f6117248bc1e708d9243e26481ea91f7100c1d948f387ae0e1c16948f1862615040c648e9880623761d986d501112356186818c91a711a41a548cf833e067400381db006923262c3848891870f141a648bd859604e245dc43704a2179a44ec3790b360d7443fc7550f41061e2a0818690f7131c29ec53d05a521b627d83c090cf18bc47a45ab856a16aa148c2f7052239d20a8c51b1d5238fc735867902a20b04104486589ae133431b485b89ae193a424c4fb08b520c628f852508b5206e03b807304aa031a3e5c55f02be1ede23c87ab81e203ac1578e4683cb079414181c68047008c461479d80461e723c1c023109113c601184f08ae3008c3db41eb804607aa0bcc02302f10d060118e7885a7008c2b842d180460d0213bc2d10646) (ReplayFast.packedGroup 6 0x316c30b8bd283f303b45fd829f0d0e19640768bfb053e16fc61a85770aea1d543c98761123207e22dfcc4b0aea1d5462b83fb1012123c37d429f982a193460940ed8cb2010c2df80ed0b6616bc14f83e110da30c214fc043147a16ec63740ed8a9a0f1425780ed17e603445ed40ed981e1a9c021854d078a0efc205829f09de139443684af073e1c0c3c98719187a15dc36786df03a616ac19c84a108aa03b416946df97de1abc61546cf948e31ac16984a10b551a9e35386bd0b6616bc628867718dd1af602182bf09f60f0c4d6854308411a9e021854d078a0a7c1df84ef0842159c21c86a68d5f0b046eb46a7808615341e283bf07ee0a7c27285751d420d2c1b9839f0e061d541a18c3506f60d842478459091a01d4039820101c6069c0e5803d168916fe32c86550b7e2f1a34cc37b069516fe2ba8ea1069a0f1425785be8d130de45eb46878b62311462b857703f1196632c83b917a919e64308c468cef15dc2ed83f70dde0de4615466d819e2eac0c883cc8cb3034c61c465790de300232ac5b317f119362d8857518363a842bb834b06f23062325c291182d18be28e8525078118362d98c0c8bc3074c30b459988be31c42348bc301e205545ee80d117e9022e13f8c3d0aee18b43a687a30f860d341e28c3b03a618f40dd85990c1a1c142f086731c36022a316ce3101a206ec0e881d316962fbc0048950875b13641d6462b83a6252a312c5b90765187e2f085c88c2f09fc0dd870b0b25183e22f8a4308d203b22d2cc3f08be118423485a48bd32ee42dc8bb28bcb0de41af45e387aa0efa2dec45f18e231942348bc30b7a11622e3c4ff0c85170e1bd8ebc8b7f03445ef45bd81de116c2668535096916ee27d886d10f60f0a137c7551d4209ba2d5c5751d420d2c085837306de00245a245a98a3a0b4a110cc45189a309462485b903a60e7c2a68703078a0ce40d38bb7040215b411045a781aa2faa2d2cbbb01e20554181459181aa2fca2a9c009072a0dba2a7c45f188a1524629454b88c230fa2a4c4ab08b114ce5f180d1179514be0d486090b3914862ba8ea10696146e1bc8c3a8a33130c5f741f998aa309c0e983790a3202bc1a581f90e8914661bc80310aa20d2a265c45f08b2123c3eb44c5977203c45e9815501a22faa261c2010ad90a6e22f846917622f240788155053512fe2da85b9186112ee24a87d6897303545f7449b86f21be223dc8d708c707445a6442f83a60de437644099842310c61d85b706a503b60ce819b01da283a200c5b718d50f3606a8be48773034c5e6436787be0b4a195c50700290c865e880d117d10c6e3ea83c2860f2f640688bf086072fb40688bd485f330b42db8c6e85c32eec2348c62857f010c15f403380860a7c1df803300f10afe27d886d02960f7c17641179c8e045c266836a854711842318bc0853703445f0429589f6052a148c0d3179109be1b087750699088606a8be883e717ac13741f18b5e0d9a0dfc5b111b906be02087828077076c01d419785aa0a420c7c38511e505fe2f5860e82d717ac3e0415183e60cd40f8414d8b720eba0a4c0471329051e18c8976824b0adc42d410d8996219a085c37f0695037e5de8c030672319a062c407045a0e82058c5f102d5020624e835e80fb1484342406f98920fec62a40338872031c062800300ee0024110401b8a721a6a00ac147002a04bc00a8147024a051c00a8199033604ac42140158336005442c81470332211a00ac14703320cac343811f00de01f400d831b057e26ec17084c501020c0c40f817f0fc600cc00a80d1021500560a3832b023e06640cf87fb0d0e01bc03e801b06360afc040881f060605fc3f3842f11421f943da82f911120bdc44a8013002a21e44be858d0b521e2c1834081828e0cac343811f00de01f400d89bb05c213140cc819b05f2222417b88950576067c3fd82d9010215740c7856f01be0c1c218810d0d5e171c45280510a3205243dc808f0ed61e2405883cd080201ec1d4841f115105260cf81990ff610c419d83290bc6164443c81bf04690436218804f04121c8c735808f0f6202d42f18013002a16344be887881bf06640cf87fb033616f42df88a500f201444f8407d833e06640a3832b023e1fec040819b0d4e1a8c18388b30b7a16fc452807900a226c2037c19f0332051c195811f0ff6092c18380810336090c2dd86ae803706640a3832b023e0b64343818f03360cc42b2801b0a96153c25c84bf098a130c45688ab05c2228431588b100de1dc43f786510de21854342401b8332051c195811f0d0e066c03e829505460a6c44a82e1112618b403780df0606207c33686f102fe1f9c3ee87eb021a14bc456862f003606bc183410d833e06640a3832b023e1fec0c787890862065c18386210035037e19885650c2e19c4342407d833e06640a3832b023e1fec16c8687010215ac0c7819b0ade1cf473a83210ed21b3c21788a102a2037c0a68741103e14640a485150d7a043445585bd00260d3c18383a70b1a01f20a6c1470656047c0cc88a10a9201ec0cc81470656047c0cf87fb010215740cd856f06521024454841f08420ea41b188ad0a5e01bc34d866f0b86229402883cc81bf063c19582d91cea05443b887e90e7a12ec0cf8199028e047c3fd80810aba066c194814d0162152402780510d5e1af42e383030cf2)) (q (ReplayFast.packedGroup 6 0x3c04b815f1d22093c1a084090956129c1698c3d0aee0f945fd80630e7a1e040ae811f024f02fc03c40638682057c0078409049e129c1698003008612ac247818708aa037c62083e50aee003c2228575073e1e5433d8ea10e0630ec1a5810b06e60db421b843900c601e410081a70396165434a81c680c70f94001815d00c6038c2e481270d0a25745a74187801e102412784ab0682057c25382d30006010c24780ef08b613640b1c00f1882058c0e382b31c8e0e3c1b680df07ee383c61b41638aee09ec1548e47071e0db406f83f7088a383c33d8c590b263152093c38f006d025e045806f001e19641a184090b42025c25584a702420634093832d051225ec4c0412782421e0416584ff11b61be40d7412186121dc208fc323065e0cb414481f7038d025e32c806f0116003c36f809717f610242d287b1008215dc1a185a10956061c3248163023e11542948be50242090442081271125090609682e48243214449a81211119047e22d8933128a2244291811e82c715dc2d084ab0c9201040c384a7091a116c4998945112214240b1811f90a6047c5f98bef0c7a2fd20b1c04102c60c8c34182410cd51ec60378e4d01151e0e634810b16a11e061648e4f0ee30c2c4c0409786861964037808b0b161b7c5fd85bf012d1b7e045806f0a43003c4a94409894225ac22c40978b4a0d0c1cf854d0e060f1436f81ab0396025a037c659011601bc61e8577081214823b5c5770de21da62ba8ea106960de41bd8bd71696034437d8bee8cef2f6c5eb8bdd167e13160eb80a4881330f4262840908b910062ed83f70aee19dc37783790801131661e8577098a11540a5852181be148228dc51b18691bc631a80d10bc518d65f585b917c5131661e857701ae03bc22d8125099a14d425a85e7098a14862908c348bcf010c2ed84fb0006001c72383250506248431a453d878626b429e406f8cb230f45fd86f100de179c22e475b8b62311239ec2151c9e0b2418581c88bcf16942bb834308b6131c37c848d106214a4293873d0bce172410081ab1c36037c2e5473d841e01e42e480bd04751be62b0856709191b9600381c680df1bc432c8c3d0aee2fec2d283430e7a08f437c84590b42133c268806f186a1b945e6473d8de219645fd85a506861cf422c85a10ace155c26984d1083618cc0a38bcd121e250444780fb105d1cf6378865917f61be62d284550df11bee0038e908df308f4487893e8de3196461e814b0813176c27d8c3507ee15dc20446e5893a31a462d83790b3f0fec377406f926e251c4a0806f06f2313431e8c4e87bf316463383918b621f5a0afc47902be03c21a0c19d033603a2128c36304a21b92127c00f08b20fcc21a845d08f225ac29b834105a6067407440978402169400781c507220f7c04b83f30aa610d42cf8079049e031a2cfc34108ae14a4246409784020e4400781c711ea0714188858d05120cd437289251306167c1c68543018e01e42948943012e202a372c36310e616b236fc1a90b4b169461f45a188b2117428e848c8a87129c51182d2872312841c883b487bf003c25583b507e610d42d083910c7218cc14285431242107c021886d07be13ec24684568d9f1d341a646bd979a1a9e0688be484a309442d64687842a083c168466d86f62d2a326c5b3185118ae1b983b48bc72f4c2dc8bca8b7f16c462b45bd917617222d2c26117691666069866c8a9f0de41a58ea10a3316c42ba43ad81a62f6215fc3f70de50a6e70d8df50f1a06a41a585950c2103b60678bb48117022c22f80ed0b4a0afc14d8c1d18b216c422285750cf61d543b183ad189a116424784ab18e22f6c13f80d101622fcc46d8c72875b16c422f83fb10120d742478345075a115a14dc44708be14641ab829b0b3216c42a78c5b18ae11642bb848f18aa17845e9459985361464234845f08b212ac2cc8bb503222f9461b845f08b613641c0879101a238541a28bd90c5615dc5eb451988d2117c28c84c58b62131228cc46908be15d43aa8459091e14640c883210aea1d5422c848f1012131228ccbb710122ee215fc5a501da117c5fb8c0717fe258c2d8848f088a15d433d876308b6301426c85770766300c1fd8bfd095630245e3827f0b250a566038461180103b6307845f01da169428c8369057e16f423485af18da0a5463945bd8b7a13ec0a58bbe857f117c2df84450cf6116424784ab18e22f6c13f862901621a2c15f8c728b7f117c23484450cf6116424784ab17862eac13f862901621a2c15f8bc486d3010c22c80f10006129c250815f06d2178c169451981da1af428c85bd8b6616bc61845198d7a117c28c8c73088a15d433d875508b2313422380430c1e123c1b083f707860efc27284ef07aa0b4c5ed84a30b7a09fc058451988be146422c45ab845200c228cc5750eaa146424783f706c230d228cc4690086183c22f83c3077e139427783d505a613340778bb483f316cc6148461185d03b6021860f08be3074306846108d2305c5d8845901de03c422d848f099a057c27782d307aa0efc1fb840b1bd6304a045c0ed0116037e2d88c36811730fc32c8bfb03f2303c04585ab091e12ac5e681d30c2e3102045c65917f607e460785751d4230f42bb834b06e60e7c381854d078a022c1b7800916962f5c0e8880d01a2146406f408b895631a40458bd6853f) (ReplayFast.packedGroup 6 0x136417c8c050b7e0d641fb8983060e306a1acc5bf1c1e315a190c15501d50be622c84a1094e116c02184e50cea0a44137833103360cdc075827884df010c12782d308160efa110c25b04de0884602426f80de096c0218c050cea306c13783c510da0be4183c5cb1c36118c0d442bb808619d2151cc5908c2314a137c47b183507860f0827084770f346304127983a118460b40978822093a03bc0710f7a01da045c2ef04310176031808b0546010402e832080eb09c417880ea80bb025c137845f08b201d415180410476025c137845f08b2123c22d830700ea0a8c00082ad04ea15dc02e827106620bc410a82bb09e20f9409342bb857615d428d887080bb000426684c901d6017401b42a380ea09d404b826f08be11640018007052203ac0aa83210477123c37882a280fb0ac43274075860e025c137845f08b2116c247825b00860f842ed803309f6000c1fb807d000e01d4100823b06c22ff46128c510b6e181211dc74f0ea2386c0d5835880eb172411d807486b32fe460585b707010c1e1838275008616fc00082ad00820d0c2c5809704de117c22c845b0a6a096c60285cb073e386c35c81a903960d640e282230b7e0ab422d839b04e20cc417880eb131214cc27881ff17e20b04637435984e20bc42a580ea860f025c137845f08b209d40018007052203ac0aa832104ea025c137845f08b2000c003829101d6055422d848f060e16fc1514291855e0a42183c4fd09f60be4151c3430aea1d541af837b1292034459f4291899a391a137c25b04de15dc148804305462ff4626875b18920c0e14d85ca85470a4402180410ed609ba148c26f0aee096c1488bfd1892000c0038b4706fe0a8a148c29104de15dc06f8768857f16c43a2810a857712fc62e85b7184d0a8e0eb86ec8543066c0cf8070852309bc04b83e1095e0c8413785db07ee15dc00180070dde0de4336403387c20cbc1788215006509be625826f0686162c2c681b504b631b41488001008216fc60285cb073e28fc51d8bf1185a386c6fa878d0d721e5c0d4834b0c22080c10281cb06f60a840e2871104460aec0ff429184de000c0038c57169a0dec2cf41e185e20bbc15181e084df312c04b80430006001c51e8b4d0b760dec1a58ea105f215d20c9c45b032611720f0c32f05e20bbc06380708327131c24641638d961c0204bc1e10cf201bc2bb80970772317c2a78c52812f19e403785db07ee15dc04b86f318bd022e031825b0116058c0c9826f17fa0a44609426f981e064c22f8459091e096c5fd826f0aee0afc1818c550b7230aa181c1d306f206a42ea835e857f117c22d84d908b2123c3eb857518aa1d541af83451c2909be2df845f08b6136422c848f0aea1d543b1835f068a09bc39d8c5684df3854613419388be116422d848f04b613ec13782bf0326304a15fc45f08b2123c22d84fb04de096c15f85770bb60fdc18183610e9e1d4470d83810352074c2d78c6a8607176c1fb857718320de41ac87510c1a0e0215fc45f08b613f4183426f97fa30142bb8c030caa1f5a0b1c0630116096c0b18bfd182609bc148cc45189615dc62481d30352386c2d885ca84df28ac609825b008616ec0c9cc51189615dc62481d30352386c2d785ca82c7018c12d819317f609bc2bb8163181d09be12d822198ae16c42a685cb078a386c0d5820104420104183422180ee2f640688bf102aa032c5df419380c6022c12d8043052209bc2bb83e10bb621b41fb8221057e10bc51b8a3317ae10040c942bf8de63062137c291183631b4031825b0686162c2c68043147a28fc51d85bb17b20be40c9c54d0b9615d470d8df50f1a09bc0d4834b0c22184c24e84910932073c1ba81930a2e17ea148cc050aee176c15f8c02811707840454221983a319c0e983790e4e06a2045c06300de15dc045829117fa304c1108c46852315dc12d86570522305c2178c5e852315dc12d829102c710bc61d408b8aee096c2ed83f70116058c60b8c5f085e311a0b1c861012f034c34486ee8117176c1fb857717fa1bcc601406f875a3182031c08b00c6117c3078c3d012e003c037830302be11641b4840908b603bc24784ab094e13640b182d28607117c61e809700de06441ef8c3d012e01bc22f819106050b8605f8074830f16cc1cf406f801e15dc22f806f0a420e4417086fb08b2061c24784ab086e30fc2348bbd0bd218f41bf862707010e460378521001e15dc22f845908b6123c25584d9086e0e440668bc0872311a45de8bb90bd20e0470a834503e5025e61e857708be025c0c8839103c21164247832101be1f5c61d459186060f7e2c88c62860711841814391987a15dc22f809701de04940c885db029614dc1c88459099a179c25a439188be16641814097987a15dc22f806f012e165422c845b091e16941ef8c3d012e117c037845908b6169424785950aee11a45de8391177116962ca806f0aee183c2ed84fd09ca13ec0bc82e104ee1694335846918ce31cc3248c2e8cd72ef45e28bb30c930de416089308a97133425a81e51c8d07862a58c3882670c9c19a81e1026516566268469176d0e6e0f380bf073600e221bcc7108d22f0a1b3c56709690b961f5881a85c32eb42348bf2854701dc21f8070849f0f541b34241882225820c3cb3d08d22d3a04bcc0708d22eba037c2a305c1018e045865900de))) (q (q (ReplayFast.packedGroup 6 0x2b1237bc33703320cc419d8329033a1bd45558a1d14ca16c4201822d0f7e20b407d88868deb042450c848584520fec04940ad890212141694005800a02b2260c4c103920c5c16846f386f23af22e6c3cb1bf5144620385de8983071c12681c8897b077c117846c85b713342698458852f0b0466f4245898e149c16941bb83a60de430e889d06ba1bbc3a787570ea2144470d87851c6206a42ce81bb03720b6c14b84bd0c12036c131872b098211ac2e6844b07010826122872104520822378c1d506fa0322376c22903711bae3658ea1003e0d2c08286e588be03ba36fc0e901de14a40b246db83a206a434fc71d037118be317869e8d9b1ed439946a98abe12d2048c0730872024440d469f898e14f234ac51d098e14d4169468987960ec2342c30d0595198e26d85b50cc51a0e165830d027519f629b82d28cf308b469b467782aa01da016c04d0059184e2d886128bf70ea42fd403b866a00ea25bc5eb096d009e2db8026895b003425646738b6e1a7a28dc0490a350e4602483908cdb02dc3b3466b82aa04e232bc2af04e1195604484d9057205a40a0464d8a02190a325c67d0cd1079e0f386e48293011c209800d0291091e2d982468c93131c31c4635850a08c40e4462d8b5e16cc6bb46278b5e34aa04ac0950071187e29f86968c2f1abc5b743ab87560d661ac86708bd316cc2f4431b8b5e0c6a309c5b31af1184628280148c1f16bc6bd460d8b6216bc6e645fb8b6216bc682432b8796081c4c742cd8652159419882cd065505261b6814906e1145e28b86328bd30e046ed82290fd90c6e222867b016105260a48413063624ba2f3c37f03aa042c366891c8bc7191c31945d79ada17c46b745bf988617b461f45a58b4a333a2dec30f0d39169e6d885eb1b5d16962f88cd08b3f353c2f88d4c8b3334042cbc5f11a051656715808884430f9411043ad9736081c1e587a70e021c6c1d645918dea1dda20bc417081e0b4a256c4ad082e0dc22a7c7a70e01152e280814a8a870c9c10c4533844e00c2297c5b10a43100c707451b8a020f02275c5af0bad09be2fa8d9c812f025c27a84eb04dd0f7e0e9822907bd01f603e8552894b00b45ba43c384460fdc04440978786025c1e04393894a0e4c1b745178c720c5449044dd992615fc64a42ab8556193a25fc3fd0dee065225cc557031912663b2897489231bac708447b99be118e2c18cfc853711a414d442f885e161c2c28d1a886f074c4db442f8bde0a542c48d8a884b34942c48d888803361c2c48d2287d3074c1efc99300610f361308dbc875b1dfc4db41d983b21c4c3dd439b9c8a0d720fac1f50365043622f810c872314041e1430386f60c0a1b4c0a900710d6e2388456854f072415381c486b31a2c2ef41e983d2099c0d943458bde36da183c5b31ad10c0e36d891e85f3072c01a42f3838a072415381f685e3348c0ea8d0a85bf075c29742bf86f60d72151c37f03ae0b7a14fc5f518850a562f78d2684a317bc61f423b86f6234a0b1c37906b5017602e8163067104361bd86ee80c716cc6ba405d86fa075c48e4033862e0622016c06304b60174019800f055a04342048c3d0aee09d411d84ab04e2047c19182f105e608541448981038e072c5fd825108be03ac016807907ca0fa42a142518dda235c1b983c50b7a249211dc00f0812096c1a183b507e6116422e843512560dcc22f847901ca14dc169819f142e00d40e586ec84430fa416941f98a6e2612086ce4d00821644086417f891e0fca086ce4d0082003c086895302fe15dc12d83cd18c6317c6148c53053616e42e5417f821a003c600829502fe2ffc2d88e4d00822f7c26e86a882ff301c007814b09b22fe421289a4824f0dcc1fb8924821b3934020823a80fb003c4c181e708da071c086825080df0dcc24783b480670174031825b00de15dc019812700fa117c22c845b091e12ac26c81f902fe08840e981a91c36172c14f85b91882178c30b8c2e853f0a7c62c422188b212ac2bb8c5518d22f5c13f862d0b620e7a0bfc577183a306460a8c1f0c7a30342dc85cb0c0a38543c2878d04020f141a2817f0b2e19cc30f41f997ee301c6018bff18122f1c13f85930cf611142dc8bf880fb018c02e806f0066049c2bb825b00fa303c0fc80091d2230ec0e981a91c361bc42e541f98aee0c0a093c04307c2176c09386750816066c40d407d80c600cc02e806f0aee096c6038a171806049c5ff82bf16860024204807d17f216e42e5878d02d63024255863308b211741b884350a3a3a22093c5db0296139417c841104de11cc13a403380c60174037857704b600cc1108295024e07e40e981a91c36172c2d882a28443018c02e803300de15dc12d82210c960c1c020835906d218d42dc80d518510da62e58e1b0352074c25c8c5e86b3169c62943078aee096c33a830386061bb40d48e1b0b9616c462a837f16910886031805d006601bc2bb8c0118062ffc15f8b43001219d40208bdf17f213742dc86a883f3317c2308c66806701bc2bb825b008600cc14a812703f2172c70d81a90cea0c0a019c06f0aee096c32b8221057600cc18181a90dfa1c0470d8ddb1d421dbc2e58307037609ec1ac867704fe1e0a1acc639056209c2183c14b09b2123c229864c8607074c0e88b4a8443307460c860d060501be12d83430b1601bc110845f08b6) (ReplayFast.packedGroup 6 0x67c0cc819b00a6211402787f880a7067c0cc819b00aa014c3f94051833e06640cd887d107e01443fa41af87961cea06ece270f9d01fe0658a6a802b0cc419482cb15ae2bd456085b700fe0a7400a84d9033606740ee81af15ba27d407583cb08be37ea03fcad700fe2bbc198856b066e1594139848d149e11a406e829d03ba06bc56e83cb13e901fe03f8a6b033606740658a4f08fe03aa0eec199033601240ee813a86771d940a640dd8336067449d886301ba20da166c4fd009204ea164c70110190a863898a80851b08b427542579c360ce210fc1d10351087605582070ffd07be1a08e3883bb13f4280807e835f0104033c19f03360a840338072813b0cc419484fb002a0b2404e83310652012416440838336067423e80ea80ff01fc0cc819b06620ca412b82cb009204e203fc55d059901862f58792802f01842be833b065215742b781af083201fc11c8061002e233c2b583a503ba020c2c4821e83bb15ac0308017119e15bc0d783a50aba106403f819f033628bc4de8a3501be28ac51e81ef06fa084c221881110be01444f5407f802e01840cf819906620cec005807f013d06be2ae856f002e07740d784ab07e60a3420f41af802e003c0308331067606bc2c18e910439077600b81dd051b01840058331067637b4146439d845613aa1c4c40304560ffa10fc3890df22be20eec017066e0cec194828903ba08e44c041dd86520cec11c8329066e0a240308017119e077456d821f144507760ee81c2843f273c10f8ae8846b16e40fd421f8ad615742b7835706fa106c1d28082802f005c557407f807e0a3200bcadd043e01fc1008adb158216e42ae819f033215bc19d8329083208d4051822903de005a1c4c6f916020df44e840178002067c0cc819d03f620b440388870e2e1d441ae836106e6005c07d803713890d066ee87da863f2a2c0688a70843f01fc03082010aba0cdc0cf819b066215bc19d8329083208d44cc839d0426087c5648aab143a27c40f7822d109e201c028831e843f01841ce82130aba15bc03f841913320cec194823504020e241a085b906760ca411a819f033607bc10f8a1913d608a44278051100d087e19d8329046a067c0cd819d043e07ec427882d100e1c5c02887511bb627bc4fe81b9132e26321c4c55d0ade10640cc819d07110e762ae856f00fe10644cc833b065208d4100819f0332066c198819d043a01cc1e2831f06820e265858ab7145e101c116882d110e03cc53843418dea0424515431f86760ca411a855d0ade106437b8ac885f3032c527427995c6034c53542578aba0cc42b283290596140c00a41af8aba0cc42b283290c2102760cc819b06620ca435888bc80ff01fc19d8329046a01840cf81990662160c10e8a23007e027203fc55d0ade01ec20f807f066e0ca4143806106620cec12b84ab04f206bc146c583043906be2ae8565008206ba13cc00300c20cc419d80010b0608742c489a084af01842b5833706d60dc431c800104ae161c327425786620cec2bb83891342087203fc56f00c201fc2c1825680ff0ca42ae869d043e15bc03d841f067608d419b8199033a0a3403f882d110e23f407c8a6a843f0cdc198833b065209e2030c331067608642c0806080ff0cdc194828d033e0664201807f1642087c4804279845608b455542178b660c7a0f7c3fb080628aa0d7c505035d04de3fe81fa80c3171419d8331042e067c0cd807306760cc410c8721042e080419b819b0652067400080410e22018453f813701d6033452441378aee2b340cf819d08be0d0417c8701006e3a8408589cc80c3080419d8331042e1c8410c857f0aee0004020803f0e2215ac0cf819b0aca067409b8a3516322a342dc81ef01d6117c244834105f21c0437f80371d421c641a587cf0df2018455c41ef819a295a09bc20106760cc410b8721043215fc2bb800100821c442b58337033e066c2b7819d026e117c075827906e60e9c1ce8035039607bc0d386fd15de11a42308a5508b2123c25581f314b909e619b833104f215ac327819f0676067401b81f70e662a4c0668a5a8e6711a44e081d706fe231430488d0826f080419d8331042e1c8410c85770002010401f8711033e067417c8037026e26f40eb837f015d04de00082010e420cec19882190aee085c020803f0e220be42ae856f026e1cca39ec22707d10be62b5819f0ade06741b983a705f202ba030c337033e0cec194819d006e0dbc0fb8061038d1cce2b5819f0ade06741ce80370df202bc1a581d70e8e27544ec87510e570ff41ae47218b8a0cec1988217133e010439043418ad615942bf81ab06821232390ca8501a229ba308c2c90c211c463888a7c8e3b101c1b0471381aa2b8a388c0d114c10d0612d83408107067c0cc8082859f16cc0fe40e180ce0cc419d80e0853b29ac0688a8084db089c0dc40678b8a019c0cc819b06620ca4136829d0e22005416786b105910b3e00a856b0aba0664198856f06520b3a388c2130686268427e8a4f019a2a0214ec5c503620d02136c343053a15ac0cd8565033a0d04075826d09110a7614e8a4e8df3262c4ee837b161d0a7614e80cf14e90a7606980cb14a9020e442829d100a020c3fb429d833e066414e45c586620cec2e28218835f15ac2ae8199066215bc1948015035e0b22167c1af059d1bde37b8a2b0212)) (q (ReplayFast.packedGroup 6 0x17b42db85ca8f23376c0dc87910ea20de41ae85d30b35208e5ca8581173d20862bf8b9e903f101c322831c903b01240ee4815891e136425f46e386f61b8a409cb9f0aee2e72408c7430eb515a6380871b136e15a43ad446d901e1e9c0e5871b08da088c3ad480f8b72153e1e5854f136d202e1f18354899b13343f74265887e1fba036c06d04c9201e2f881868cd701043354805880608ac71b43c1935a0f041ee8082882b1054041447188e2128c22b47ff870e12841b742b3907a021a0e0c2b303811fd62f785f51b890bce0e482a705e60c9c14443c387860db233cc1cb0cd901f62bc807c8c8f1c6418e45e38fea08ac33c4443888603c218ac4e50105006e32385e30c720c5400d47fd8a3e05ec28447d585a62e4a02fc51d12d6017a1a3c379068e25b41af479b83ae06a218bc327062d1cde2f58736898316c43cd4091808202421dbc403076d0ffe15a84c0823316d408c43cd879a0ffa02fc00f00bd198e2fa8662860b0c143b8431d8b660c7217ac4d105e9141628f85048ee3147c3b840fd899e03f21c9c00907250c6e2f8831a89631f540c34273896209ca3fdc0d119951fe60688ca68fef03445e6456b898e15aa3facc110452308a249c0d3092504de2d881368fe7033464b47f183a616f23c0c1d10b7b081c20d44978baa069a0cbc2f7032d0d061a084971ab212546ae4497892e12746ab453f8a7e16f23bfc77f01a21e0467c477f8efe32723f7c51f0a6a020a289c4070a250dae255836a8fd71ed43f4c4f301051f9e29a84b50abe1422142c37b06bd0a0e142828300fd110e22184588fcb13ec1dd47e38806239c3bb47dd8822102c04184d10ecd1f5635c82168f87003c0e247c182aa39ca363c4fd00920ef4208840b08b6117437c84c70a52020a20dc6ed1bba0bea082c6c71c3637d400f810508351b7632d85de8d43197c2ef44f5973602860698b80813f2dec0658b808067027c01980a0860b155c2af86dc80571a84182802a843b08a410e40e181c213d40bd44b18ab2159c25847bd87a2020a3ddc5f50b950156205805481030de404040e982aa03a23dcc04703b91ed622e845b067b129c23a808282d717ac19e816a855b0ab403f47b1864a0cb4165479b87f6380233ec3790cfa17923cbc54111a918d641a834c8917002c31a430986120c4c09c431789160c5c09c4795807e222a3c6cd710f07034c65b478181a6033c63a477f81aa03340688c78876f16c41db87778b6223ea3bac5b111d11cc6255806686e30dc421a85370a3a25ac04145a1895616820cbc2d5032e1cc416140978086025a3b8c5370866020a3b5c04303b9192626886488ed30de4395476788b6116427284a30105059e27e83db07a20f5c024847d08de020c0b382eb8a82268a0b3c14102760bac0b34641842e101c32044e18bd618f4270475b840e08d217dc22905f50ebe20185b107960eba0d2c37d03491cce1e5872787f61872390c37d0e4e1eca359c6b31c711c4e1e5879a8e2313ec71d407580ea03ba37cc13b11aa04fa37bc04102aa190c70288d502751bd61bc86868dcb1a1c2ba469d87fa1ada34ac37f03ae06a44d3859c8d0f1d54750835f0cfb123c4b1834a8a330cbc19a8270834b0fec0d285188c5f0e4428d83f7078a187230ac3c50a3518463aa8ea106ba1dd41a445c58456379a14ec4fd053a11722c9c96d0b2516ee05d807280cf019c22e45a988fa236a2b8c3c50ad915be23f88da82c30584075429d89fa012414e456b899a03aa048c1550121159622e829d853a116a0ecc1d90f15107e29b841e8ac71324041455d8bde2daa29ec47f08b10bd630a864e856f0adc26b8e4681fb149421d808281f700fc3ac82f500e503e607e80f91052040c41240f981f203ec46340fd90ee208407e88748a5734bc6ba8207174d1416219889e89e312a422e44c18c9e161c0a84493982e08ac69d448b85ce0c2c03f41198bea0462234c0d519ed110e14880ea883706a41a5825b0dc910662378082882f0fec1148e3685e30bc40e881d71a8d0ffe5af837916c10fb649183cd86fa0dfc6c04341995632cc2498cae866f11846d94331879a324a194c207173d0c7e3f08d4485f336241e58da285a72e941608b8a85a32e341038cee80bf0fcc21a8537010500d602f8034854316bc2b141e383be078c03f41f988b207e422e40ad9c5e06e200ac0150159091600a8244853b00543174279802a14f2139c0150d29093e00a84c08443005411041eb802a105a04bc015012d077600a85ba833f0054127419d802a1a1a0cdc01512a9066600a887a831f00540c74023802a008a0bcc01509e103ce00a857081c300540f5409d802a05e2041c01505a501fe00a82d080cf00541b88537086a116420485a880ab0e141e883bf00020db2029c5730a55014600a851d091612ac21a867d06e1005603f8279002a020c527404f8956256a00bc4db0761005600a81dd0539005600a82f914d5005600b85650ade00541f68ad700ce00fc0ce819b01d6117c0cf80e11ce60f14535834d0e9203443b08a1314fe100c0a64017833615942b7801507da2b5c0cf80e11ce60c7a00acad7002a005c04e8015002e146c1504017809e067c0cd801700f227d2027ca6b002e014402980f3009d014e1e58adc80a3014c028404f8336067440e819f033a20ac02787f080a7) (ReplayFast.packedGroup 6 0x1bd467d42df8f3e33d2016ccf9005a3402153c5b5073e1ae41c083a304560c7429784030d4100b667e8cf310aa00b4153859719ee17ec2ba87550103020467d42a781ce00b466f8cf70afe0f1a016c02d1a0108d60eb87010f4216743cd403389ce2362016ccfd19e6215467b802d006604862dc8cec810333d40408c9c806715fc42983810ea2172c66f836f19f633fc0528cf50ed22162016c85501ce33dc2d88ced0afe214c02f84a7001e04841118441081215fc0c389a507020dbc6f386b90ec61e9c1d1801d057208d41e282010b920b7c041802d09b20eaa016ce0f0eee0fdc016803f017600ca090c57f10a6017c0078981054e18c41448121134a19c41b7876309b200743bb8e0500590f1e27185fb001e21842ba87a70792219c1e344e38bf621841cf800f19da10741c083a304f626041118de70faa37b443443c790c217ec18d83810aea0e7c3528d0915322a6c67887c70d7218fc31487a70d261a441e387890e7e1cd43bd84e31c1e17646f38235040a0b0a434cd0307122f92433c48f00bd216e2bf8cfc904f020c1c681ea8cb70fec35b40e781ce338a1e1c47d078638ea2a8c75308be1d84476449788fa38ec22c84430952154221ac585095605bc22c846f092e2612073c41701cd05e625587ff086a05e40b744978a720aaa089c0cb1939041e0838113104d0e9e67f85ed1a0506ee0e9837907f60d740dd849686e312ac00d816e83f312ac22e845903f226141b8836b12f2156400483a68697112c1a540e78c6633e40738cf284fb136431240e790aa337c13e8cf719f6074c67a837907f61a1c0dd80e687d30fec11481bb07d109f632d885519e612ac22c845f04fa33ec6768b570452042a3dec5ab1bba388a330c66110b51e8e1b1847d03da00243de8409094e1fbc3d1485b88fa20c64338e3a8cc30d8c23e8e3b1062116425385088cbf1b2c00f465b90b6105e2c08cfc8787116412cc4d9091e13020b6c5b504520fec1e1816d0cba19842ef82590c4905b61fd82290b6a105c0ff865b02d90f0e11485b51bce383c32f83c290cf1f9c22c486384b61baa17fc3cb05fd21862f585f11a11217e13f8c9c86df0f2c47241eb801a07ac1b7485b9a0233cc42a8cfd19c615fc67b8cdf19fe33b42dc85eb0b96386c67d8823014a10dc42ccbe516ae37c45c548558aee33f2429c5eb19fd1f0e0e8842c82ff1f0c2e8822304f613ac18d83f702fd08fe0e587c30ba2088c13d823e90a3101c11680ac8e8b0cb4525423b8e8a08ea2a8c5230a11042e08585510d5516762ff859c83d707ac1b64847891e211a427c22d1335212e26c852e908f117c379440d87f608a4206484587fa38da2b1c5350ac5210e1fd860690830c9c19782ca907f0b9c165483d81a6332a41bc3cb173d07ae25081ea906b33b4419c0d1196920be68080d1199d1d9e0688cc48c67034c64e44159a060344668440d86fa1aac714835c82270b6c08942ab8c660aac31d438b8ece13bc22d409d879e11f404e8354870f103420a436388fa0f3c1aa838b070e11f42538355070a0d8c3da80830a46045a415c38710551b1e02484fd0d8e0ef2416c4e5114d0e1e237838706a920ae02a882b062a10443d147dd9ac233d41608d9c8d1f11f422b43d38fba145a19ec4a1094e0f4c41584a108160cf4347482b80aa0c541dd48259752081c69946c788261b1a409c7fd1c7508e619282388f7b0e140048355086620621eec2ed0a7e22e21e9c3d70f7909e61ee83d30fde09e23e2c4ab0a7d1e8e45380828b2316440a7405f88b2017c22e479f82de12ac02f8458822f03c408b80ea8f330754383470b81a2331a37ec55112511a3e22d831589de0c52340c3dd07a6020a33fcd8f1abe0b04679459384fe1fb438586288b17331c2a4c0d119f113865ae8b45044e2d6a25bcb6508cf034c5aa4465994e11860688ce2822f0abc08b442b9b0a0354679441d840e1c0c3cc40fb816e03ea00cc207079600643ad406f89c201bc39b40198e361c543688ea11c3601641a48019034d0f0e2d8841c85bf1a0433f858a84fb0024398425f81a62df200ecb9f003a160c5c7405f801e017a12ecea10cf900765cf857f17421e7c4098b9f003a097459d80090e6213d212ec581172a097408584f51bea05bc5c086fd174a20945c9425d88be11842a48b9a803b2e7c2c0857f102627dc4f98ba1172a2e8c31e80a117362e0416f8b3b06fe075c0528695098a164c2ce87c504be097422f846708ca09f43d087a308b611643658ea10e061bf4247801d12521ecc5d284b70856090c347874085bf1e7c4098b9f0afe2e845d180a117362e040048067091e17845c8800900ce123c5c085eb01a22e2c14e855b17262e645ba81f38b721cdc1cf838104f603fc36c81f313020dcc1e140a58f0a386c1bf81d705be02922c9c63d0b261672414c5f10b6a0e7a20cc4ef09ca106422c482383a6089c38348218f361f5e2ea87cc8f3f13d441188210f3e204c5d08b9717020de41a587470ea21794247845d0dfa2e942f685af09351bf627f86fc81ef03dc00f479f88be1e7c22c848f1042204c5d08b97174a17b42d787d68f3f236c3c8cb810dfb03445c545938f421e7c750867b0b260d2a373c0d3170918264098b91104620840e98ba1172e0de43c886fd0e8e06a4373834b1736182443f867c904b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3438287090ec6386c38c85a30352171c2d081ff057215fc1ac8603067217fc2a5866f056a013c34a8643191d0ad6487823d117e244448a82b505e916866b2804f0b4235822e3c22d00621c242d187190e0a386c2d881d30e0e1e2c2fe81ff057215fc1ac85eb067236c45d185c7192d0d666d784ff08060d623c5cd651ada13fc4ad85eb0ef635aa062cdab1ace089c4ad848f09fe100c3c5804f1b2a3324062880901fe39123c5cdb90ef636dc2f585e91991179614785e503a616c4116870700621e2c38645e585fa0e860698cc8851f0bf40618421078e30dc6d0828f1ac60e8438685fd1b3e1d545cc84ff12b6123c3d98d910bca16046c147b3894e331437b8769819632321d0cda103a60a3c6b1870d0e0a1cf42fe8ea11c3608045cc80cf0352323412d856d03220f141f3845f069a360a0bbc3fd0ca236b46b4895b044e16e42478195097e1efc1d087530a1a1b5c04480ff02ed0bf62bb8769018610841e382fd0f6503b60768c3885fb30f42c6822d107a35a43288dad12b6123c17e81948f6715dc0618421078e20f43d98d97009e36b23d9cd691b5a36fc66585e9019617ac649856f1b791e2e22885bc8f0737e40a6477b935614fc325476981861cb62bb8da28d9b1b9c6cf42fd8ea61b5c38c85a3080e16cc18e82170bba021c2ef82fd040a1e2c36682c28dcf034c66246cf819e3232360c4030e591a4e24789630d3119161bd827d87f616c413e460992da1792210c4210fed17ce71482be8b7b1d8c3bb45a18ca62144386848f0ec611742a5c4d90eed107e255816f0b4211642b3841f12f107b62f58d8a80a3014425581ec8a670f2c3674051801205bc255839300a21162210c0c30ece108441944339c861dda210c403025d106e0e9822d0b621c1a209c5f30bde370a181c5ef1b3104be113812f1c560224094812b1c6d04be2dc87170ebe04bc71c428f9b4214cc6b1425f844e1c343bd412f825e189210ec27b1c3d07762f78ba082eb08b42d887d0818708740ba80c303ba012466f421d82ea06660688c9e818705d40618d2082eb05d402380c3043a0e4428d8501033235941478d85135e0f6c412841b03a2097a147c5010722146c0cc84131b260f141fb830304bf00145b2421d82ea1ee430480c319f105d60ba876b02ea18240618cf90a9636b20bac0c3043a05d428083910a3606646c2857b0d29087606181750686146c2808049072206646b286951736087433a878116c905d630480c304be05d467c8be5171613ec103864508b905d667c8be5171617f410384fb19ea33ec0ba816f0af20f2212fc60919d9030e06186c10a9620f2061c77301861b0428d83d91079030e061804704be0e4428d83f7051e37bc2108783172a1e045af4421878a0c0c2108b3b078a0c0c30e820716ce05d42bc855c88430f141818b5c87eb033c0698c76851f097c061839108261b9c061825f008e37bc1c88413051e081c3498b60851f0e4420980d31971097e147825f01860a3c21083f519e6081c0238def0ed22d5a210c0c3051e052467a43f5851e33b2061c0a101a6030c2bd8cb5179a17f466440c381a6030c39a86c1179a17f46648357043b146c1c884330aee0fd42aa8420818716f40da86c10722146c024843307b2086c41d82370cea030c0698bcd170232d410e8b548b7b1b0442e851b078a012439a883b01a62f3433a85bc8e6b034c65a46c1851e18ca2dec2270b7a2cec2d981d103721c1c386844b0d8116f62fe82070b7a05d40e885ef0e6a2d9a147c447051d1e6e1bd8610851f182406a828e8c13035430480d10ed6331a34fc1d10d3e20323c4c5ef1b151dee0188db48e6b15e45b546098e6a18223b4c37b101a184438047358f721b2a304c6090e6a1da448580cd01aa1a543888bb48ed31cd430480d50ed21dec3c480cd0d2a1c445bd47898bfa03346d5871119211dee06686950e22320a3b4cd5f172a17f46c3473f819a2ed239ac57b0c1203446604645891e0bee203864505f51c3e0688b548c131bd406a86090d2a034448d8849091e117c3798cc88deb15dc3fd46cb81aa1c2a352c45f08b51a866db857f1b69182606a8608896708a425946959b562e6c61c85fd1ac91a4e0e8841a8aa308a42a886918b6608a43e846879236149c25384a10d0119c606680d118ed0d6e250835a8c131c2c30485790aee18a4293c849123613ec0b784a70a4d182638584fb0f721dac304816f106608a42d9801d040e388c3de87171bb619c45eb87ed18d119c62fe863f81a23322304c76b0f7235842d9860918922ddc10387bc8c1318242fe8d948a4f0f74293866f0f8a19a2314c0d1198518260da86088bfb081c39e45fb87f61c3a2e4c3cb0a99167667585eb19d1165e2dc865a8aa3042c2fe86030d2909664518259028912160a982590a790c061e58207090905de180817689cf081c0ba44e38bd60dba265c37b04f900b62bd802c81ef1b2c3aa837d03ae03dc3e6449b819631ea0bcc00f02f111063eb87b28793214c68043c7882e00b21d5c00b045e213216fc41d100d00b6319802d19f109f6377855106b904863b087de81cf132c24d402d805a33cc0738cdf10aa048467b8cfd0f3e15fc67d8cf506f233b434382df07fa0d74377875308be1d8413e845a85bf33fc11a8b570ad22162090c85519ee039c16f81210aea) (q (ReplayFast.packedGroup 6 0x10433b425f864a0c5a089c0cd0225082606a86328373115413940238342008a00cc0191a6a30846b7805f0f3e003c20181b90392088c2758d6c8373123c13d831b1ad9056e26f82c10a6105663f584e90f6903860ac87b68163020c27484570a521be200dc4e908ed006600c8bfb193e342c695879f1a52100c115878f0f5a1ea4362867b011203fc08080b080330ea400c83c70fee100c11580d10c46334200cc3a9003212ac3cf873102de303c6a3800909b2006c115857b16b61dd4402841f1a7e05a415c866b01c100662dc81b9001e006437d815b173a36e46dd8c3b040e0e24493821680330064104857b18750826201822b041213ac2bd8db8841315ec6dd4019801e082412f8019186636340bb8d8e803316e400c8c4316ea0b7c62042e5883a061a00cc403045600645d284eb1745097e0078e9084132d145b7817716d907ae5e680cb1769079e66780cb192d06ee66880cb193106e66a68c0f1a9e05de201839c82b704cc0f38913122d054640788c11021041e1d483ef04362e7c4018c3c81ef329c0658c8081c3303c5c880ab040e0f2c0d786d300b103262ac82e4815f01042aa815b09d21be2056ce090299017620788188047038401183df02ee030c32880af015a032408381d302a20df437881b901ee16146d2805d0cbe32320dcc40d1b05054605680af01c20f7c06280c302a2197c0dc8df101962d4a0dccb3b0c1207aa0a8cb951be22d7a083c0ad09c504160658c90819302b4070802307be030c08281d30192357c2c28d6b00ba197c64140c9815e097c06240ad815e0384011835707be05dc05680c5018619440da834303760bf40e98379019210246f8815104660fa408380f7834a03dc11a87010e1a1e842fb81a70062166c1028208820f041c11481b8820f041c64643e987d22d8a204c3e917310bf62f982fd1b4102be070802307be031406180af0812152c21b870101a2032c07b83c70ab62d7c2d48b528a9702bc271c0e107be02b40618d870196197c6484409815e357c2c08d68815f038401181bb040e102421b85d5015d10260dd820700460f7c05680c5018636841e589910f4e2d9a0f5c55b078d06ee01180c3020a06ec6b14105815a359a070c0ad02ee36ac0618d9f004603146b287f1173600fc6f7840d16c9008e2f0854b09c60f7c0628797020a003438280331c0a1ecc59d8551172a38ec01184090b0203840f54551973e15fc2a88ba08f6703141ef80c30f4f156c3674705819638145bd41058f2e17842a584e307be03140618d910f161e9c0828d810cbf16a436741058b72074c1bf81051b2e1c142e5857f0e96366407a865f04691e9e0658c8a8f2f17843f884e28bc335842a584e307be030c0658c830d9e256c027856f091e35b42f08d6a8a97138c0bb80c51aca364c3f8854a89c70f7c0bb80ad018a030c6d58d951b421e5c6488e05173a359c2dc80d1078e013c2d4856f1b72361c2718db68f2f032c1ef46cf81a20f1a1efc0ad1992030c66283df018a32d43f88b811be21b3a304c0cd16f502be0e983790c1202ba3c5cb971be22d8239bce0517011bd60668c908be72e746f88b668a9f098c5288a4d1cbd05de06983df018a153c2f98cb502ee01146f786cf881a2d521a5c74706960e022f9c0ad1991153e0618cc487bf02b4062854f0be6330c00685811bda0ca41ef8cc88be7153c2c08cbc8a9f153c05680c5196e334c7028cd70fe22e0a2a7c54f018a32d40568cc3001a381466481d3101e2e022e1c1d30851153e05680c50186153c66c8e05170d153e65d87f119b90bd641d8d92815b030c062854f05ea256c46d845f098e1b3c2ad85a90b8600cc37a848f0e1217cc056857716d117ce2f98d5e8e1315dc6cb45c380661bd42478d830b862d8a37ac4a7104d02b60e8822907f602b2375c0cb16a91b3e36785770db7032c66546cf8aee324a349c0cb198119a664580cb1985170e2e18d908bff1da466245f38b862d722e3c66b011a1f022a7c57b0bca171c06280c30be6153c5b28d651b3e0bf60e882fc8a9f2d940e88d9f1aca16e46c9800d1c0a153c5cd45f388ce07442f985ff05fa1cd22ffc0c50e6a16e42bb85ff101a1c046cb800d1c0a20dc3d345ff865238146cb45f381861b9a2f2c85d1b09171e062855b05e9168639a8d648a7f14fc6e44571808a13e40c1813a87eb0fd464780cb198d11361c08e0f0ea211341b0454b9c0a2e6a210c6cf084114fe0698cd48843336c0658c9a877308043e0435984fa0dec5aa433397320ccc6d242858eaa3a84349828485fb0fec2f986ec83730dec0e886db0372096c375870c85eb030c37a83c6856b19a429f866e81272e6c11483cb040e024a12fcb931be22d720bbc0c301bf03541e340cf82aa010427f895b0d621e5c32140c5818a30f417e80c5018610841e380df1b46033c6b4873d065236b40bb84ff12b6365c2538ccb0dee065e0658c9282d7320c0658cb4819f074c6b482270b721cf412f870704020ca43b180cf08a2324c2b8873a81bf0bf46da80c585fa030c21083c7018a30ec1dc8c3911b6117c4ad84ff1842037c24781d307be08a4101816b095630d448780ac82d7123c5128a210ca231043bd8c3f0bd61cdc0b5819709650a3e0c880e907ce26ca062c28f05fa030c21083c70bca03140e981b5046e16c411680310e0e) (ReplayFast.packedGroup 6 0xd625384a10066020c007838f124a10e44a78037007200d40ef8052809f1dac00c8105037e013c367813c837f00643b581bf11b613fc4ad80cf015e1284246877b1b4506fe3b583c700320414068813d994603146564105801e1dac07fce9101c70f1c00c876681630cb4723405391b613fc07980e3027900d60c688f10646093a000c57b00a612ac451857b0e6205bc22c800109e611bc05882ab070a0dac34d8517064a193a016c035005900ee1b187cb07c6142c04184a70d1d00d600481db049219d40e3831105121ba40e08034805b00240ed803b049225cc0e34019805a160c00c8c3c80fb040444040198b6201f42558019080608b40b784d901fe0eca03ec07d0b0600b203ec5b11b7e041403e8cca82ef15e4664407d80fa032c0f3856f192504166658019045a1fb46ed83810bd636f203ec07d09560064116816f09b21ddc07fc3b70ebe1a2c6ed821d0c7501f603e828d003101f600c807d02de136407f407d805a161c00c81070b62107a016c019005a008c5fd8019005a008c03e8c9f0752013c367407d803200b403e8023193d01f600c802d00460ea4694827f020a348c2d881f901a210242f5807d078d05d60688cde820b008c18b405184fe014207cc5b90b6a3462028c5f1054100b600c80f9005a12ac29e88a306e204145e68c3318762ed4255845900a2117c2f38b44820b12ac29e8105081216c4255853d03a608b401887071c6205dc0dd4105820a3322016c02d1882310c5fd85b5003220a47188bcd024b17c413f831b0f861d2c2478b450aa630ea016c0f9003216c4146841f080608b40168dc702ee1b64718840e805b08b42f887ed03761c34016815281f300640da81bf079212ac0ba8c3b18862fec2df8bcd0b6a074c216827b0e62116431c863b0c92002409283ff028e03e20bac3c902de13640ba81ff0a5d05d600c81bf07921cc4004817502de13641168433006105d66918b67054e05d21e4c1bf0032041c2d8839f1c620f246208c3b17f622dc5e643c9883e332420d8c9e837f00641e484ab0aa606fc5fd8b45184216fc34841bf879212ac2a98019037e327c6688ccd16aa17b40ba41bf82de136400c80ff8eee06fc3af80ff0cc90f2600c83c9020e00642d884351882310c5fd827f06361f0c2478553168910d600c841f873e1b647188403045a103e70f80ff01110f265e6828d99a2333c201828c854f36ec2f68db6847f35ac2f68d6e83ff349c2f68d2a83f30e7c2168e3103a61f6c68841f38b6a37020bbc4030eca1ebc36e877680df08ac3ba406199d603446594053886a07e200cc019047e01840298113014a014c007879f00be129c2508033010605dc1f7806f03e215fc0f341f1905e17ac1e481ed81a233320bbc3631c761dc440c406f80a616c400781770f261b5c38c876103ce15fc2c1806e83cf1fec67e406f8b621e7c41783a9078e07c40688833199a01bc11187e303fd014e3cf81ed03ce0a9c2f5805307d216042c28dbc80a7236c22f800f03e6014c20780cb08062f32207c4031769102663e80cb193d0a9e0b585b9054e0fa42c083898db6324a153c00f039207ce748809e83db236c22f800f0f3e16a4748856f03e607b41c485eb18820a9c5d14389987e2e84153c40300a507ce2b785a9001e1e7c0bb805f091e0e246608c331b1a362c0f98d5e82ef332461d80cb01a2324467d85a911b63a446c3845f1ace2e741e584030f05018611f806102ed02963388c7a80c31e7c052882f054e161c03043ef99820344679439d81a23402030c107082a16d4030424b81a2340a030c3810f8e172c3c2806104961fda030c06119fd0a9e3cf83a9078e03443fb8cd1199e16d42f8824b89be14820e2cccd01963252052c0a50f3e161c08380a50b1207146198d5f054e363a0e2c00f1d2216c43cf839d024e1e4c1e585a316ea2e941258b92814b16c43cf81c503ce06ec2f880a507d216142e583810f0a1f1c1f780cb00c233321f7c5f10b0a0e043e385cb0f0a018464a43e98d263222052c5cb024e0f2c04f86fb014a0f7e14d80cb06a315fc665429b8bf21372052c0a50196327c14d8ccc814b31f45a980a5192907160078e91038a0d8c1a88581124a141471d41c58f3e0714083815309b20f7c6c685f11b1d0f7e0078e910b620fa42f88d2907be2e8a1f4c00f1d2216c46958ba507bf1a243b2841d0bad07162d8879f071230cc6c68d8f0b960e043c287c700c207146c543898b620e221cec1c917450e260078e91024e0bf61e5801c82ef08fc00c8c3b1ace1e7c6dc81771b7507261e581278b9637d438f812706910716425815280df003c0e481c504f6072c037423f847e0bf46a6804f08c90bf611f80f7194e034467188db0ade16a4067845f1a6a352c69f8b910b7217ac2e4423f847e12ac0b784d901ee14f46078d4f1a9617b4297423f981e353c2cf82a71a6907b60f68d8c83e330fc62085eb0b620dbc252413386de2dd2030c0610b4618f42f8868d03e208fc247862b1295041e08385ed0bd6371a083cdc30be23712060cdc10bda36f2016c4d90b7900662be858d003200b417e407d8ade349a016c79f0aee01f4007857b062e332c1d480cb01a200b46b481331b122da464980cf0182041a18bc5771a490bf62bb8d48849716dc1c441d984960762070c55f01c10a6e130829a84e7))) (q (q (ReplayFast.packedGroup 6 0x2e5401182071b1e136c114813681ff16e402f80091d22047c07f813d028a0a542bf8d24828b0f2c224413d8796008c3f881191b7503fe2dc80091d222e3c5ce8023174a17d441180ff16e9047e6c38d1b172a10dc0118e1b0f76363a04ac05d00320f1c39a805e812734440118d6e80bf002474880011b0a34845cd8d650fe236ac4c183f70125017602e858900320f1c02e80090006011474880010b0236b46b485810b0a0d0c00e8425187a36f42f7811e80bb017c02e8009000604f40a282091d2201143f080950b060dcc00e83cb015a100c61e41458b06362209ec05f00ba00646af8d350012161c2d88ced1d222e4c6b585ef0391017e00c83c701fe017a093c3cb0b72054202fc127001200641e38e9100ba017c69f8c0f1a1604945c8405f8b72217400e813d00be2fea09ec773024b0f2c09241278e6a01760008d451b0a0174034c5831b59017600c800119f2002402e8e91173501760008d21079604f461c85b1024e359402e8068827b0f2c0008d211aca04961038108823f081c2584105840e07f207fc0450ce90256004836d0492076c04a40fb9a2e008c6bf40f78b621c7a02fc00900be007202ec393095a002400084bd091636b402e83ad044203ea03ec2270ce501a6000806500cf15fc6d640658826169a00cc0d50e160006000800d0e62006202ec28303c61742027c68d0452164a01dc6fd0d7500b607c8d1480330064000800d009e329c65a8e8d199e32740168ccd0bd612cc1608cd10046019a016cc9d005a3314667815b19a2008c01d404f80020034746805d009e019441782290fda38c40f8818680cb15fc0688cfc80bb0064230403789b21a22016c14900010066034857b00ca000400680191d1a327200cc03700d2000402e800d0ffe01940ac8019005a126a034c069006e019400085990292018467b8cf3001a07246f68b8a80bb003402e403780ca00040068e8d006e118c1e3406980d20002032c0d1106616cc6678351199a17ac0c3806500cf327c2c18cca80cb0004006841d0e6d00ee2c38c9e805b000400687ff0f46162401d80ff005901862d8805480bf0f2c23640518bd635aa016c2f3023e08bc11882ad0dbd00060168001027a2f92016c0010fed006619e80f710550006030800100ce017c11b800100a2111c1ab811b04ee006431084ab005a329c65a8cd1045a16cc35782c11206220c0f7871702e605c46ed849f0ca61de4149806505010066028801880bf000402f8067827a327202fc0510f3e00660008cb5199e017c668400180a2006409e80010c421e7c0688cf319c608b4082402d83160614189863a800304f41ce8051000204f4145823700ce0344671802d04fe08b40a3807d11fd019e028861f027a0004145823701a200b66818ce304fe08b434689008003000409e80d10935000600780670002003c00c802d027a090425080ff0942049209ec29d00310496007801912a6049446c80830816249421d83ba824b139422a816081ff0704723405180a2006400085830a4d01862c4800080ab16cc30740518b0e000200cc019000200d62c18da2800300d402a8019000200d42c08c56800300d402a80191a3e00d402a8061004600d400c800100a215ec0118dd11b9616140e98dcf0bda213a062c671078d01460308019198a01440118da880ab015419e841908b901860308035018a0cf441580f71a15031603080191a3d018601a80c501fe0a7419e882b01ee018419e882b12360f5c02a83d306d60d3c1c540ff818a03fc00c80350002369a07fc0350032350c0bc8da6818b00d4062833d10560f646a480f7876a0fcc208818e81c717ac6d240c581c6188400c80c51b52350c2d785f10032003c748817f0396358c2148b98818b00d44ad84ff11b611d40a284a70b020f7202fc5b3058217c42e240538bda061a01cc333191900d60298039006a017c6218bfb181e2f340628c4102de13f435340c58b5e17c4710812480bf014c01c8035018a03dc07f8cc1045a16bc09e805f0be2333c08284fd02dd017e02f8c9c827b04f42f685f1199e12ac22c8ccd08fe19c209ec5af0f261c64357883281ff014407f8051045a16bc068810509fa1b1c024816f00be041c1ad845d04f236fa082cd0109561cc40b784590012139422f8b5707a6042c1b5897919f60e3418a40ff9b1a03440b784fd19e503de0628d3f194e16bc0688ce309fa05bc2cf805e818b353c6c78cd1045a034468186c7078a13f40b78dc70fda2384386405f89fa1b1c1e288ea80a700e401a80531a562fec313800f0f3e3ac46948d110be20a5c2e24053801e1e7c7588953001e014c6688cb50b5e333c16f8b8080a7092c2d7804f01a216641728b8a809f034467640398032347c01c80350032360c6a18da9186e16bc116804f1b4e0144662404f8032350c6d484ab0e621164004845f16c6074408587071b4217b41b88da4807300e401a80191a3e1e7c0078019173236a46d38d630b5e0b7a01cc00f01fd00d601a803709f6030c424891b02de129c15a824508160eec343847f01ed00de27d800f0e62246c42484a7056a186c122868708160eea01ac0350032347c0628d42806b003c001805f0f3e013c00c804b198a00643b488db08be00642b78035007200dc68f40398ade00cc27f84a70aee0f7201bcd8316c636846d384c51b49) (ReplayFast.packedGroup 6 0x32c122427b87063232122c3831989038e080827b01c602b400582831bda0a041228b950c8a1e442ad8b3a806f0a2420e845f0eca00dc22d42458b720fec242828b048a362a141c0ad00160a0c6f8829501960fa43228b52852b0d646604283813e16e41fd828b07d10a062dc83fb052d09262dc8cc104922e0213dc0e3015a0f0c05680e302fa096406581bb192a09162f6859682fb160466540e381c60e0c3b340e3870609ea00dc04709fa006c23884f1070e067c1de405181c602b400080511ac216e46cd817d0f160a046c0824506dd0a0600082478b02365a0bec051015a00046cd817d048b17ac6cc857f1b2d05f607180ad000201446b085b9052a365c2bb8d9480a30a0c6f882811726038c1238d6d00a216146af83cb1a2215cc1d4800b02fa0f1c4ba876501a20912140c283048e038c0808df105022e7c2bf82b485030fec0058573057a0b7c17185eb1b1a0a046dc42e3801615cc15e83fb05be0b8c1e587270d410b8e6c5857f1b110b7e2bb828b1b110af60be8585105e17ac2c08dbc856b2e8c2f58ba085070a0c5ae80ad01c60ad43228d5e8507038c056800b02020a0c15685771bda0a32155c3ed06b90a36146820705562d9c3998b5e85570fec32287211b0d0a3659d864517290a0e08080e3048e0ea405682830bd605f41e383c30fe50a0e40b8283040e09645b58dbd07f615dc3908db6850709645d0424781c6091c1d4817d10660f1a123c0e30b7202b41468df10202091c1418d8d10862e8a141c2470b720aac2bb85750eaa3a8435f8282851b0a345ae80ad01c616c415a813d1abd0ad607180ad078605aa150cd89027a2da2146c00b0542038c0808ded05190ab65b486451b110a362dc82ab0aee0a34421842916be075c6c342ab973e210c6c442a1815a038c0808817048f09642c08b9f048e0f0c1984297974a0a2c6c74295815a000468e800b03ae10a46f68b96851b2e740d28b3a8507330466482ff17010a061bc8712830f16c432d40e385060e0c6d381870afe038a0c3cd1f1ac6002c2d981870d72205c5cc8207050102060408cf285070e0c6d1428183f61d0c21441c786f6256c0e388da8293000406fc1011a3902b6056814901be331c068827b82fa0f1a11ac32903f5037e056814902fa037a0bac755046902b613d8383001605cc1408d651b26367c6d685b107f616046c2828b17360a0c146857f1b5e02b41e285770eb236ac5b283cd02ea08d2056c3fb12ea1e0c056875d0c060dcc1bd8e1b035219e45b2428d87f626942c78755078a0afc3ac8b64851710741e5833a85070804107821505061e92144c41d0a65092620e8248850309ec1c182811b260a242bf80648513367c2d88db10aea1d5435f8cc6850336b413dc83b04f609fe2d881e5028d09ee1c186e684f30ca43d241e5889e114426041578916011400583ab03ca01fc0798157027d093e2d98d5e849716cc6f1424987961262122ccb5083a2e0210ec0d3043a32d2120c5af0b6635ba118c2cb05ce1d1210ecb5517020874664422f8bea35ba116c207004d08760eb842883fb034c66840a78016029a0fccdb30bda36ba0f8c1f1121224342e782bc83e3088c15e85d90ba6261a0f7cc7f019632820f1c00712a500260048eb083c3125c33041df8bda17ea0bcc47d02f2385a0e0c4fd029505461bd815082eb1d5415f414787f611320a0c55f0aae140a080c1011a2104f61bd86e48203040409e81410b6605cc0a38bfb1a36327c204817512b6033c2478b8f07961efa080c141038204f40a083fb075216cc0b9814717f608ac68d8c9f01a20f1c0ef80071d222e3c1e583af0f7e1d7c0808594825704ac0948804827b05040b9814703c2156c09e41e19a36077e3228b58838334ac0b68d0a8283347c0b981c1027a012427e8bfb080e08ac22e848f103e0d8415c875302821b5c37041c1827a011c6f7817309fa07045ac81db86f6072622e845b038f123c22f8ebc8383051c68d41bf8092215a0dcc615069106661cd87530252191a0c7c839057d062e0dc84b50a8204ea0c2c7190ec2024a0bfc041012505e619082af03c1013e2f8849d009d05c620385dc828b347c0b8814482e71dcc69041719a16030c313416f862a11cc1c541678aea1d547508346828b051468f415b86fa0b8a0a2cd0b0186051468e8d231a5617d40a38d1b0976327a0acc37902a318442ba41478b0234920a2cd1f027a0a74690411587ee0452050c4fd08b61174263804908ea059c050413d8332337a08fc047070e1a041df40a1870e0ef204ac1690109024e3bb84030456195418e405f8daa021a02ec01900021b3200cc05f0b1200641e3805f0af6017400480011d22000c0228093012a02842fa811f027a008c1038c430e7a36ea09ec343085d047e5c7802317490286000805d00be15ec00c83c700123a440018045012a024c2bd83a10b72172c70d80a1086e1dca050cb8f10462dd204ac6951a41024e0008d111aca024c6b38c210bea106a02fc05f0012025405080ff027a3a440a28147023d05362c18c3c828f17bc2c185871b7905162c18b9e827b0064231411f8b72051207fc1a10b061092050c05f0e6a0256000806880bf00641e3805d00123a4402f809501fe047c050877313060fdc1e5814d0eba38641ca8009040e203c02c81cb06d1047e4c183f71a36)) (q (ReplayFast.packedGroup 6 0x4746d1417580aa06fc0b58175001e0f1c1ab890f0b02184c1c08751019a0d8424783cf0d6e32320bac055000e160418387930e32254c0ba82d1042e33b20bac8330652085a0adc5b10b66358a08ec3fd0b6211346d6410d88d2367a049ccef0b6e341a02ac11d0752003c02a8b4506ae243c2d88093021a132c619410d821a024c08e8055001e056c12c85bf030d056e2d481ea823b015461b810d053a024e32c8055801e01541fe819902b604740498175037316c4265417587fa05d20c7c2bd1b1e16c46c585ed0d3905d61ab857f0aee362c0c38d8707da05d41554093801e04340ad819900aa04741fe81b906f616c438985b106f60ff415f86ef031e1d4c22586d70e321d845cd8041012635920dcc3fd059904761ab8b5f04fe2d9413e83cd0aee2d9a02ac10d0372056c0078357056a07dc1bd829d0f92047437787530eaa117c2d188db00aa36a42ba84591ac6123c115881f0cba177a0fbc29d1b0506e60cc815b021a003c25b824f0bca15fc0dc81f903ed093e007824f0afe0dec0dc84070b5e1bbc19b8dc483730dec1ab8281057e1d3c6fa81b905150666007815b055a066215ec48507d10ab615683fd057a36b2166c2bd1b0906660ad800f021a0b345b48da309fa1174247871d0e9e37d40cc8d88859b056c00782db16d20b3416f840705c90bae6cf85f51b510b961bd82bf0ea236b42b9834a85bf363c2fa8d84859b101c1668b6885b70b6c0ad810d001e368c1ab82810af2146c6da83c50c3a362216dc15b021a003c16d8b6901820b7a171cda50bda36a216fc407059907e63fa81f885b70b6c40e8b63038e360a16dc35705022da46d682cd0bde36f2166c3070aea1d5415f8d88857b079414b42b396ca17d45b7415b8b0a056a140c3f707221f220adc58102b507ce0658cc882b7056c159800f05020f0c0f981c5837617b40e241f383e61a72159c281021a16042d4838885071bac5a9415b8b020434140800f056a0acc0608407060e056c14142b5821a0a745b142b3903a256c2d48da516c6123c646826110421cb46d042818b020a0214bc5b108990a066d6800f050207942d883fd08990a062c08280852b081c5cc42818502003c6d68dc10182144c24a8cca850304340078b691ad20a04141c57b1b690a066d183910a360fdc1ed8280843b14f440a815283ef20e408e419989fa1a9434c410d821a216c007810d078e2f945ab8835033233cc1048cf9043a0e9c0fb416f82de159210ec37b0ed62e2c10386408333105c086c7f7033220d400786cb01a216145aa80cd080e04a4247853d08b2043464441998fee06640078283043a1b2a145cda51b3e1b8c6c14283833220d400786cb019a04a4247845908ba11f426c8c8d025601ba0ccc7f7001e20d436582830e1e04a4247891b051615dc115840706ae0fb40cc82aa8517362406081f6825308ac203881f06c204a472242838b02079a140c3290e4108b65d0822d1b890936203822b0566085a10ec0d1052a33120fbc37b080e0474377875108be0e04424824082f303545b241438bda105208ec407057d007616d8e46801f00740078d1c80af0aec02e401d800205cc007c00f00ae07dc007801d05060a5c02b811d1b22358461a8d9d0f9208ac3118cf502aa01040bc8d81049a0f142b6881b0402156414084d90df104760f180431986034467a80ab82aa13f409f813b010b0c341184057801e35845cb8207052e0a0c61a80571b220a04092828a80af003c6b08b97040e30d410b871b0da21c5c715822b0506015c0558b6110ae012410e405780ae02140a18169023a0b3467a4297801e19a2146c3210cae0642145c4d91c763602141c00f05e90a066c887c9045604da13dc04102f10936360875d1bea237c221424988fe110a0bcc1550b0a05e2123c3c5098508e609d82eb0df108ce10c808b0e89075e19a8519149505f626a83a482af0174233401d803a065c68e401d801e1c24007817d186a055c6c0801d1b221f2411e822b024a2e5c0eb81f78df608720ebcd9516c208cc1e681d7119a241c126823903ed0076007801d1b26207410ec62919e9055e0078246803b20ec007c00f0afe000400e8dac824f0aec5cd401d824e05f400e8248824f1614007c157075205f40078001043a09ec6c281271736331c74886ce84f700042c08dac843b055c0be821d003b003c069820919823a44093801c843b15ec0078157075201740be85b901a608246668e910bde08720abc0010492367c663800102ae1522124c6e702ae0822122c19109a603a20cbc00102e505f66b080010b4105ae104858a82af003c75840e38a020e4409d85450df100de2dc803680a302b407187b900a232d46b1816b078603446af83c70c8a156c5ae4051848a02b402880e30202002c0be81971bda0f0c0ab879082fb05f40568051048a038c08087b9009a065c1e186cf02af13fc2ad81570519065e080817d048a0a0c2c0819682fb0914080800b02fa205c5c0417d809a05f41244245815a038c3dc800b048a37b45cc424580a202b407187b9198a040410382450d9e1ee44ad84ff0ab6055c2478b6308823682071c0e304f6002c6f68b9284f709ec14080e3015a05ac2d88d6f1abe121442185ed1ad50a0607180ad04f605ac71d858509b2077e6b581df1add09ee071800b0006011c6b1424584f6) (ReplayFast.packedGroup 6 0xf8c2dd404b9b4a17bc6cf401d803a008c0c74031868a36aa017c251187100b62ae8b64805335942f78d6a803b16240ec858508fa0004014804b005e00b400e832d051a125c418402d8b0200bc0ec8029009611f400083cf0af60784070806103b200a4025802f0af600741968001006216140ff802d07021d441e7848f08fa128c71d8443026201ac1aa837306be3472035c02d036a099428280a30446048438340318b0200bc2bd81d90052012c23e8001079e01bc070803100c301ac2648061074901ae1aa806b02f60d9a018c1d9005200bc23e804b00ea0d541b985850c1a03041e7848f000200c203ac1d9005200bc00e832d1c7611f4221813109b2012c1e784a30b0a15ec1e282650a0a028c11180750c1a0b8c11f873b0eca1ae411a406f83b200a402583cf091e1614306802f08fa000424b810700620dcc409835480630e042e587511c360d7c0f6402f8b0200a40ec8df108fa156c025858500021834330803108b238ec0ff848f09521ff41c0850906aa1d44291837306be03ac017806e806307642c2847d0af600a4025860d1be2156c1e3800108b238ec24784a909b21ff428483550a460dcc07880eb021e00bc1388323031201bc1af87530eae1d4438c87611c620e0417183b307ee028c11180311b7617b43398d7c80df086c13b87dd0a560cfc5cb404b88fa20b414e8005003a012c1ed809d084d012e196816102ca0abc07840298b020764037802900f215842ac8567009609ec2848e3a809707640da847d000200443d58003009604d422d4079805201bc0ec857b00f209ec0f0407983b211f40be80eb000206d403c8011000501e602581351c7500a6037860d03b216142bd812508fa00041e7848f00520e5c1aa880b078a38ec26c80750b7e0b8c25f81ef1b3901d63068e150c1a36845cc85c31af100a60ec806f005202c41e7807500f102c62c2847d1d220c84146819102aa0084197808b1ce501e603781d9079e02c40ec40758b0a11f425184a91c761fbc04183550a46057c0758519011600bc03c402988fa000401483cf0cc201d471d835509d2158a058c0010fce38ea03ac17b0d520fc2014c47d08b238ec25184a91352020c1aa84e90a46012c0758029000501be0ec857b000206d403780b100ea15642b384b5079d01d614e882d0b0a11f40be807501de058419a808b00860f6c4ac417d88fa00040be83cf045e0d52058c29d105a11f4000838b1c76110c00885670006254c0b080b10f0d01be0ec829d0b0a11f4000822d0716041c1e7806f07021d446cb848f053a20b423e835f06c20dcc1fb8355084e0584117c4cd1c7508b61cb83d106a901be0378cca803b161423e801d00e907be2f68d9883b316040f781a103b107be2d081ef03c7078c6d641ef824a15ec39c839f1c6216ac6da41ed8a5620345b841e38bea37020ecc58902e506563578cf4831f16240924185845e35920a4c10103dd029e02280a680a301440034019875200620a1c1a1000d02b605680068257147c2838eb10a0504960a4817281931554064412185e22d6202fc05f0c4904761fe8e0e81f313c437c40939c62003a037c0d1012501862ac84b480ab14ec0c6400f8e9a1d5c33e4007801e001c080402d81f200b42db8d30802706143c9400780aa001c08e801300c230cc12c8c3700de308206ac73f17c901be01b824e80c31964009c143001e015408e806f01aa04840df812506ae243c2bb80610df6063c2bf8013036a05d4095823e831f0d4c6d088431739050e0078055023a01bc06a8121037e04940c78d82824b1bec2bb895b11b6123c22f81250285051e2dc8288824b1bcc6b38da1024a2e720a1cb951abe360c0ca87550ad1048606a806f028e050c1e380d102b6003c1ab890f0aee33241bc86ef06ba117c3a9845b024233120a1c14701aa01bc02a8013001e078c2bb81ed048206d40a181d91acd050e203897f06a61d4c38c857f028608fc11683a683db15dc424891b08be123c3798cfb0252359a0f2c6f519f507660958b9c828f04741f740d5801e047402a8007002606d406a81d903da079413f8e91028d061636b818483db003c1ab81d9121e01bc08e81ed049a367c2d883530aee36aa126c357121e034c14b8cc483db003c1ab890f04f236120f2cd8303ca36120ecc0d5037e015206ac1ed001e047402a8013036a078c215814701aa33b40958b8a828f35945cd812b840e0762037c11d00aa003c0a38d891ad209346d18125173e1bec1e381290256123c44b806e849b35a400981b503c60ca40ecc217049a190438b871506f20e8c70d81710356069c14c81d882ef25fc6b34147801e04740bb814684ff15cc0698451089e12fc66241779b5a21742f780d3089e112c75e837902ee33320a3c055001e36b413f861301a6051a13fcdad037e08220a3c147198909e614b8d82823b160408e8c3c84b3001c75886bc849f2dd437d86bc823b160408e41f78fb22e6a0bacba10bda2e9208ec175023a15cc02a8007001e07dc37d85850182256c27f88db08ea0bb431882791ad107de0df8dad03ca368a0bac58103ee05d400783c701a202941e18cc483ef05d40f6c6cb078d06661d3814303d905d6007811d02ea1614052847d0e2211641d3823f091e04a2052c113014905d61048dac823b16040078175023a184c34e8da2823b)))) (q (q (q (ReplayFast.packedGroup 6 0xe40ba805f0b7e17f415385770181017e01180471bde01a4011878102e900e6017804f0046017c2ba85cb1c3600e406c81031b52053c61b803f1bde016c5b1414f8f261c6403e8cf70082025209ac97110b1040e0278023003e04d41e38105020504d6017804f0072017c06c802300820254081c10302da310a081c02f009e00e402f85cb1c3615d406c805b004637c40af40d98b96386c3c98719004603646d48b99040e1f4c4068027186e2d8c2ad8cf681b3035c011811d00b204d201cc02f009e017c2e58e1b0aea3a8400f81b504ea00e406c8c8d1b4a0ce4469823b04c2072c1b98b630cda243c11e8237045223e206cc3f5005e017c02780390702376c3c9871901b207ac11387d31c721f6c100810281b300bc6f8813d009e008c0af40398b96386c01c80d9023b0e046ed87930e3215d43b186c50eaa089c3e983fd023a1cac49e8e390fb609b43ad820504060224286852d06ee0dd417b829313ee27cc3a040d98b96386c2ba86d101b204be03c805881b3008c09a405f805e013c01182e301b204bc0348199004607e4083830102ea01040aa855b01f216fc26c84f3044e017c422832305720634335412f804619140fc410587fa04ba06cc04f00460712054c1550ab6092204ac1550f261c642ba86c5044e1f4c71c8201057201c433580a9012902be27e80ae8167023405d87e90275016e0e8837b10c6087a02cc5cb1c361e4c38c85750ec61b4410384290c0e0f2c02c805b0d12041440681ab039a0fe405981230a1e0b74356814e80f3081c1e5805b01b206aa027c01f020100be00f81b5009e04940b38c330bc6059401785e51b12008c3e98de7040e19fc0e08b94805f007c092802300f20b7c2bc829d1b0e074c017416582ce007c092802302c9059e2c0801d0711058611387d303461c1a027c04f0bca052600e83f481430e0421687511bb6072c0de866d04460dcc248404f814205242c28d81003e346c0118d8f1b1a013c660411f808e047c27283c0818b007c06f40a18292031405083e902a614f427784e50946047c6c44149818a011c6f780c50142007c061816100f21a445af40a18142007405240c5803e03140118d1b0046007c00e8148818b03140b2cd831b0205b46c74161820234b2062c5850b0200742bd81610ab6007400f80c482c3030433485ff1b6a06945b4412d96da17c45b740178b6a005a00ccd9300322d92057c0af0325040e2dc87930ec20e04715811d080a0ff449e808701120f14054812d02063a0464e402f986619fc017415f96de05b45b04137819a0e9a00fc583003d04d60b68ba4803f007c1c44131819632fa094c37904f90486247871c821f16dc16085ed1bc503fe5d285f5173503be5d2816d1731024e27e81c881032d4c0668b5680f3363c2f68d8a803f03fc00f85870b0603042c180790002365c2be8583012601e400f8739073e1ae40778df1010230f434e810f1ac636a403e8cf6821f1a746b18da10fa6091c0b340819be21ce41cf86b9053a02045f28c210d5e310a040c04307021d441cf86b91c62000400e81770fa60804085816f010201f46e3880119a102060408d008217010c1ea82e081df007c2c187390afa01e4087810b173203bc6b1410b8b0601e414e81e681eb2e945ba807d1715017e11f822707fa017c09783a680bf00cc26c805f026e02a41dc404b809635aa077c5750ec63a8405880ee8127024c00f82408127007c00e81a10b0e024c6af8b5f1b1e362c2f6857d080208a43cc409380f2161c000801f0b0615f46cb80f5047e08a404940f5827a0e042ba8b670ea20972049c2a7012601a2075c00100223a42034cb6b0bda2dba025cdc5187e01f467f403b865e0cb4135821103e900d62dc83cb0c021a22019c15500821a0c321402f844e1aca014c2c109be263a00fc583003e01a40008d970342160c212857d1236123c424845f0f72048461e891b091e212422f86f31236123c40e812919f5007e00f80350b0603c200fc131006a15f42c385830066007c014807500620174702802d005e089c085844b1b59007e09880350afa161c019857300ea00c402580eb00ba0bf4016892903aa0dfc01d87471c161144364801f01ea331a098c035003a04c409a409381261aaa01ac16102be00d403485831ad210340b280cf0ab62da20b2c0350b0603fc0af81611ad20de41ab81a1081a2da46f8890f06ba1d4c61e847b0dae1c643b082270fc60c720b0c15f009a03fc034857d02c233ec06781c70be505862be863e82bf00d407f815f05fa1c9a0afc5830afa36d2034c5870b0636f401985ef00d104d62c38033003a018a075c1dd1735018e3c48d848067068403c800101d600cc2c1857d00c6246c247884908be10943798db4826300046c041218de6359a019c07901d6246c247884908be13ec0a987b9006600042c1839f0d7203fc0908d611896089c3e98e390e0e080415c81cb0cde23dc0d941218aea3a841c0875106c20fdc46187e481d703ac2c1807901e300046cb40eb81d615f42c18079003a03c4309869d021e30f46f882a0821f0bf40b38db481e303ac2be858300f2184c077c0e71b4103ae03c8187003a360a070c8db108e256a058c3cb11c606ba03cc07900d10026004805c813b060433540798b0620f203ac3031b2501be011812480d7008c68e4061807e) (ReplayFast.packedGroup 6 0x3c00c84e68027003c00c839f0e06005c002801301a6055c10f81611799004e00780130032005c01180050d2201745b78b6302320f2c7028b3a8033005c2fa800f004607f200bc00f000a000400b80191b3e1a44273812716c900660078017000a00041ab86910031005e0078023000a000403381f88027001400085e5000a00040a4400f803e065c002c00f000a20ea007c0051b26006c00980231b3a003c1cf86b9002e2e5c0ca84fd0296365a00dc0051b22005c0028b970026008c0078575073e1b143b186b9003630d471c817f0fb9006e0028013001e1a443c540178026139c007c005002e003c011826f1b25005e0028013004636742f68d99002e006c6c84017800a004c00b8c35004636742f88d9b0bda3664113802f000a330c33480d108fe14f40a98cf5094612a426c84e90106009c5cb83210322096c14880dd017e0ee2013c1af1c0e1d6a00bc0050026008c6ce85ed1b32005c00dccc30cd203440a984fd19e9005e0028013004636742f68d991b22005c5cb8cc30cd203440548cf4802f00bc0028013004636742f68d99040e0f2c0148cf5008a19a40a98def09b22d840d7860b1019004e002800f803e3472002c02f009e008c00285f9001e006c0098017015e010c1fa802701a62f3404a8208804f1e4c38c8db3187201f404a8cf8802f172c70d8575002e37c41fa805b096d005e2fc8013008e37bc00b820702a22cea00bc5cb1c36024a009c017002604342ba80130efe172c70d802700b6013400f8135020a0f1a009c0270082004c04a86588027009c0208421002603b2013c02701ae00ac3e9811d052900ae61b805916e9009e2e58e1b0aea1b4421081f7023a04ba00bc5cb1c3615d401380170efe016c6f8817916ad005e0158201002e02dc3e083f4802f172c70d85750ec6008c1fa856d00b60f145b28b63002e2dba015c5cb1c361e4c38c880d034e07ec0db80a1096d009e03d802b0efe035c013820712dd009e00f8027078d00ae015820709e900ae08d85cb1c361e4c4ce87190aea1b440d381ab03f6378c0e781cd044a0b5401a80d704c626d43928e630e521cbc73a802b05861a8c572866315bd00d621081f700f2153a00dc02f009e003c01a801b0096010c0a8803f01b2029201fc5750eaa13f422d845d08be123c2a6803f06c1012e3c9871900460a7427380f4803700d4017804f001e1e4c38c8005004601ec02381510096013400d8df10c2e216200dc01b1be22d542f48b6c809700bc0278035001e01a201ccdef167500d6017804f001e008c01a803900961a746d4814f0bfd012e0c38c36807300e43e9869d052900e60998c36806b00bc027800f004604f401a8df102be2d8a01ac07b0046007c01a83c7019a00e4013c7930e32008c6f1802705a601646d44039840e03ba01ac55b027a01ec1418b3b16c6035c02c400f800a013c011800f0afe078a007c035000a013c0118039001e012c35e805f0402020402581b5014a11fc4a9838b0216004202fc7cf0e2e1d4402f40818b3203442d2405f814a048429e404b81560f7a01fc3c50229003e01c8005003e003c1e380d1007e1fdc10e8cc4807f033406a81051919003e01a8005009e008c0078201007e14f40a981550ada1f042b58264801f00e401a8005005e013c025847f0322096c06e81ab0af21c0c0078c3a8097008c01fc1bb02da17fa01cc035000a00bc02780390046012c01f8df100be14f40a98535082a17c404f882e80bf02040e886ed0f361c32025c01b09fa37c40e4837b025900e601180390a7a054c05485351be21f2c2844039804637c40dd803902da1da201cc359198900d6002804f004600bc01c80ff006a017c2fe85790095017e14f8c38806b00d4023802301fe081c1148def0d3e0aca01cc02f009e001401a80390a7a054c27e84ef01621e44103815309fa14f424780c101a2017a060c20705f62f92058c023008e37bc3c88207018202c45b740c1840e011c6f785f1013e34045b68027050a1c6a04fc4a3023e079a02fc2fb179900e601c829b000900e6027802f000a00d408984fd03920de42bc81f2806b17e402f803901ae14f40a9848f09b2030404f8207006a0bec61b40c180be00e40a984d901ae17e404f8207006a33140688cf70ab62d8c058c285059100d610384471c1600d419585cd06ee145416c81230b2211aa01cc03900bd027e01180ee80bf008c175830101fd012e6d585f51b7500e601c8023191a05b464c4039813e00e43808ea10ec6032c0588cc48073081c21b81ab00720f2c03c80db0c6900e62bc8da0800b00bc02780230072017c2ba85cb1c36012c02180c100b6001406c8659012a05aa06cc0430702376c3c98719004606d405580d90d7a1f4c71c87db04021054160885f021605bc68040d989c22dbc3398b568157010c0aa84fd04710016021800516aa034c0688b6501562d5a060c3f5009e00bc02f80390096010c1c483e102b212bc2bb81e4809701a4025829d015f13d410387d30cb1012e3c987190046012c07a82070fa6310c0878be48127203425b4069808e37bc0a884e71675017e01c802f009e008c08381f900be024c0348199008613f40aa80f880d3008c03481988127008c0fc83430126030405781368183008c0348136812732642f68c9480d307e40498df106f601a202fc04f0046)) (q (ReplayFast.packedGroup 6 0x1ca018c009002205ca016cdf11c0a08041e285c10b5a0044004808500ea00c4031802d0546040201ec01102aa0294045858500dd00ae01589528077060c0048011015a005c01782ef04b637c41008155008200cc2818953011a026403985db033e029424183210d3621942118084805f37c40088155005e292c19a832d0afe0862017cdf1002200240aa80a5042a00bc036828e805f06440aa804100e602ec0178e91002a02342b882cb0cd500be020815500e6064400482450912147409d8025811a3a42008c00902aa01040088df1004a190c09d818104621624017820d03361e7413382450b0e37b4244808d0a4a01ca017c0250c8605540088041027606046f88231058a1624004856d0f2a161c036807f04ce01ea012c025005e00ec2aa803d1ca615b201ec03b0a7619ac29b84f90022007c10982110596029c6a4403b802237c40aa803b0abe14743d5403b807a15b4008803b017200bc01280090a06020c122826701e602740cd403d805e009428f8e52807700bc0128155008239cc03982130a3e3942017c0111be200240aa85610ace0184050402b81320e42012c0110706007c2c18d48802300240aa80410b1202240128e7300e6084c10880330a3e00ac1f5801109ee161c0cf807b022206b401e83208057147c2ac83d50a0500460208155004a01cc2c48e730426022410880330a3e0fac0158953002201f41928309149606b404f402b808205540128073011239cc108803309ee067c004830512f2045a012c0890b1200240aa8041014610fc2c3802b0076147c03d826b0086009402b802e8087028c044802b0076147c21f8e528057028c21f808902aa010442b80c7064e0cbc03e40258146161c21f80890b1200240aa8041005609ac01281bf005f01f419380c6804b055405180890b0e01042c48009005609ac01984f7033e15ac18284d90b06254c0fc801f00fa004400b832704be0084012857d064210f422f84d1008618e434b804d0eda07c4229802e8147019c05180c70ab2159c05440a3815e15b2044c155008202240588072811301040aa80890aaa147c37c4089878a02ac10680a30b0e007c0208857181e329c02b8589001201ec13380f30c8619ac32684d902d2350c022875f007238ac2498088816302ac05180af9d2200840d880e88157028c02081550f8215b404a800303d202f419080f30102193472940a38b12055402080a30156157c2b3881b0df214042c183ea8157028c054c5890012055402087ab0df2147446440a38b1200240aa85550aae028646487aa810b013c38181ab02e502062aa851d0df101b62af85250f5500f603680fd007900260aa80410012207427e80ab0c8604ec2ad808480133a440aa80410102117c23e847908e611fc004800b0ab60284739807304020f140518183044202a432182b9014a007c6a9834d01261d22054c04102aa3a44040847908e6002405080730146060c1108181078a39cc005855b08fe136427f8455002e0554052801f1a86066c13380e9056e18e4083809a814b075c11940a380820554748808108f211cc00480a100e6156c33586b102761dc4051830b0461028602080b28013020423f847308f23a440aa8041019e02a40048125014208040528073004202fc074808304b613cc2788107008d02960508009019e020423980a5019e02bc1748684815f05540208643007e13cc191832704420862052c47302aa0104335813b09e6088405240a18082020423984790002055404a808309e613c40c5845c8013020423c80090ada025472940098142007c6a180410152033c040847f08e611e40008155040200ec26c84f3010602fc00440a9814203aa052c2e90a860b2a050c0070b06010442b8007019e020423f847308f211f40aa80c901060254108807d064a0c24525877d013f097c0e140958f8210fc2b6408183220c841578e9102aa010404087c10ada01dc21f813b099a1162049c719059e34d2040c08102aa110a040c8db03220bbc01984f309b208041908e910002055402088571be200840888073044201f41938219003e161c6a1800980e60f1460780450eca1ae4004810903bd01f6165803e80f706444d980e880ef055402087c10006023403b8e47064e12e203cc03901ed01c60aa87aa80df0fac0334069831a37c43d5406782aa010403982550ad900ee02080330afa019c01d400380821f04010800280cf05741968323033609ac0d9839900e1017e020828d02aa064419182e7007d005e0aa804106120a1c15482a501d1001600b800480bb005c288405b802e107202cc01706a5015600b854c809f005c1cf404d802e1112025c0170b95011e00b8604808b005c1d84043891e18e41a0403f827e015409c4039880e100c6aa40358202343a017cd511aae0de46ad402b82aa064407484d30912155427686f8805300a40a680068053006c6074027802e039a00dc01f00dd00360068d38802f16c400b801f0482030c01185b31a29005e183815b002e160c05680070f72005c2c180ad0002014431640198b0602b200bc5b31a69004e011804e801f16e4002400d803e344c0118d768013085c69c4005801e0064348801b000a004c00b80090576119a004c00d001e00641cf86b90046001407a80091675003600280130032003c00d8691008e00344a980388037) (ReplayFast.packedGroup 6 0xa2001c02b0046008400180010aee00b427d891b109213c424784a308be1a041dd83f7002a33940b18ce6805b1fe41e340298046000c67083c7040e1ee427d891b00521dec2ce84b0805700840118d3e804b00840018025005a008c4ab802a805b00940108001018a3432012c12500060084011802500570f1c3b58b88804b15dc0118021000203440128d43195604a465840258ed62dfa010c001000e00443dc80511b2236046b08d1d1bda0082007c23f000a003c6a74019803a0062010c1a1000200245cb8011006d002600080091ac100560688014802f17b400b401b800200d2005c00b00b500662c28c868027004c69b401784ae012a00acca7000a32d2009c5851a95003e2f68d4a800715dc0018001002a006c18f4003802a1604001800f1a8234fc0708d46801f0054011800e800700540018d41003e01aa001c013002a16046a28d3f1a8e005c6a187331722000c49c40178b0218bc69f400f803e05140078d10802b005440e8018802b16042c180ad00a2004400088db08be34746b08d811b22051c7488b968017002c0a140118016001a004c0051a81000e01587c1012a005400b800901d200c4001866b1082031c008832500c10046004802b01d2000c0aa8031002a08c43354009802e005401580950ada1f04012851f010614ec33587b1107e0c9c004800300c2031a004c015001200ac3e080170ada009413280950a3e020c29c804102aa14ec335883f061200443d882e704e20c8430c8637084613dc26c83c5015a026c0214017802a00ac2b680090abe155c122802502820f6c00b80210cd600b4190848300720632016c0210cd6002400a802b0ada155c1228025007a04aa010c01700120054015856d0aae0914012812b0f8200443d882e7107e09c4193848304e60084190401780120054015856d0aae0914012812b0022005c2e383210f620b9c2418270804b005432182e70065005e26b824501ca002400880ad02aa15ac00b802b1be2096c2ab80150ada050409583e10b8e0b9c41f828d061e18dc2bc8423009e1c0c01281730352074c0e88b72804b02b46a4401580220024056802b012a15b4012851f09f2020c0aa8501002a0fac2bf856b09b20f1400b802d09a202b431c806502e6008c04d8d42805b004401580950ada009428f84f90106140400a83eb0afe00b4122828d05ce171c7484015805a009427c802b012a004474880150b8e1614162828c805b00ac04a802509f2004401680150b0a017a016c02b0ada0f140048011015a0094280801b1a861364022875d1bea025428f83eb0afe017c22f834d1a7d009601580950ada1f040088155008204ec01880251c0a015c37b80c700da155c28c857f012e1b0a012c04102aa04ec0188643058a00ac0168025005e3a4401d8321007b0abc03b403b801200440568c0f005615b41ed8031078a025400a84870a8e15041388017056218dc03280791a8500c601580950ada1f040c880e9048a149400180830306031c19a8e46805f01040aa813b005600940178321055e01dc748402f8c860b1c162804102aa04ec01580950ada0044292802f04e2120c2bf808307d615141c8402f805615b4292800904d212e424440258082055409d802b004a1f02015c02b064600bc32182c7006500be01880110402002426c802f0a7613e433582b9007a0f14092803f04b600ec4c78185008d00ee175803a807f0024008820100621364017853b0cd60ae401e83c500560c8c193821907ce13e40c8845f007e0bac02a853e807f263c0c280550f1900f6015802f0a7619ac15c853509f214e42ab8559002201040aa8309064a0024039803f009a03a4030803d103501866f88e46809b080412d8e550c3218dc211804d000a011c688404d815a34d416787151d4e05ca021cd43000a358a01fc04102aa00fa017c155008200bc2af851d0a3e00fe190807300e200f60108e908077092c6b1402f806200440158323064e086401782c70cd60c642c0892d00730c941918011001209c403d4031802200ac191832704320c940aa804112a6052c1f085db09da13dc039809108720084041832101d2120c72a402b82aa0104015803f05d20b2c071803d078a00ac0048011015a0554020803f05d20b2c00d8c0f057208046a180310b021614052805700720d9469a403182aa01040158009002202b4100803f05720ba4165801b007a0f146a1803109b21be42ab85550276151c01d83eb041e192c244879c807b00ec0158009002202b40aa8041007e0ba4165801b181e005c092820100e6019c40d851b043201fc02b8e910042350c2c0832101d2117c040825b056209a424485570ad61be426c86670c6e06ac03283410e021d8c3b786b508a60ff46ab403b8056002400880ad02aa010401f82e90596006c15c82010ac215642b386f909b214046a18031078a01cc03380bf043216043d5857f091100c64c78d34805f00242818032805705540158df10cd608c415c8009002202b4017825b040200c401181ab01261bfa015cdf102aa0104015806d008500b601180308057060c0048011015a00bc12d8e0504020554020803b005601a4041845f00c202ec03983c507ca037c0118ea51aa500ae01d802b001200440568df1005e094c177825b02aa01042b3803d033a15fc158828d0902133c0168043804a))) (q (q (ReplayFast.packedGroup 3 0x3704391876b011e368c0dc80b4801f007c004400d800201440064003801e000c0008db519fa004402484fd10ae076c5b4401186860be43938da2801f0004006cd49001700040028d68801300046a44007803e000407d40038ff6000600680090b0600440038ded001a00042c18d610006367468e8b97001615fc0298d98801b003400080c5001e160c685400f8b060142006c00d000a003c2bb8d66801f003400285811abe000c013857f047d00362bb81a100a20034001857f001d00362c081a100a2351c0138d3e800716042c180030042005432880010202001400640158006008400d4003804a008400180230ff2) (ReplayFast.packedGroup 2 0x1e0048005001a001c2c48100801b000c6af40079ace000c0d08051000e004c6af858502620062003c0011ae6000469e81d3003a001c00080171909000e0008db5000235a4001800d001e0de40d08001173e205c61e8641045625fc203875300b21b5c38c85a3010e0c740b8805d04860b5c218865d0416)) (q (ReplayFast.packedGroup 1 0x262c1883d000236b2003c0010b41000e3f08d450003002c0048001000615f40284001800203c2001c00101e2000c003858900a1000e00180011b11) (ReplayFast.packedGroup 0 0x400280068003000c00480010159))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27180 : (runProg 6 (evenMask 217) (s27180,get4 s27180 0) p27180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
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
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h54 h55 h66 h75 h85 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have good : Claims4 f s27180 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4802,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z6074,Z1095,Z1095⟩,⟨Z1992,Z7088,Z1992,Z1992⟩,Z2952⟩,⟨⟨Z310,Z5223,Z310,Z310⟩,⟨(R Z1383 u25 25),(R (R Z6306 u25 25) u89 89),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2177,(R (R Z7216 u25 25) u89 89),Z2177,Z2177⟩,Z3192⟩,⟨⟨(R u9 Z525 9),Z5531,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1578 32),Z6546,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2341,(R (R Z7442 u25 25) u89 89),Z2341,Z2341⟩,Z3495⟩,⟨⟨Z764,Z5773,Z764,Z764⟩,⟨Z1843,(R (R (R Z6921 u25 25) u75 75) u89 89),Z1843,Z1843⟩,⟨(R u114 (R u113 Z2554 113) 114),(R (R Z7688 u25 25) u89 89),(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,Z3758⟩⟩,⟨⟨⟨Z172,Z4921,Z172,Z172⟩,⟨Z1147,(R (R Z6125 u25 25) u89 89),Z1147,Z1147⟩,⟨(R Z2028 u119 119),(R (R (R Z7107 u25 25) u85 85) u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z2999⟩,⟨⟨Z349,Z5272,Z349,Z349⟩,⟨(R u32 Z1431 32),(R (R Z6360 u25 25) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,(R Z7311 u75 75),Z2217,Z2217⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z622,Z5571,Z622,Z622⟩,⟨(R u32 Z1642 32),Z6622,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R (R Z7515 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3531⟩,⟨⟨Z883,Z5849,Z883,Z883⟩,⟨Z1867,(R (R Z6989 u25 25) u89 89),Z1867,Z1867⟩,⟨(R u114 Z2668 114),(R (R Z7706 u25 25) u89 89),(R u114 Z2668 114),(R u114 Z2668 114)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5060,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1212 32),(R Z6152 u54 54),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2073 112),(R (R Z7126 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3075⟩,⟨⟨Z400,Z5336,Z400,Z400⟩,⟨Z1486,(R (R (R Z6450 u25 25) u85 85) u89 89),Z1486,Z1486⟩,⟨(R u48 Z2259 48),(R (R (R Z7343 u25 25) u75 75) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3337⟩,⟨⟨(R Z670 u73 73),Z5626,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1658 96),Z6733,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R (R Z7579 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3619⟩,⟨⟨Z968,Z5962,Z968,Z968⟩,⟨(R (R Z1922 u97 97) u117 117),Z7050,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2776,(R (R (R Z7726 u25 25) u54 54) u89 89),Z2776,Z2776⟩,Z3847⟩⟩,⟨⟨⟨Z277,Z5156,Z277,Z277⟩,⟨Z1327,(R Z6238 u75 75),Z1327,Z1327⟩,⟨Z2144,(R Z7153 u54 54),Z2144,Z2144⟩,Z3124⟩,⟨⟨Z497,Z5414,Z497,Z497⟩,⟨(R u32 Z1533 32),(R (R Z6505 u25 25) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2317,(R Z7411 u85 85),Z2317,Z2317⟩,Z3395⟩,⟨⟨Z719,Z5720,Z719,Z719⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6830 u25 25) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R (R (R Z7634 u25 25) u85 85) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3665⟩,⟨⟨Z1022,(R Z6012 u54 54),Z1022,Z1022⟩,⟨Z1960,Z7069,Z1960,Z1960⟩,Z2840,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4822,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u54 54),Z6092,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u55 Z1997 55),Z7093,(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z2962⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5230,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1409 u75 75) u89 89),Z6316,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2183,(R (R Z7238 u25 25) u89 89),Z2183,Z2183⟩,Z3210⟩,⟨⟨Z588,Z5547,Z588,Z588⟩,⟨(R u96 Z1599 96),Z6568,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,Z7487,Z2345,Z2345⟩,Z3501⟩,⟨⟨(R Z773 u75 75),Z5787,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1847,Z6933,Z1847,Z1847⟩,⟨(R u114 (R u113 Z2558 113) 114),(R (R (R Z7692 u25 25) u54 54) u89 89),(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,Z3762⟩⟩,⟨⟨⟨Z176,Z4946,Z176,Z176⟩,⟨(R u55 Z1161 55),Z6132,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R u48 Z2044 48),(R Z7111 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3025 u51 51)⟩,⟨⟨Z353,Z5287,Z353,Z353⟩,⟨(R u96 Z1445 96),Z6380,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,(R Z7322 u75 75),Z2227,Z2227⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u9 Z630 9),Z5584,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1646 96),Z6652,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),(R (R Z7520 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3566⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5867,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1871,(R Z7017 u54 54),Z1871,Z1871⟩,⟨Z2673,(R (R Z7711 u25 25) u89 89),Z2673,Z2673⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5072,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),(R Z6186 u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u9 Z2090 9),Z7139,(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3099⟩,⟨⟨Z405,Z5362,Z405,Z405⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6462 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R (R (R Z7347 u25 25) u75 75) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3352⟩,⟨⟨Z678,Z5649,Z678,Z678⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6740,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R (R (R Z7583 u25 25) u54 54) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3635⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5976,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1929,(R Z7055 u75 75),Z1929,Z1929⟩,⟨(R Z2784 u117 117),Z7741,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3854⟩⟩,⟨⟨⟨Z287,Z5183,Z287,Z287⟩,⟨Z1349,(R (R (R Z6249 u25 25) u75 75) u89 89),Z1349,Z1349⟩,⟨Z2156,Z7161,Z2156,Z2156⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5430,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1547 96),(R (R Z6510 u25 25) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,Z7420,Z2328,Z2328⟩,Z3434⟩,⟨⟨Z724,Z5744,Z724,Z724⟩,⟨Z1809,(R (R (R Z6834 u25 25) u54 54) u89 89),Z1809,Z1809⟩,⟨(R u112 Z2482 112),(R (R (R (R Z7638 u25 25) u54 54) u85 85) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3675⟩,⟨⟨Z1029,Z6026,Z1029,Z1029⟩,⟨Z1970,Z7073,Z1970,Z1970⟩,Z2892,Z3879⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z4860,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1138,(R Z6108 u75 75),Z1138,Z1138⟩,⟨Z2014,Z7097,Z2014,Z2014⟩,(R Z2970 u50 50)⟩,⟨⟨Z333,Z5240,Z333,Z333⟩,⟨(R u32 Z1414 32),(R Z6332 u54 54),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2198,(R (R Z7242 u25 25) u89 89),Z2198,Z2198⟩,(R u55 Z3228 55)⟩,⟨⟨Z606,Z5559,Z606,Z606⟩,⟨(R u96 Z1603 96),Z6580,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z7501 u25 25) u85 85) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3510⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5815,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1852,(R (R Z6960 u25 25) u89 89),Z1852,Z1852⟩,⟨Z2646,(R (R Z7697 u25 25) u89 89),Z2646,Z2646⟩,Z3767⟩⟩,⟨⟨⟨Z186,Z5001,Z186,Z186⟩,⟨Z1191,Z6140,Z1191,Z1191⟩,⟨(R u48 Z2050 48),(R Z7117 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3044⟩,⟨⟨Z377,Z5304,Z377,Z377⟩,⟨(R u96 Z1452 96),(R (R Z6408 u25 25) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2237 u75 75),(R Z7326 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3318⟩,⟨⟨Z648,Z5598,Z648,Z648⟩,⟨(R u96 Z1650 96),Z6672,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z7545,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3591⟩,⟨⟨(R u114 Z927 114),Z5879,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7040,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z7716 u25 25) u89 89),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3827⟩⟩,⟨⟨⟨Z262,Z5116,Z262,Z262⟩,⟨(R u96 Z1236 96),(R (R Z6191 u25 25) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u9 Z2102 9),Z7144,(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3105⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5379,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6484 u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R (R (R Z7352 u25 25) u75 75) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3378⟩,⟨⟨Z695,Z5679,Z695,Z695⟩,⟨(R u114 Z1750 114),Z6746,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u48 Z2462 48),Z7590,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3644⟩,⟨⟨Z992,Z5990,Z992,Z992⟩,⟨Z1951,(R Z7059 u75 75),Z1951,Z1951⟩,⟨(R u55 Z2796 55),Z7817,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3860⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5189,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1355 u89 89),(R Z6262 u75 75),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2165,Z7170,Z2165,Z2165⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5484,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1557 96),(R (R Z6524 u25 25) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,(R Z7433 u85 85),Z2333,Z2333⟩,Z3455⟩,⟨⟨Z738,Z5751,Z738,Z738⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6851 u54 54),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2487 112),(R Z7645 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3708⟩,⟨⟨Z1038,(R Z6054 u85 85),Z1038,Z1038⟩,⟨Z1974,(R Z7077 u54 54),Z1974,Z1974⟩,(R u49 Z2904 49),Z4742⟩⟩⟩,⟨⟨⟨⟨Z160,Z4900,Z160,Z160⟩,⟨(R Z1143 u85 85),Z6118,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2024 u119 119),Z7101,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2988⟩,⟨⟨Z344,Z5263,Z344,Z344⟩,⟨(R u32 Z1424 32),Z6345,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2207,(R (R Z7247 u25 25) u89 89),Z2207,Z2207⟩,Z3260⟩,⟨⟨Z617,Z5565,Z617,Z617⟩,⟨(R u96 Z1608 96),Z6606,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),(R Z7511 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3521⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5834,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1860,(R (R Z6984 u25 25) u89 89),Z1860,Z1860⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7702 u25 25) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3774⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5028,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1198 u85 85) u119 119),Z6148,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2065 112),(R (R Z7121 u25 25) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z382,Z5311,Z382,Z382⟩,⟨Z1466,Z6426,Z1466,Z1466⟩,⟨(R u48 Z2249 48),(R (R Z7334 u75 75) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3328⟩,⟨⟨(R Z665 u73 73),Z5616,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1654 96),Z6712,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R Z7569 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3615⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5954,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1906,Z7045,Z1906,Z1906⟩,⟨(R u49 Z2700 49),(R (R Z7721 u25 25) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5143,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z6212,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7149,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3115⟩,⟨⟨(R u9 Z465 9),Z5393,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1522 32),(R (R Z6496 u25 25) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z7362 u75 75),Z2295,Z2295⟩,Z3388⟩,⟨⟨Z704,Z5704,Z704,Z704⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6795 u25 25) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z7603,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3653⟩,⟨⟨Z1014,Z5998,Z1014,Z1014⟩,⟨Z1956,(R (R Z7063 u54 54) u75 75),Z1956,Z1956⟩,(R u55 Z2807 55),Z3868⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5203,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1359,(R (R Z6276 u54 54) u75 75),Z1359,Z1359⟩,⟨Z2169,(R Z7181 u75 75),Z2169,Z2169⟩,(R Z3182 u54 54)⟩,⟨⟨Z518,Z5513,Z518,Z518⟩,⟨(R u32 Z1574 32),Z6534,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2337,(R (R Z7437 u25 25) u89 89),Z2337,Z2337⟩,Z3467⟩,⟨⟨Z743,Z5765,Z743,Z743⟩,⟨Z1821,Z6895,Z1821,Z1821⟩,⟨(R u114 (R u113 Z2550 113) 114),(R (R Z7662 u54 54) u85 85),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,Z3724⟩,⟨⟨Z1046,Z6062,Z1046,Z1046⟩,⟨Z1978,(R Z7083 u85 85),Z1978,Z1978⟩,Z2946,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4804,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1096,Z6076,Z1096,Z1096⟩,⟨(R u55 Z1993 55),Z7089,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2956⟩,⟨⟨Z320,Z5224,Z320,Z320⟩,⟨Z1395,(R (R Z6308 u25 25) u89 89),Z1395,Z1395⟩,⟨Z2178,(R (R (R Z7227 u25 25) u85 85) u89 89),Z2178,Z2178⟩,Z3193⟩,⟨⟨Z531,Z5536,Z531,Z531⟩,⟨(R u32 Z1580 32),Z6548,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,(R (R Z7443 u25 25) u89 89),Z2342,Z2342⟩,Z3496⟩,⟨⟨Z765,Z5779,Z765,Z765⟩,⟨Z1844,(R Z6922 u75 75),Z1844,Z1844⟩,⟨(R u114 (R u113 Z2555 113) 114),(R (R Z7689 u25 25) u89 89),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,Z3759⟩⟩,⟨⟨⟨Z173,Z4932,Z173,Z173⟩,⟨Z1148,(R (R Z6126 u25 25) u89 89),Z1148,Z1148⟩,⟨(R Z2029 u119 119),(R Z7108 u85 85),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R Z3020 u51 51)⟩,⟨⟨Z350,Z5276,Z350,Z350⟩,⟨(R u32 Z1432 32),Z6362,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2218,(R Z7312 u75 75),Z2218,Z2218⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u9 Z624 9),Z5580,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1643 96),Z6632,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R (R Z7516 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3533⟩,⟨⟨Z894,Z5851,Z894,Z894⟩,⟨Z1868,(R (R Z6990 u25 25) u89 89),Z1868,Z1868⟩,⟨(R u114 Z2670 114),(R (R (R Z7707 u25 25) u54 54) u89 89),(R u114 Z2670 114),(R u114 Z2670 114)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5062,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1215 32),Z6158,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),(R (R Z7127 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3077⟩,⟨⟨Z401,Z5337,Z401,Z401⟩,⟨(R Z1489 u25 25),(R Z6456 u85 85),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2260 48),(R (R (R Z7344 u25 25) u75 75) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3339⟩,⟨⟨Z671,Z5634,Z671,Z671⟩,⟨Z1712,Z6734,Z1712,Z1712⟩,⟨(R u112 Z2435 112),(R (R Z7580 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3620⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5964,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7051,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u114 Z2777 114),(R (R Z7730 u25 25) u89 89),(R u114 Z2777 114),(R u114 Z2777 114)⟩,Z3849⟩⟩,⟨⟨⟨Z281,Z5158,Z281,Z281⟩,⟨(R Z1330 u25 25),(R Z6244 u75 75),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2145,Z7155,Z2145,Z2145⟩,Z3126⟩,⟨⟨Z498,Z5416,Z498,Z498⟩,⟨(R u32 Z1534 32),(R (R Z6506 u25 25) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,(R (R Z7412 u25 25) u89 89),Z2318,Z2318⟩,Z3397⟩,⟨⟨Z720,Z5724,Z720,Z720⟩,⟨Z1796,(R (R Z6831 u25 25) u89 89),Z1796,Z1796⟩,⟨(R u112 Z2479 112),(R (R (R Z7635 u25 25) u85 85) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3668⟩,⟨⟨Z1023,Z6020,Z1023,Z1023⟩,⟨Z1963,(R Z7070 u85 85),Z1963,Z1963⟩,(R Z2866 u54 54),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1121 u54 54),Z6096,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2004,Z7094,Z2004,Z2004⟩,Z2965⟩,⟨⟨Z328,Z5231,Z328,Z328⟩,⟨(R (R Z1410 u75 75) u89 89),Z6318,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2184,(R (R Z7239 u25 25) u89 89),Z2184,Z2184⟩,Z3211⟩,⟨⟨Z590,Z5548,Z590,Z590⟩,⟨(R u96 Z1600 96),Z6570,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2346,(R (R Z7490 u25 25) u89 89),Z2346,Z2346⟩,Z3503⟩,⟨⟨Z774,Z5795,Z774,Z774⟩,⟨Z1848,(R (R Z6935 u25 25) u89 89),Z1848,Z1848⟩,⟨(R u114 Z2574 114),(R (R Z7694 u25 25) u89 89),(R u114 Z2574 114),(R u114 Z2574 114)⟩,Z3763⟩⟩,⟨⟨⟨Z177,Z4957,Z177,Z177⟩,⟨(R u55 Z1164 55),Z6134,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u48 Z2045 48),(R Z7112 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3031⟩,⟨⟨Z354,Z5293,Z354,Z354⟩,⟨(R u96 Z1446 96),(R Z6402 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R Z7323 u75 75),Z2229,Z2229⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u9 Z631 9),Z5585,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1647 96),(R Z6656 u54 54),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),(R (R Z7521 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3569⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5869,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1873,(R Z7037 u75 75),Z1873,Z1873⟩,⟨Z2674,(R (R Z7712 u25 25) u89 89),Z2674,Z2674⟩,Z3823⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5083,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1221 32),(R Z6188 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u9 Z2093 9),(R Z7140 u54 54),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3101⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5368,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6468 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R (R (R (R Z7348 u25 25) u54 54) u75 75) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3357⟩,⟨⟨Z679,Z5651,Z679,Z679⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6742,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R (R Z7585 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3639⟩,⟨⟨Z989,Z5980,Z989,Z989⟩,⟨Z1931,(R (R Z7056 u75 75) u85 85),Z1931,Z1931⟩,⟨(R u55 Z2790 55),Z7806,(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3855⟩⟩,⟨⟨⟨Z288,Z5184,Z288,Z288⟩,⟨Z1350,(R (R (R Z6250 u25 25) u75 75) u89 89),Z1350,Z1350⟩,⟨Z2159,Z7162,Z2159,Z2159⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5453,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),(R (R Z6512 u25 25) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z7421,Z2329,Z2329⟩,Z3437⟩,⟨⟨Z735,Z5745,Z735,Z735⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6836 u25 25) u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2483 112),(R (R (R Z7640 u25 25) u85 85) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3677⟩,⟨⟨Z1031,Z6030,Z1031,Z1031⟩,⟨Z1971,Z7074,Z1971,Z1971⟩,(R u49 Z2895 49),Z3880⟩⟩⟩,⟨⟨⟨⟨Z141,Z4863,Z141,Z141⟩,⟨Z1140,Z6110,Z1140,Z1140⟩,⟨Z2016,Z7098,Z2016,Z2016⟩,(R Z2971 u50 50)⟩,⟨⟨Z334,Z5242,Z334,Z334⟩,⟨(R u32 Z1418 32),Z6338,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,(R (R (R Z7243 u25 25) u54 54) u89 89),Z2203,Z2203⟩,(R u55 Z3229 55)⟩,⟨⟨(R Z613 u75 75),Z5562,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1604 96),(R Z6584 u54 54),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R Z7503 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3515⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5816,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1853,(R (R (R Z6971 u25 25) u85 85) u89 89),Z1853,Z1853⟩,⟨Z2647,(R (R Z7698 u25 25) u89 89),Z2647,Z2647⟩,Z3769⟩⟩,⟨⟨⟨Z187,Z5007,Z187,Z187⟩,⟨(R Z1195 u85 85),Z6145,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2058 112),(R (R Z7118 u25 25) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨Z378,Z5305,Z378,Z378⟩,⟨(R u96 Z1456 96),Z6412,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2238 u75 75),(R Z7330 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3320⟩,⟨⟨Z652,Z5601,Z652,Z652⟩,⟨(R u96 Z1651 96),(R Z6680 u54 54),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),(R Z7547 u54 54),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3594⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5930,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7041 u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u55 (R u49 Z2694 49) 55),(R (R Z7717 u25 25) u89 89),(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,Z3828⟩⟩,⟨⟨⟨Z263,Z5120,Z263,Z263⟩,⟨(R u96 Z1238 96),(R (R Z6192 u25 25) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2104 u33 33),Z7145,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3106⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5380,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6488 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R Z7353 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3380⟩,⟨⟨Z697,Z5686,Z697,Z697⟩,⟨(R u114 Z1755 114),(R (R Z6753 u25 25) u89 89),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u48 Z2471 48),(R Z7592 u54 54),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3645⟩,⟨⟨Z993,Z5992,Z993,Z993⟩,⟨Z1953,(R Z7060 u75 75),Z1953,Z1953⟩,(R u55 Z2797 55),Z3861⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5191,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1356 u89 89),(R Z6264 u75 75),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2166,Z7171,Z2166,Z2166⟩,Z3158⟩,⟨⟨(R u9 Z513 9),Z5487,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1558 96),(R (R Z6528 u25 25) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2334,(R (R Z7434 u25 25) u89 89),Z2334,Z2334⟩,Z3456⟩,⟨⟨Z739,Z5757,Z739,Z739⟩,⟨Z1818,(R Z6869 u54 54),Z1818,Z1818⟩,⟨(R u49 Z2499 49),(R (R Z7647 u54 54) u85 85),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3710⟩,⟨⟨Z1039,(R (R Z6057 u25 25) u89 89),Z1039,Z1039⟩,⟨Z1975,Z7079,Z1975,Z1975⟩,(R u49 Z2907 49),Z4751⟩⟩⟩,⟨⟨⟨⟨Z161,Z4902,Z161,Z161⟩,⟨(R Z1144 u85 85),Z6120,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2025,(R Z7102 u54 54),Z2025,Z2025⟩,(R u114 Z2989 114)⟩,⟨⟨Z345,Z5266,Z345,Z345⟩,⟨(R u32 Z1425 32),Z6347,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2208,Z7265,Z2208,Z2208⟩,(R Z3261 u119 119)⟩,⟨⟨Z618,Z5568,Z618,Z618⟩,⟨(R u32 Z1628 32),Z6608,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),(R (R Z7512 u25 25) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3524⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5836,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1863,(R (R Z6985 u25 25) u89 89),Z1863,Z1863⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7703 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3793⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5053,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1199 u119 119),(R Z6149 u54 54),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2067 112),(R (R Z7122 u25 25) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨Z383,Z5330,Z383,Z383⟩,⟨Z1480,Z6428,Z1480,Z1480⟩,⟨(R u48 Z2253 48),(R (R Z7335 u75 75) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3331⟩,⟨⟨(R Z666 u73 73),Z5618,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1655 96),(R (R Z6720 u25 25) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),(R Z7571 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3616⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5956,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7046,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u114 Z2773 114),(R (R Z7722 u25 25) u89 89),(R u114 Z2773 114),(R u114 Z2773 114)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5146,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1307,Z6222,Z1307,Z1307⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7150,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3117⟩,⟨⟨(R u9 Z469 9),Z5394,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1530 32),(R (R Z6498 u25 25) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,(R Z7370 u75 75),Z2312,Z2312⟩,Z3390⟩,⟨⟨Z706,Z5706,Z706,Z706⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6807 u25 25) u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2475 112),Z7612,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3654⟩,⟨⟨Z1018,Z6004,Z1018,Z1018⟩,⟨Z1957,(R Z7065 u75 75),Z1957,Z1957⟩,(R u55 (R Z2809 u51 51) 55),Z3869⟩⟩,⟨⟨⟨Z300,Z5211,Z300,Z300⟩,⟨Z1360,(R Z6284 u75 75),Z1360,Z1360⟩,⟨Z2170,(R (R Z7191 u25 25) u89 89),Z2170,Z2170⟩,(R Z3184 u54 54)⟩,⟨⟨Z519,Z5514,Z519,Z519⟩,⟨(R u32 Z1575 32),Z6536,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,(R (R Z7438 u25 25) u89 89),Z2338,Z2338⟩,Z3488⟩,⟨⟨Z747,Z5767,Z747,Z747⟩,⟨Z1822,(R (R Z6906 u25 25) u89 89),Z1822,Z1822⟩,⟨(R u114 (R u113 Z2551 113) 114),(R Z7666 u85 85),(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,Z3733⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6064,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u55 Z1989 55),(R (R Z7084 u25 25) u89 89),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z2947,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z4816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1100,Z6080,Z1100,Z1100⟩,⟨(R u55 Z1994 55),(R Z7090 u54 54),(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z2958⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5225,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1404,Z6310,Z1404,Z1404⟩,⟨Z2180,(R (R Z7233 u54 54) u85 85),Z2180,Z2180⟩,Z3207⟩,⟨⟨Z565,Z5537,Z565,Z565⟩,⟨(R u32 Z1581 32),(R Z6552 u54 54),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2343,Z7467,Z2343,Z2343⟩,Z3498⟩,⟨⟨(R Z771 u75 75),Z5784,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1845,(R Z6923 u75 75),Z1845,Z1845⟩,⟨(R u114 (R u113 Z2556 113) 114),(R (R Z7690 u25 25) u89 89),(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,Z3760⟩⟩,⟨⟨⟨Z174,Z4940,Z174,Z174⟩,⟨Z1159,(R (R Z6127 u25 25) u89 89),Z1159,Z1159⟩,⟨(R u48 Z2038 48),(R Z7109 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3021 u51 51)⟩,⟨⟨Z351,Z5280,Z351,Z351⟩,⟨(R u96 Z1440 96),Z6364,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,(R Z7313 u75 75),Z2223,Z2223⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u9 Z625 9),Z5581,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1644 96),Z6644,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7517 u25 25) u54 54) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3563⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5859,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1869,(R (R Z6991 u25 25) u89 89),Z1869,Z1869⟩,⟨Z2671,(R (R Z7709 u25 25) u89 89),Z2671,Z2671⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5064,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1216 32),Z6160,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),Z7137,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3078⟩,⟨⟨Z403,Z5342,Z403,Z403⟩,⟨Z1502,(R Z6458 u85 85),Z1502,Z1502⟩,⟨(R u48 Z2261 48),(R (R (R Z7345 u25 25) u75 75) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3341⟩,⟨⟨Z676,Z5635,Z676,Z676⟩,⟨Z1723,(R (R Z6737 u25 25) u89 89),Z1723,Z1723⟩,⟨(R u112 Z2436 112),(R (R Z7581 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3632⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z5966 u75 75),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1924,Z7052,Z1924,Z1924⟩,⟨(R u114 Z2779 114),(R (R Z7731 u25 25) u89 89),(R u114 Z2779 114),(R u114 Z2779 114)⟩,Z3850⟩⟩,⟨⟨⟨Z282,Z5160,Z282,Z282⟩,⟨Z1333,(R (R Z6246 u75 75) u85 85),Z1333,Z1333⟩,⟨Z2150,Z7156,Z2150,Z2150⟩,Z3131⟩,⟨⟨Z501,Z5423,Z501,Z501⟩,⟨(R u32 Z1535 32),(R (R Z6507 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z7414,Z2326,Z2326⟩,Z3399⟩,⟨⟨Z721,Z5733,Z721,Z721⟩,⟨Z1798,(R (R Z6832 u25 25) u89 89),Z1798,Z1798⟩,⟨(R u112 Z2480 112),(R (R (R Z7636 u25 25) u85 85) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3670⟩,⟨⟨Z1024,Z6022,Z1024,Z1024⟩,⟨Z1966,(R (R Z7071 u25 25) u89 89),Z1966,Z1966⟩,(R Z2890 u119 119),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,Z6100,Z1133,Z1133⟩,⟨Z2007,(R Z7095 u85 85),Z2007,Z2007⟩,(R Z2967 u50 50)⟩,⟨⟨Z331,Z5236,Z331,Z331⟩,⟨(R Z1411 u75 75),Z6326,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2188,(R (R Z7240 u25 25) u89 89),Z2188,Z2188⟩,(R u55 Z3222 55)⟩,⟨⟨Z591,Z5550,Z591,Z591⟩,⟨(R u96 Z1601 96),Z6572,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z7491,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3505⟩,⟨⟨(R Z775 u75 75),Z5801,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1850,(R Z6941 u54 54),Z1850,Z1850⟩,⟨Z2628,(R (R Z7695 u25 25) u89 89),Z2628,Z2628⟩,Z3764⟩⟩,⟨⟨⟨Z184,Z4971,Z184,Z184⟩,⟨(R u55 Z1167 55),Z6136,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2047 48),(R (R Z7113 u54 54) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3032⟩,⟨⟨Z374,Z5298,Z374,Z374⟩,⟨(R u96 Z1450 96),(R Z6404 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2232,(R Z7324 u75 75),Z2232,Z2232⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z634,Z5586,Z634,Z634⟩,⟨(R u96 Z1648 96),Z6664,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z7522,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3579⟩,⟨⟨Z920,Z5870,Z920,Z920⟩,⟨(R Z1892 u33 33),Z7038,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2679 u115 115),(R (R (R Z7713 u25 25) u54 54) u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3824⟩⟩,⟨⟨⟨Z247,Z5091,Z247,Z247⟩,⟨(R u96 Z1232 96),(R (R Z6189 u25 25) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u9 Z2096 9),Z7142,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3103⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5374,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R Z1515 u89 89),(R Z6470 u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),(R (R (R Z7350 u25 25) u75 75) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3359⟩,⟨⟨Z680,Z5658,Z680,Z680⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6743 u54 54),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z7586 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3641⟩,⟨⟨Z990,(R Z5982 u85 85),Z990,Z990⟩,⟨(R Z1948 u54 54),(R (R (R Z7057 u25 25) u75 75) u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u55 Z2791 55),(R Z7811 u54 54),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3858⟩⟩,⟨⟨⟨Z289,Z5185,Z289,Z289⟩,⟨Z1353,(R (R (R Z6252 u25 25) u75 75) u89 89),Z1353,Z1353⟩,⟨Z2162,(R Z7164 u54 54),Z2162,Z2162⟩,(R Z3154 u121 121)⟩,⟨⟨(R Z508 u73 73),Z5455,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1549 96),(R (R (R Z6516 u25 25) u54 54) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,(R (R (R Z7423 u25 25) u85 85) u89 89),Z2330,Z2330⟩,Z3452⟩,⟨⟨Z736,Z5746,Z736,Z736⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z6837 u25 25) u89 89),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2484 112),(R (R (R Z7641 u25 25) u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3703⟩,⟨⟨Z1036,(R Z6040 u75 75),Z1036,Z1036⟩,⟨Z1972,Z7075,Z1972,Z1972⟩,(R u49 Z2898 49),Z3881⟩⟩⟩,⟨⟨⟨⟨Z158,Z4867,Z158,Z158⟩,⟨Z1141,Z6112,Z1141,Z1141⟩,⟨Z2018,Z7099,Z2018,Z2018⟩,Z2984⟩,⟨⟨Z336,Z5253,Z336,Z336⟩,⟨(R u32 Z1419 32),Z6340,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,(R (R Z7245 u25 25) u89 89),Z2204,Z2204⟩,Z3234⟩,⟨⟨(R Z614 u75 75),Z5563,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1605 96),Z6592,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),(R Z7504 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3517⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5832,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1854,(R (R Z6982 u25 25) u89 89),Z1854,Z1854⟩,⟨Z2648,(R (R Z7699 u25 25) u89 89),Z2648,Z2648⟩,Z3771⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5020,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z1196 u85 85) u119 119),Z6146,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2061 112),(R (R Z7119 u25 25) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z379,Z5306,Z379,Z379⟩,⟨(R u96 Z1457 96),Z6416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2240 u75 75),(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3322⟩,⟨⟨Z653,Z5603,Z653,Z653⟩,⟨(R u96 Z1652 96),(R Z6684 u54 54),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7567 u25 25) u85 85) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3595⟩,⟨⟨Z936,(R Z5934 u54 54),Z936,Z936⟩,⟨Z1899,(R (R Z7042 u25 25) u89 89),Z1899,Z1899⟩,⟨(R u49 Z2698 49),(R (R (R Z7718 u25 25) u54 54) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3829⟩⟩,⟨⟨⟨Z267,Z5122,Z267,Z267⟩,⟨(R u96 Z1241 96),Z6206,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,Z7146,Z2110,Z2110⟩,Z3108⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5381,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1520 32),(R Z6492 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),(R Z7354 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3384⟩,⟨⟨Z702,Z5692,Z702,Z702⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z6768 u25 25) u75 75) u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),Z7597,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3649⟩,⟨⟨Z999,Z5994,Z999,Z999⟩,⟨Z1954,(R Z7061 u75 75),Z1954,Z1954⟩,(R u55 Z2801 55),Z3863⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5196,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1357 u89 89),(R Z6266 u75 75),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2167,(R Z7173 u75 75),Z2167,Z2167⟩,(R Z3180 u54 54)⟩,⟨⟨(R u9 Z515 9),Z5505,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1559 96),(R (R Z6530 u25 25) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,(R (R Z7435 u25 25) u89 89),Z2335,Z2335⟩,Z3458⟩,⟨⟨Z740,Z5760,Z740,Z740⟩,⟨Z1819,(R (R Z6890 u25 25) u89 89),Z1819,Z1819⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z7655 u54 54) u85 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3713⟩,⟨⟨Z1040,(R (R Z6058 u25 25) u89 89),Z1040,Z1040⟩,⟨Z1976,Z7080,Z1976,Z1976⟩,(R u49 Z2910 49),Z4769⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4912,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1145 u85 85),(R Z6122 u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2026 u119 119),Z7104,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u114 Z2992 114)⟩,⟨⟨Z347,Z5267,Z347,Z347⟩,⟨(R u32 Z1426 32),Z6352,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,(R (R (R Z7296 u25 25) u75 75) u89 89),Z2209,Z2209⟩,(R Z3262 u119 119)⟩,⟨⟨(R u9 Z619 9),Z5569,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1629 32),(R Z6612 u54 54),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),(R (R Z7513 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3525⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5837,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1865,(R (R Z6986 u25 25) u89 89),Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7704 u25 25) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3794⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5055,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z6150 u54 54),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2070 112),(R (R (R Z7123 u25 25) u54 54) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3054⟩,⟨⟨Z391,Z5331,Z391,Z391⟩,⟨Z1481,Z6444,Z1481,Z1481⟩,⟨(R u48 Z2254 48),(R (R (R Z7338 u54 54) u75 75) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3333⟩,⟨⟨(R Z667 u73 73),Z5624,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1656 96),Z6731,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),(R (R Z7573 u54 54) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3617⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5958,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1919 u97 97),Z7047,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2774,(R (R (R Z7724 u25 25) u54 54) u89 89),Z2774,Z2774⟩,Z3839⟩⟩,⟨⟨⟨Z275,Z5147,Z275,Z275⟩,⟨Z1322,Z6226,Z1322,Z1322⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7151,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3118⟩,⟨⟨Z471,Z5399,Z471,Z471⟩,⟨(R u32 Z1531 32),(R (R Z6502 u25 25) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,(R Z7371 u75 75),Z2313,Z2313⟩,Z3393⟩,⟨⟨Z714,Z5707,Z714,Z714⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z6818 u25 25) u85 85) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z7616,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3661⟩,⟨⟨Z1019,Z6006,Z1019,Z1019⟩,⟨Z1958,(R Z7066 u75 75),Z1958,Z1958⟩,(R u55 (R Z2810 u51 51) 55),Z3873⟩⟩,⟨⟨⟨Z308,Z5213,Z308,Z308⟩,⟨Z1379,Z6294,Z1379,Z1379⟩,⟨Z2171,(R (R Z7204 u25 25) u89 89),Z2171,Z2171⟩,Z3189⟩,⟨⟨Z522,Z5524,Z522,Z522⟩,⟨(R u32 Z1576 32),Z6540,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2339,(R (R (R Z7439 u25 25) u54 54) u89 89),Z2339,Z2339⟩,Z3489⟩,⟨⟨Z748,Z5768,Z748,Z748⟩,⟨Z1828,(R Z6917 u75 75),Z1828,Z1828⟩,⟨(R u114 (R u113 Z2552 113) 114),(R Z7675 u85 85),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,Z3741⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6066,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1990,Z7086,Z1990,Z1990⟩,Z2949,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z4818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R Z6084 u54 54),Z1101,Z1101⟩,⟨(R u55 Z1996 55),Z7092,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z2959⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5227,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1407 u75 75) u89 89),Z6312,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2182,(R Z7235 u85 85),Z2182,Z2182⟩,Z3208⟩,⟨⟨Z567,Z5543,Z567,Z567⟩,⟨(R u32 Z1582 32),Z6560,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,(R Z7482 u54 54),Z2344,Z2344⟩,Z3500⟩,⟨⟨(R Z772 u75 75),Z5785,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1846,(R Z6924 u75 75),Z1846,Z1846⟩,⟨(R u114 (R u113 Z2557 113) 114),(R (R Z7691 u25 25) u89 89),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,Z3761⟩⟩,⟨⟨⟨Z175,Z4942,Z175,Z175⟩,⟨Z1160,Z6130,Z1160,Z1160⟩,⟨(R u48 Z2039 48),(R Z7110 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3023 u51 51)⟩,⟨⟨Z352,Z5284,Z352,Z352⟩,⟨(R u96 Z1444 96),Z6368,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,(R (R (R Z7321 u25 25) u75 75) u89 89),Z2226,Z2226⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z628,Z5583,Z628,Z628⟩,⟨(R u96 Z1645 96),Z6648,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R (R Z7519 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3564⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5865,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1870,(R Z7004 u54 54),Z1870,Z1870⟩,⟨Z2672,(R (R Z7710 u25 25) u89 89),Z2672,Z2672⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5068,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z6166,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z7138,Z2083,Z2083⟩,Z3080⟩,⟨⟨Z404,Z5357,Z404,Z404⟩,⟨Z1508,(R Z6460 u85 85),Z1508,Z1508⟩,⟨(R u112 Z2269 112),(R (R (R Z7346 u25 25) u75 75) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3351⟩,⟨⟨Z677,Z5640,Z677,Z677⟩,⟨(R (R Z1733 u33 33) u50 50),Z6739,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R (R Z7582 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3633⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5972,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1925,(R Z7054 u75 75),Z1925,Z1925⟩,⟨Z2780,(R (R Z7732 u25 25) u89 89),Z2780,Z2780⟩,Z3852⟩⟩,⟨⟨⟨Z283,Z5164,Z283,Z283⟩,⟨Z1347,(R (R Z6248 u75 75) u85 85),Z1347,Z1347⟩,⟨Z2153,Z7160,Z2153,Z2153⟩,Z3147⟩,⟨⟨Z504,Z5427,Z504,Z504⟩,⟨(R u96 Z1546 96),(R (R Z6508 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,Z7417,Z2327,Z2327⟩,Z3433⟩,⟨⟨Z723,Z5743,Z723,Z723⟩,⟨Z1800,(R (R Z6833 u25 25) u89 89),Z1800,Z1800⟩,⟨(R u112 Z2481 112),(R (R (R Z7637 u25 25) u85 85) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3672⟩,⟨⟨Z1025,Z6024,Z1025,Z1025⟩,⟨Z1969,Z7072,Z1969,Z1969⟩,(R Z2891 u119 119),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,Z6102,Z1137,Z1137⟩,⟨Z2010,(R (R Z7096 u25 25) u89 89),Z2010,Z2010⟩,(R Z2968 u50 50)⟩,⟨⟨Z332,Z5239,Z332,Z332⟩,⟨(R (R Z1412 u75 75) u89 89),Z6328,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2189,(R (R Z7241 u25 25) u89 89),Z2189,Z2189⟩,Z3223⟩,⟨⟨Z605,Z5555,Z605,Z605⟩,⟨(R u96 Z1602 96),Z6578,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),Z7492,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3506⟩,⟨⟨Z777,Z5813,Z777,Z777⟩,⟨Z1851,(R (R Z6948 u25 25) u89 89),Z1851,Z1851⟩,⟨Z2645,(R (R Z7696 u25 25) u89 89),Z2645,Z2645⟩,Z3765⟩⟩,⟨⟨⟨Z185,Z4983,Z185,Z185⟩,⟨Z1180,Z6138,Z1180,Z1180⟩,⟨(R u48 Z2048 48),(R Z7115 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3035⟩,⟨⟨Z375,Z5303,Z375,Z375⟩,⟨(R u96 Z1451 96),(R (R Z6406 u25 25) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2236,(R Z7325 u75 75),Z2236,Z2236⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u9 Z637 9),Z5597,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1649 96),Z6668,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R Z7534 u54 54),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3589⟩,⟨⟨(R u114 Z924 114),Z5871,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7039,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z7715 u25 25) u89 89),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3825⟩⟩,⟨⟨⟨Z261,Z5107,Z261,Z261⟩,⟨(R u96 Z1235 96),(R (R Z6190 u25 25) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u9 Z2099 9),Z7143,(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3104⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5378,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R Z1516 u85 85),(R Z6472 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2279 112),(R (R (R Z7351 u25 25) u75 75) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3372⟩,⟨⟨Z694,Z5671,Z694,Z694⟩,⟨Z1749,Z6745,Z1749,Z1749⟩,⟨(R u48 Z2461 48),(R (R Z7587 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3642⟩,⟨⟨Z991,(R (R Z5986 u25 25) u89 89),Z991,Z991⟩,⟨(R Z1950 u54 54),(R Z7058 u75 75),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u55 Z2795 55),Z7815,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3859⟩⟩,⟨⟨⟨Z293,Z5186,Z293,Z293⟩,⟨(R Z1354 u89 89),(R Z6254 u75 75),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2164,(R Z7166 u54 54),Z2164,Z2164⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5459,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1556 96),(R (R Z6522 u25 25) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,(R (R Z7429 u54 54) u85 85),Z2332,Z2332⟩,Z3454⟩,⟨⟨Z737,Z5749,Z737,Z737⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z6838 u25 25) u89 89),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2485 112),(R (R (R Z7642 u25 25) u85 85) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3704⟩,⟨⟨Z1037,Z6050,Z1037,Z1037⟩,⟨Z1973,Z7076,Z1973,Z1973⟩,(R u49 Z2901 49),Z3886⟩⟩⟩,⟨⟨⟨⟨Z159,Z4875,Z159,Z159⟩,⟨(R Z1142 u85 85),Z6114,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2021,Z7100,Z2021,Z2021⟩,Z2985⟩,⟨⟨Z343,Z5257,Z343,Z343⟩,⟨(R u32 Z1420 32),Z6344,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,(R (R Z7246 u25 25) u89 89),Z2205,Z2205⟩,(R Z3258 u119 119)⟩,⟨⟨(R Z616 u75 75),Z5564,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1606 96),Z6600,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),(R (R Z7507 u54 54) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3519⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5833,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1857,(R (R Z6983 u25 25) u89 89),Z1857,Z1857⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7700 u25 25) u54 54) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3773⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5022,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1197 u85 85) u119 119),Z6147,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2064 112),(R (R Z7120 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3048 u121 121)⟩,⟨⟨Z380,Z5309,Z380,Z380⟩,⟨(R u96 Z1458 96),Z6418,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R (R Z7333 u75 75) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3326⟩,⟨⟨Z654,Z5611,Z654,Z654⟩,⟨(R u96 Z1653 96),Z6710,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),(R Z7568 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3613⟩,⟨⟨Z941,Z5942,Z941,Z941⟩,⟨Z1901,Z7044,Z1901,Z1901⟩,⟨(R u49 Z2699 49),(R (R Z7720 u25 25) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5137,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z6210,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7147 u54 54),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3109⟩,⟨⟨Z459,Z5389,Z459,Z459⟩,⟨(R u32 Z1521 32),(R (R Z6494 u25 25) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R Z7356 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3385⟩,⟨⟨Z703,Z5697,Z703,Z703⟩,⟨Z1765,(R (R Z6782 u25 25) u89 89),Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z7598,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3651⟩,⟨⟨Z1005,Z5996,Z1005,Z1005⟩,⟨Z1955,(R Z7062 u75 75),Z1955,Z1955⟩,(R u55 Z2802 55),Z3866⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5202,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1358 u89 89),(R Z6272 u75 75),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2168,(R (R (R Z7177 u25 25) u75 75) u89 89),Z2168,Z2168⟩,Z3181⟩,⟨⟨(R u9 Z516 9),Z5507,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1573 32),(R (R Z6532 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2336,(R (R Z7436 u25 25) u89 89),Z2336,Z2336⟩,Z3460⟩,⟨⟨Z741,Z5764,Z741,Z741⟩,⟨Z1820,Z6892,Z1820,Z1820⟩,⟨(R u114 (R u113 Z2549 113) 114),(R Z7659 u85 85),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,Z3715⟩,⟨⟨Z1041,(R (R Z6059 u25 25) u89 89),Z1041,Z1041⟩,⟨Z1977,Z7082,Z1977,Z1977⟩,(R Z2916 u25 25),Z4774⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4916,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1146 u85 85),(R Z6124 u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2027 u119 119),Z7105,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z2995 u121 121)⟩,⟨⟨Z348,Z5269,Z348,Z348⟩,⟨(R u32 Z1430 32),(R Z6356 u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2215,(R (R (R Z7309 u25 25) u75 75) u89 89),Z2215,Z2215⟩,Z3264⟩,⟨⟨Z621,Z5570,Z621,Z621⟩,⟨(R u32 Z1633 32),Z6620,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),(R (R Z7514 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3528⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5847,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1866,(R (R (R Z6987 u25 25) u54 54) u89 89),Z1866,Z1866⟩,⟨(R u114 Z2666 114),(R (R Z7705 u25 25) u89 89),(R u114 Z2666 114),(R u114 Z2666 114)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5058,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1209 32),(R Z6151 u54 54),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),(R (R Z7125 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3055⟩,⟨⟨Z392,Z5332,Z392,Z392⟩,⟨Z1482,Z6448,Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R (R Z7340 u75 75) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3335⟩,⟨⟨(R Z669 u73 73),Z5625,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1657 96),(R Z6732 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),(R (R Z7578 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3618⟩,⟨⟨Z967,Z5960,Z967,Z967⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7048 u54 54),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2775,(R (R (R Z7725 u25 25) u54 54) u89 89),Z2775,Z2775⟩,Z3842⟩⟩,⟨⟨⟨Z276,Z5149,Z276,Z276⟩,⟨Z1325,(R Z6236 u75 75),Z1325,Z1325⟩,⟨Z2136,Z7152,Z2136,Z2136⟩,Z3121⟩,⟨⟨Z472,Z5413,Z472,Z472⟩,⟨(R u32 Z1532 32),(R (R Z6503 u25 25) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,(R (R Z7400 u25 25) u89 89),Z2315,Z2315⟩,Z3394⟩,⟨⟨Z715,Z5712,Z715,Z715⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6829 u25 25) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R (R (R Z7633 u25 25) u85 85) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3663⟩,⟨⟨Z1021,Z6008,Z1021,Z1021⟩,⟨Z1959,Z7068,Z1959,Z1959⟩,(R u55 (R Z2813 u51 51) 55),Z3874⟩⟩,⟨⟨⟨Z309,Z5217,Z309,Z309⟩,⟨Z1380,(R Z6302 u85 85),Z1380,Z1380⟩,⟨Z2172,Z7206,Z2172,Z2172⟩,Z3190⟩,⟨⟨(R u9 Z524 9),Z5526,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1577 32),Z6544,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2340,(R (R Z7441 u25 25) u89 89),Z2340,Z2340⟩,Z3491⟩,⟨⟨Z749,Z5770,Z749,Z749⟩,⟨Z1834,(R Z6919 u75 75),Z1834,Z1834⟩,⟨(R u114 (R u113 Z2553 113) 114),(R (R Z7681 u54 54) u85 85),(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,Z3756⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6068,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u55 Z1991 55),Z7087,(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z2950,Z4799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27180 ok27180)
