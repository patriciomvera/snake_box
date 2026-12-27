import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s28786 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 8043492070646436053020) (lf 1204357) (lf 1204357)) (node (lf 11879686313) (lf 141297580097562) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 7748299120674179547148) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393817) (lf 7453367401470543560740) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7674638256168252850312) (lf 7822338308443889827870) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 141298250432548) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 909811796654243866) (lf 67626072629275) (lf 67626072629275)) (node (lf 3416479) (lf 1125993373519216682) (lf 3416479) (lf 3416479))) (node (node (lf 120409073885339) (lf 9372026952319524274228) (lf 120409073885339) (lf 120409073885339)) (node (lf 178125984563269) (lf 111063963279434) (lf 178125984563269) (lf 178125984563269)) (node (lf 729169) (lf 1126030758256787566) (lf 729169) (lf 729169)) (node (lf 3293509) (lf 9224444004624952574026) (lf 3293509) (lf 3293509))) (node (node (lf 10920940896786848227364) (lf 9298239993616737894484) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027432077) (lf 108861584375828) (lf 14027432077) (lf 14027432077)) (node (lf 138554573095084) (lf 9076536759274302636058) (lf 138554573095084) (lf 138554573095084)) (lf 3539325))) (node (node (node (lf 110510650499205) (lf 8043600157037493141532) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716973625493) (lf 10805690484) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 765688910251900940) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523833435) (lf 9076707901557701165092) (lf 8523833435) (lf 8523833435))) (node (node (lf 117108257235091) (lf 9297996775047603634216) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980091037) (lf 93469293297706) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 93468018229290) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408153) (lf 1107996566926999602) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736230924) (lf 9298140897932261146678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117661167575234) (lf 945866983227408458) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777825) (lf 8781388850795878055956) (lf 1777825) (lf 1777825)) (lf 3342675)) (node (node (lf 102816082665643) (lf 10805641345) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717199) (lf 1125990075923906596) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654084813006) (lf 1071941381091901466) (lf 139654084813006) (lf 139654084813006)) (lf 7526956208386795044880))) (node (node (node (lf 1207006484530167821) (lf 8043744272225569259548) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825541145) (lf 1157536164841340948) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101266) (lf 1044943974597197836) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144052310303523002) (lf 1125993373518676010) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 7822230220957885309060) (lf 9372026947921477763116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226783) (lf 1157560355573907498) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 9530409010) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 8781596042767016542276) (lf 3195173) (lf 3195173))) (node (node (lf 855771900802187406) (lf 9150566947541339553850) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128107132035269) (lf 1126015366369067090) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 81371645493268) (lf 62129453998121) (lf 62129453998121)) (lf 3342697)) (node (node (lf 12684992683) (lf 13288874120) (lf 12684992683) (lf 12684992683)) (node (lf 7583965201) (lf 111063963074634) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 8781559990880253329434) (lf 68727597867061) (lf 68727597867061)) (lf 6346382606463792283672))) (node (node (node (lf 113811198713999) (lf 7822230222052832739358) (lf 113811198713999) (lf 113811198713999)) (node (lf 67623924949019) (lf 882794047985975322) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 765693310043242516) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824383) (lf 7748542331546732412970) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 972865490711117960) (lf 7822338320538517733428) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1548449) (lf 17247928370) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 137452242190458) (lf 8523603999) (lf 8523603999)) (node (lf 3309875) (lf 127556637327464) (lf 3309875) (lf 3309875))) (node (node (lf 160532187643941) (lf 9372062992111659581512) (lf 160532187643941) (lf 160532187643941)) (node (lf 119860459299010) (lf 1107962483274858508) (lf 119860459299010) (lf 119860459299010)) (node (lf 909387) (lf 9224281845351552991252) (lf 909387) (lf 909387)) (lf 3309943)) (node (node (lf 131403384971407) (lf 725164211797442572) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953392339) (lf 1108016359344619630) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775538391) (lf 7231889378995314442276) (lf 136905775538391) (lf 136905775538391)) (lf 7896026202248525037592)))) (node (node (node (node (lf 9463472261) (lf 9371657643955939688476) (lf 9463472261) (lf 9463472261)) (node (lf 16174686377) (lf 141298653839402) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400518164) (lf 6272631652368769122316) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315186392) (lf 9224254832549881741348) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161240211) (lf 9150566932148176764958) (lf 14161240211) (lf 14161240211)) (node (lf 4094009373) (lf 141300533067812) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439131) (lf 1125984578768420890) (lf 121510733439131) (lf 121510733439131)) (node (lf 3547567) (lf 1071964470836232242) (lf 3547567) (lf 3547567))) (node (node (lf 837756402579759250) (lf 7896044233139708969014) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125907840344261) (lf 141301338652754) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 6051225691885624573972) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457353) (lf 1071972167820623954) (lf 3457353) (lf 3457353))) (node (node (lf 15637749925) (lf 9372081013107238862932) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 738675010411200538) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 891806195042828314) (lf 1957999) (lf 1957999)) (lf 878288799225069596))) (node (node (node (lf 110512261177481) (lf 7600896313666168111132) (lf 110512261177481) (lf 110512261177481)) (node (lf 103366442524820) (lf 137449759162490) (lf 103366442524820) (lf 103366442524820)) (node (lf 7986683991) (lf 945832893065084940) (lf 7986683991) (lf 7986683991)) (node (lf 140204713140467) (lf 9224317882944665042980) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 99516339658901) (lf 9150539916047970631720) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341883) (lf 108863060975658) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 945849389766295594) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522841) (lf 1126030756914511922) (lf 3522841) (lf 3522841))) (node (node (lf 103914386137229) (lf 9372080996614564446262) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333745221) (lf 1157555959674814538) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990885) (lf 7231889370199221420052) (lf 1990885) (lf 1990885)) (lf 3162463)) (node (node (lf 12483657899) (lf 10805583988) (lf 12483657899) (lf 12483657899)) (node (lf 131406606491791) (lf 909820592344612906) (lf 131406606491791) (lf 131406606491791)) (node (lf 139654017433774) (lf 891820488694202394) (lf 139654017433774) (lf 139654017433774)) (lf 6346391609265000529936))) (node (node (node (lf 95118293082253) (lf 9371927859933582409756) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639145) (lf 1071945231933227028) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 7748542315054057996300) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227422780) (lf 8560172049193664806954) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 450585) (lf 9150539919346505515054) (lf 450585) (lf 450585)) (node (lf 516145) (lf 141300398063666) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 945863683417456708) (lf 14832804045) (lf 14832804045)) (node (lf 3424553) (lf 1071964471239229508) (lf 3424553) (lf 3424553))) (node (node (lf 999903581619609742) (lf 9298239979323086733370) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8560262142083443769540) (lf 1157562558757945448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 8781532965983954173972) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3457393)) (node (node (lf 12684992677) (lf 115459526557778) (lf 12684992677) (lf 12684992677)) (node (lf 14027448465) (lf 135253218885750) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 8781596019677272358938) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 7895909108658213191704))) (node (node (node (lf 113261375783055) (lf 8043600158137004769310) (lf 113261375783055) (lf 113261375783055)) (node (lf 138001394393259) (lf 945844442769276954) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 909808498119360532) (lf 14564270233) (lf 14564270233)) (node (lf 2105473) (lf 9076707904856236048426) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 9150512901047276126260) (lf 1269787) (lf 1269787)) (node (lf 2105529) (lf 141300533329988) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 111060204814410) (lf 14967070879) (lf 14967070879)) (node (lf 3506491) (lf 1126030762014883950) (lf 3506491) (lf 3506491))) (node (node (lf 125906229502117) (lf 9372026965513663807564) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 93468018933802) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 1071938082960162836) (lf 614443) (lf 614443)) (lf 3449251)) (node (node (lf 8781505959783715651726) (lf 108862456823820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 133604958691475) (lf 738668413609869324) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905775308983) (lf 8560054952304818077732) (lf 136905775308983) (lf 136905775308983)) (lf 9372080980121890029592)))) (node (node (node (node (lf 10000375941) (lf 6862963500321660567580) (lf 10000375941) (lf 10000375941)) (node (lf 168229171789875) (lf 13288874126) (lf 168229171789875) (lf 168229171789875)) (node (lf 121510330785941) (lf 8560027917512914272268) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058409375531192) (lf 1071965573972082724) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 46731190542357) (lf 9372080983420424912926) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 1157540563961659428) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 108862658166820) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440913) (lf 130855172161586) (lf 3440913) (lf 3440913))) (node (node (lf 981886983952621714) (lf 9371846809433940754486) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8412670172896167502018) (lf 13288874100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105567) (lf 8781343814799604269076) (lf 2105567) (lf 2105567)) (node (lf 3457357) (lf 9224480053213180903534) (lf 3457357) (lf 3457357))) (node (node (lf 15637881001) (lf 9372026973210245202010) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300559) (lf 945840593270620186) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 8781415875692177211418) (lf 69826572574799) (lf 69826572574799)) (lf 954870335466537012))) (node (node (node (lf 900812294115631236) (lf 8855274910680699322396) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1499191) (lf 1157515274120101908) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1107962482066341900) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067229371) (lf 9076870031144286797860) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 117108525670533) (lf 9372026945722454507560) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341855) (lf 945849391041364010) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 1107978976351928362) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 1071965576119566404) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939732) (lf 9298059835337991585850) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114912455614661) (lf 1157562556744679498) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 8560054943508725055508) (lf 15638241477) (lf 15638241477)) (lf 3408225)) (node (node (lf 11068316686594672508940) (lf 17248141448) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8781650092566125265038) (lf 93467616116778) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194345) (lf 945864783734390810) (lf 16175194345) (lf 16175194345)) (lf 7822230214356251344912))) (node (node (node (lf 112711552835717) (lf 8043537107742221467678) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622837) (lf 1157560354097512468) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 8781596011980690964492) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606779068) (lf 9224254835848416624682) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 712735) (lf 7822239241346715402292) (lf 712735) (lf 712735)) (node (lf 96718788214909369626001440) (lf 111061479538738) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 1107993270003089476) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 1044946177512767562) (lf 3326251) (lf 3326251))) (node (node (lf 270361) (lf 9372080998813587701818) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 137449758998644) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 1071965572898340884) (lf 132506789159081) (lf 132506789159081)) (lf 3178869)) (node (node (lf 1433647) (lf 141303217193070) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 111059802161226) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 9224416956638909235226) (lf 69827109511223) (lf 69827109511223)) (lf 6862900447727854010392))) (node (node (node (lf 1225005489071464460) (lf 7822257243650597011486) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 138001528610971) (lf 1071945232335880218) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278171) (lf 81373390864404) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056881) (lf 945849388021465130) (lf 1056881) (lf 1056881))) (node (node (lf 50031738740763) (lf 8855392017465150701620) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 1157540566109143108) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 1071972169565454418) (lf 17114587343) (lf 17114587343)) (node (lf 3440961) (lf 945866980207509578) (lf 3440961) (lf 3440961))) (node (node (lf 1026919682631049348) (lf 9371909873022863589454) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14027432139) (lf 111060204978250) (lf 14027432139) (lf 14027432139)) (node (lf 16980517069) (lf 6272631660065350516762) (lf 16980517069) (lf 16980517069)) (lf 3187075)) (node (node (lf 3288702993) (lf 1157555955514064908) (lf 3288702993) (lf 3288702993)) (node (lf 133605361344659) (lf 108861181755404) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204310192311) (lf 9224137738959569895460) (lf 140204310192311) (lf 140204310192311)) (lf 6641539521041959993372)))) (node (node (node (node (lf 13221666949) (lf 6862999529118679597084) (lf 13221666949) (lf 13221666949)) (node (lf 64324987412517) (lf 141301338194002) (lf 64324987412517) (lf 64324987412517)) (node (lf 990910679573217476) (lf 891806194103304204) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827377979451) (lf 7748542328248197529636) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1243039680132481045) (lf 7379535391378320605224) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685058205) (lf 141298250973220) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356763) (lf 1071946880798015524) (lf 138003676356763) (lf 138003676356763)) (node (lf 3178773) (lf 945866977925742642) (lf 3178773) (lf 3178773))) (node (node (lf 33537051025421) (lf 9371900852629469298742) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412670172895966150788) (lf 137452242026529) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105565) (lf 891802896105242644) (lf 2105565) (lf 2105565)) (lf 3195219)) (node (node (lf 1400875) (lf 9298276037806919712880) (lf 1400875) (lf 1400875)) (node (lf 122609439695047) (lf 108862658117668) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735759) (lf 108861986324506) (lf 140203907735759) (lf 140203907735759)) (lf 1144046259834699888))) (node (node (node (lf 24740957921293) (lf 7822338307344378200092) (lf 24740957921293) (lf 24740957921293)) (node (lf 135252682408119) (lf 141297176690708) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804116164807) (lf 8560172032700990390284) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663513306) (lf 909820588183666730) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 7822122132367603810436) (lf 7822230229749414133804) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 17114325179) (lf 1157555957527330858) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 111060204470322) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 8781560013969997512772) (lf 3359007) (lf 3359007))) (node (node (lf 6375596059) (lf 8043735281518988918842) (lf 6375596059) (lf 6375596059)) (node (lf 114912455614601) (lf 115459526393938) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 9224137730163476873236) (lf 15369543845) (lf 15369543845)) (lf 3539297)) (node (node (lf 11879686315) (lf 141298653790250) (lf 11879686315) (lf 11879686315)) (node (lf 7583965261) (lf 9127755826) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 1107994370320023578) (lf 16846348531) (lf 16846348531)) (lf 9150503874056812068880))) (node (node (node (lf 918828891648401540) (lf 6862972508620426952734) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638576050203) (lf 765700457674129434) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 1071933684913651724) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 1071965574374735914) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10330573028833030774804) (lf 7896044232040197341236) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1564833) (lf 141301337702450) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 127556637540456) (lf 8523604059) (lf 8523604059)) (node (lf 3162419) (lf 1126010970805583946) (lf 3162419) (lf 3162419))) (node (node (lf 1319065) (lf 9371927884122838220872) (lf 1319065) (lf 1319065)) (node (lf 1486237360290627659) (lf 76974941159436) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1080992018976014504) (lf 7748542319452104507412) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3162487)) (node (node (lf 16040468655) (lf 137449759113338) (lf 16040468655) (lf 16040468655)) (node (lf 1522266157846528083) (lf 1108000966181830738) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537923153974) (lf 1107970178648277018) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 6715425574329711493144))) (node (node (node (lf 79724190736521) (lf 9150422816960100646942) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126004373065261210) (lf 1107974029354909722) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195803) (lf 765696608578125850) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105585) (lf 1044928579823796266) (lf 2105585) (lf 2105585))) (node (node (lf 1270064576834289691) (lf 9150566944242804670516) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1728707) (lf 141300398456900) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 1071984264193359976) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 1044946172009840714) (lf 3547567) (lf 3547567))) (node (node (lf 1491118) (lf 9150548947436481200212) (lf 1491118) (lf 1491118)) (node (lf 112713566560397) (lf 135249460789366) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980418733) (lf 7748371185964799000602) (lf 16980418733) (lf 16980418733)) (lf 3416479)) (node (node (lf 11879702701) (lf 1125988426924900364) (lf 11879702701) (lf 11879702701)) (node (lf 8929206032956583854226) (lf 78074721763340) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1144050661371592886) (lf 945846087204618276) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7526983236581629083676))))) (node (node (node (node (node (lf 1597573) (lf 8855148809891132719132) (lf 1597573) (lf 1597573)) (node (lf 11879686289) (lf 90170759168036) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158293) (lf 9076464693983683182604) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 7748515306650433257508) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674638256168252833928) (lf 8043699237328807100446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 882795697723179044) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 945840593673273370) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 9224480015829785559082) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 9298276004821570879540) (lf 102815008776339) (lf 102815008776339)) (node (lf 178126521434181) (lf 111063963017290) (lf 178126521434181) (lf 178126521434181)) (node (lf 1056857) (lf 135249460641908) (lf 1056857) (lf 1056857)) (node (lf 3342661) (lf 1107996566927343690) (lf 3342661) (lf 3342661))) (node (node (lf 11879653541) (lf 9372026969911710318676) (lf 11879653541) (lf 11879653541)) (node (lf 14832738501) (lf 909808497716707348) (lf 14832738501) (lf 14832738501)) (node (lf 131956697825452) (lf 9224110711864247484442) (lf 131956697825452) (lf 131956697825452)) (lf 3359103))) (node (node (node (lf 110512261111941) (lf 9371765730346996776988) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915996881045) (lf 17248141428) (lf 103915996881045) (lf 103915996881045)) (node (lf 990910679573102740) (lf 882782497342373900) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8523833403) (lf 9224281854147646013476) (lf 8523833403) (lf 8523833403))) (node (node (lf 99516339626131) (lf 9371783751342576058408) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228341815) (lf 141298653085738) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 882798994982993962) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 1126010965704917042) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 9371927874227233570870) (lf 86322065875085) (lf 86322065875085)) (node (lf 117661570228418) (lf 1157540566511796298) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105553) (lf 738671710534139924) (lf 2105553) (lf 2105553)) (lf 3391829)) (node (node (lf 102266259734699) (lf 88520082333708) (lf 102266259734699) (lf 102266259734699)) (node (lf 131406606491847) (lf 93467615576106) (lf 131406606491847) (lf 131406606491847)) (node (lf 139654084812974) (lf 84670180376602) (lf 139654084812974) (lf 139654084812974)) (lf 5829873768000938803216))) (node (node (node (lf 86321394720901) (lf 8855419025868775440412) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639529) (lf 945844442366623764) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068102) (lf 1071965572361469964) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 891820489767944234) (lf 2072701) (lf 2072701))) (node (node (lf 253977) (lf 9372080991117006307372) (lf 253977) (lf 253977)) (node (lf 17114325167) (lf 1125993376136511530) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 137448483930162) (lf 14832853197) (lf 14832853197)) (node (lf 3260709) (lf 945863681672626244) (lf 3260709) (lf 3260709))) (node (node (lf 999887088878043278) (lf 9298140900131284402234) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 128107668906181) (lf 1157562557281550418) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 1107966880112853012) (lf 66527500509225) (lf 66527500509225)) (lf 3285391)) (node (node (lf 11611234445) (lf 17248600200) (lf 11611234445) (lf 11611234445)) (node (lf 14027448525) (lf 127556637491304) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 909811794909413402) (lf 66528305913909) (lf 66528305913909)) (lf 6862891440528599253016))) (node (node (node (lf 113811198828687) (lf 7896017198347805163550) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924883483) (lf 108862456938522) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885013) (lf 81373390323732) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 8560199070791429079082) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878685320454292) (lf 9371864822732938641460) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 2105533) (lf 137449758998578) (lf 2105533) (lf 2105533)) (node (lf 105785658223678075989245982) (lf 945866981952340042) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326259) (lf 1108013064970485864) (lf 3326259) (lf 3326259))) (node (node (lf 160532187676709) (lf 9372081006510169096264) (lf 160532187676709) (lf 160532187676709)) (node (lf 119860593516738) (lf 81373391028244) (lf 119860593516738) (lf 119860593516738)) (node (lf 909355) (lf 8781596016378737475604) (lf 909355) (lf 909355)) (lf 3342711)) (node (node (lf 12819226767) (lf 765700456734605324) (lf 12819226767) (lf 12819226767)) (node (lf 133605092925651) (lf 1126030757854134382) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775538359) (lf 891806195713916964) (lf 136905775538359) (lf 136905775538359)) (lf 9371765728147973521432)))) (node (node (node (node (lf 10000343173) (lf 6862945485923151052828) (lf 10000343173) (lf 10000343173)) (node (lf 16174686353) (lf 10805690418) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530437) (lf 738667308058443788) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315186360) (lf 909835987386449956) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 115459056894099) (lf 9298140884738121613342) (lf 115459056894099) (lf 115459056894099)) (node (lf 8389107757) (lf 909817295487451172) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 765702106136264740) (lf 138003542139083) (lf 138003542139083)) (node (lf 3244301) (lf 111063962566706) (lf 3244301) (lf 3244301))) (node (node (lf 981871590655615122) (lf 8043618185729653817398) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 112713432342661) (lf 141302815047784) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827037) (lf 6272586620770541846548) (lf 1827037) (lf 1827037)) (node (lf 3539273) (lf 9076870056433054236754) (lf 3539273) (lf 3539273))) (node (node (lf 11879653513) (lf 9372026971011221946454) (lf 11879653513) (lf 11879653513)) (node (lf 1695823) (lf 765696608175472666) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 7453250302382673575962) (lf 8523751535) (lf 8523751535)) (lf 981891931620196380))) (node (node (node (lf 110512261243017) (lf 7822257242551085383708) (lf 110512261243017) (lf 110512261243017)) (node (lf 101167217803412) (lf 141304022548602) (lf 101167217803412) (lf 101167217803412)) (node (lf 6376054867) (lf 1044912086343630860) (lf 6376054867) (lf 6376054867)) (node (lf 140204713140443) (lf 8781695104366632828964) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 117108525703317) (lf 9298140890235679752232) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228309023) (lf 141300533116970) (lf 4228309023) (lf 4228309023)) (node (lf 9224362949183415074970) (lf 1044928581568626730) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 909835989533933636) (lf 3244315) (lf 3244315))) (node (node (lf 121506572181645) (lf 8043681238323460374586) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101532535098593321028) (lf 111061479882826) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1876163) (lf 891806194640175124) (lf 1876163) (lf 1876163)) (lf 3211615)) (node (node (lf 12483674283) (lf 88520082391052) (lf 12483674283) (lf 12483674283)) (node (lf 8781650092566125297862) (lf 945849389363642410) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 7453367395972985421850) (lf 1974385) (lf 1974385)) (lf 6862900443329807499280))) (node (node (node (lf 112710479126669) (lf 9372026939125384740892) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639129) (lf 1157555956050935828) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 8560199054298754662412) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824769596) (lf 8781532978078582079530) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 712729) (lf 9298113871936450363438) (lf 712729) (lf 712729)) (node (lf 499769) (lf 13288874034) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 1044942875219787844) (lf 16980353237) (lf 16980353237)) (node (lf 3457321) (lf 9076870048736472842308) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 9372026955618059157562) (lf 1318945) (lf 1318945)) (node (lf 7969930299079227113608) (lf 141303217029230) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 909835986312708116) (lf 132506789388457) (lf 132506789388457)) (lf 3482023)) (node (node (lf 11611185293) (lf 141301338144850) (lf 11611185293) (lf 11611185293)) (node (lf 14027432137) (lf 137452242141306) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 945840591928442906) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 8043483061248158040088))) (node (node (node (lf 927837191354318991) (lf 7379535385880762466334) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001394393243) (lf 1157540563290570778) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 945837295138390036) (lf 16711884953) (lf 16711884953)) (node (lf 1056895) (lf 9224281857446180896810) (lf 1056895) (lf 1056895))) (node (node (lf 32437673631771) (lf 9371873829932193398836) (lf 32437673631771) (lf 32437673631771)) (node (lf 1450145) (lf 909834887673495620) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 1107996568537972810) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 135253218738292) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631073957) (lf 9372062994310682837068) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12249052440094493458444) (lf 9530572850) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517093) (lf 9076870022348193775636) (lf 16980517093) (lf 16980517093)) (lf 3473785)) (node (node (lf 3288719405) (lf 909815644810723340) (lf 3288719405) (lf 3288719405)) (node (lf 133605361377491) (lf 765690011374141452) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310421719) (lf 8781415881189735350308) (lf 140204310421719) (lf 140204310421719)) (lf 6198817663272125448220)))) (node (node (node (node (lf 11074117765) (lf 9297933718055750565916) (lf 11074117765) (lf 11074117765)) (node (lf 168229171806259) (lf 111061480095818) (lf 168229171806259) (lf 168229171806259)) (node (lf 117112149942421) (lf 8781388846397831544844) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 108862657953828) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 7379508369780556333096) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107357) (lf 1157552658589745188) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 909817294212382756) (lf 138003676356819) (lf 138003676356819)) (node (lf 3457297) (lf 13288505394) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 7896134305132256542774) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 17248600180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826977) (lf 9224065672569438814228) (lf 1826977) (lf 1826977)) (lf 3490125)) (node (node (lf 15637749897) (lf 9298276025712291807322) (lf 15637749897) (lf 15637749897)) (node (lf 131405666967751) (lf 765702105733611556) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 765696606833295386) (lf 62129856700463) (lf 62129856700463)) (lf 1144021519950659638))) (node (node (node (lf 900812294652502148) (lf 9150422815860589019164) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7986405427) (lf 765700457271476244) (lf 7986405427) (lf 7986405427)) (node (lf 135804250415315) (lf 1125976880844259340) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067032763) (lf 9224443983734231646244) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117110136348821) (lf 9298275998224501112872) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325111) (lf 1157540564364312618) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 1125993374861443114) (lf 8389369947) (lf 8389369947)) (node (lf 3440925) (lf 1126008771648110660) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615939724) (lf 9371846811632964010042) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119310502125765) (lf 1157552661676752978) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 8781415872393642328084) (lf 15638241445) (lf 15638241445)) (lf 3473761)) (node (node (lf 11068316686594672459788) (lf 141297177395220) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465225) (lf 1107978975949275178) (lf 5436465225) (lf 5436465225)) (node (lf 16175194321) (lf 1044943975536721946) (lf 16175194321) (lf 16175194321)) (lf 9371765723749927010320))) (node (node (node (lf 112711552966797) (lf 6862963501421172195358) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622825) (lf 1125988427461771284) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 9076743917160580661260) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 909835987789103146) (lf 2089087) (lf 2089087))) (node (node (lf 5838921759) (lf 7896026217641687826484) (lf 5838921759) (lf 5838921759)) (node (lf 1564861) (lf 111059332055090) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 1126007668512604228) (lf 16980353181) (lf 16980353181)) (node (lf 3391789) (lf 1071967775277039690) (lf 3391789) (lf 3391789))) (node (node (lf 270353) (lf 9371864833728054919240) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 141304022384756) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 108861584211988) (lf 136904835670185) (lf 136904835670185)) (lf 3277173)) (node (node (lf 11879702699) (lf 10805641332) (lf 11879702699) (lf 11879702699)) (node (lf 14027399313) (lf 1107996568135319626) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 1071941381495046170) (lf 66528440148023) (lf 66528440148023)) (lf 7822131139562495524888))) (node (node (node (lf 10035389090458612408332) (lf 7896044219945569435678) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001260044443) (lf 1157555956453589018) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626341195859) (lf 1107966881724022804) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105599) (lf 9076743933653255077930) (lf 2105599) (lf 2105599))) (node (node (lf 1270046982769180699) (lf 9150539922645040398388) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1614019) (lf 1157552660737228868) (lf 1614019) (lf 1614019)) (node (lf 14966972575) (lf 115458251325522) (lf 14966972575) (lf 14966972575)) (node (lf 3473729) (lf 9076743951245441122378) (lf 3473729) (lf 3473729))) (node (node (lf 12282355881) (lf 9372026966613175435342) (lf 12282355881) (lf 12282355881)) (node (lf 114912724082829) (lf 115458251489362) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517037) (lf 7231862351899992031258) (lf 16980517037) (lf 16980517037)) (lf 3219847)) (node (node (lf 3288670225) (lf 88520082227212) (lf 3288670225) (lf 3288670225)) (node (lf 8929206034056162730178) (lf 909805199450259468) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1144050661371822294) (lf 882795691481907236) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 6715326497336932417564)))) (node (node (node (node (lf 13221798021) (lf 7822230220953321111580) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412501) (lf 141302814589032) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 7748398199865981878284) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389615707) (lf 8560199067492894195748) (lf 8389615707) (lf 8389615707))) (node (node (lf 1243039680132513813) (lf 8043618178033072422952) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091061) (lf 1157560355171254308) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 90169483886628) (lf 138003407855819) (lf 138003407855819)) (node (lf 3277077) (lf 1044946171204288562) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069837) (lf 8043744286519220420662) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393167559) (lf 137452242346106) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810593) (lf 7453223277486374420500) (lf 1810593) (lf 1810593)) (lf 3227987)) (node (node (lf 3154485291) (lf 9372063014101892137072) (lf 3154485291) (lf 3154485291)) (node (lf 131405532717255) (lf 909817293809729572) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735727) (lf 909811792090644506) (lf 140203907735727) (lf 140203907735727)) (lf 1144052856904466556))) (node (node (node (lf 42333143965709) (lf 8043699236229295472668) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 882794047583322132) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 8781532961585907662860) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663513274) (lf 945849385739501610) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 7822230220957885309074) (lf 8043618180232095678508) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819292335) (lf 93469293838378) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 115458251046962) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 909834884653596740) (lf 3490079) (lf 3490079))) (node (node (lf 52231030431771) (lf 9150539925943575281722) (lf 52231030431771) (lf 52231030431771)) (node (lf 128107668906183) (lf 141301337981010) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 108861583671316) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 103915460059301) (lf 10805641266) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448785) (lf 909834885995774020) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 1126008768829538330) (lf 16577880275) (lf 16577880275)) (lf 9372026932528314974224))) (node (node (node (lf 918828892453732493) (lf 8043564129339985739806) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 67624193450011) (lf 1157518573057687578) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 9076870017950147264524) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186097745982) (lf 108863060607018) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101715094446217) (lf 8043618184630142189620) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105535) (lf 141302814277682) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 130855172423790) (lf 6376087583) (lf 6376087583)) (node (lf 3195187) (lf 1044950575559278674) (lf 3195187) (lf 3195187))) (node (node (lf 1319057) (lf 9298239987019668127816) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 108861047504908) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020815994978472) (lf 8781559987581718446100) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3211639)) (node (node (lf 12819226795) (lf 141304022499450) (lf 12819226795) (lf 12819226795)) (node (lf 185823237144659) (lf 1126015364691345490) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684412239320891446) (lf 1125984577426194458) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6862999526919656341528))) (node (node (node (lf 97316510998665) (lf 9297996769550045495326) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126003273486385306) (lf 1125988427864424474) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 67626072694859) (lf 84671925207066) (lf 67626072694859) (lf 67626072694859)) (node (lf 3187075) (lf 1071950177588068394) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 9298140896832749518900) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 1157560357318737988) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 127552879231080) (lf 778321) (lf 778321)) (node (lf 3178821) (lf 9076843030437243453514) (lf 3178821) (lf 3178821))) (node (node (lf 1384489) (lf 8855419056655101018196) (lf 1384489) (lf 1384489)) (node (lf 14832738507) (lf 137448484044922) (lf 14832738507) (lf 14832738507)) (node (lf 15369609389) (lf 8560027925209495666714) (lf 15369609389) (lf 15369609389)) (lf 3441021)) (node (node (lf 11879702697) (lf 1157562552583929868) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056095482002) (lf 6051198665889813790732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1144050111280234678) (lf 1071946878650040356) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 7600770212876601507868))))) (node (node (node (node (node (lf 1597587) (lf 9150296715071022415900) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 141298251186212) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 891797398010150924) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 8781532974780047196196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403094675) (lf 8043744273325080887326) (lf 10403094675) (lf 10403094675)) (node (lf 4094074909) (lf 1157532867380150308) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 1071941383239876634) (lf 121510733439179) (lf 121510733439179)) (node (lf 3482023) (lf 108864805044274) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820755) (lf 9372062981116543303732) (lf 120407194820755) (lf 120407194820755)) (node (lf 178126521466949) (lf 141300801781834) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056849) (lf 137448483930228) (lf 1056849) (lf 1056849)) (node (lf 3408201) (lf 1126010965705261130) (lf 3408201) (lf 3408201))) (node (node (lf 12416524453) (lf 9298276022413756923988) (lf 12416524453) (lf 12416524453)) (node (lf 13758931085) (lf 1071938084302340116) (lf 13758931085) (lf 13758931085)) (node (lf 138554572898476) (lf 765696602404110362) (lf 138554572898476) (lf 138554572898476)) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 7379535384781250838556) (lf 92919001391241) (lf 92919001391241)) (node (lf 846777897163456660) (lf 135250735906934) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 108861046800396) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 8781596025174830497828) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 117108525670547) (lf 9371846801737359360040) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341807) (lf 882798996258062378) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 108863060820010) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3473689) (lf 1071972167417741362) (lf 3473689) (lf 3473689))) (node (node (lf 103914386186389) (lf 9372026953419035902006) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 1044946175029739594) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 9076536755975767752724) (lf 1712289) (lf 1712289)) (lf 3424597)) (node (node (lf 102266259734699) (lf 17248141345) (lf 102266259734699) (lf 102266259734699)) (node (lf 122609439662223) (lf 882798994580340778) (lf 122609439662223) (lf 122609439662223)) (node (lf 131957436039342) (lf 1107970178647736346) (lf 131957436039342) (lf 131957436039342)) (lf 6862891436130552741904))) (node (node (node (lf 95117487743109) (lf 9150566931048665137180) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639513) (lf 1157540562887917588) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568621101254) (lf 108861047341068) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732084829) (lf 7453367404769078444074) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3691241497) (lf 7822230230848925761582) (lf 3691241497) (lf 3691241497)) (node (lf 516157) (lf 1157562554597195818) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 108864805650500) (lf 16980353243) (lf 16980353243)) (node (lf 3309861) (lf 9076743947946906239044) (lf 3309861) (lf 3309861))) (node (node (lf 999903581619609754) (lf 9371927876426256826426) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 119310502109321) (lf 1157555961688080488) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068098120) (lf 891820488291549204) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3408241)) (node (node (lf 11879686309) (lf 111061480046666) (lf 11879686309) (lf 11879686309)) (node (lf 14027448521) (lf 130855172374638) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768852) (lf 9076707896060143026202) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 7379400274593406222360))) (node (node (node (lf 95668115996815) (lf 8043591150937750011934) (lf 95668115996815) (lf 95668115996815)) (node (lf 94905178124558541550600218) (lf 909811792090505242) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 882786900355088404) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099197104318) (lf 8781559999676346351658) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 972878685320454280) (lf 7822347327737772490804) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1515697) (lf 141304022384690) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 1044946173754671178) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 130855172210798) (lf 3391797) (lf 3391797))) (node (node (lf 99517413531813) (lf 8043735291414593568844) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 84671925911578) (lf 1679437) (lf 1679437)) (node (lf 1007691) (lf 9224317874148572020756) (lf 1007691) (lf 1007691)) (lf 3408249)) (node (node (lf 16040583343) (lf 88520081686540) (lf 16040583343) (lf 16040583343)) (node (lf 118211795902611) (lf 1126035155900645494) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672215) (lf 7453250307880231714852) (lf 140204444672215) (lf 140204444672215)) (lf 8043618169236979400728)))) (node (node (node (node (lf 11074084997) (lf 8043537106642709839900) (lf 11074084997) (lf 11074084997)) (node (lf 32439284441139) (lf 107762945212484) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311307530389) (lf 7231862344203410636812) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315055288) (lf 945864784405479460) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1220629) (lf 9371927861033094037534) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 1157536165915082788) (lf 8389107741) (lf 8389107741)) (node (lf 121510733373595) (lf 90169483345956) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 115462009143346) (lf 3293453) (lf 3293453))) (node (node (lf 981886983952629915) (lf 9297996782744185028662) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 117111478853765) (lf 130855172579438) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827033) (lf 891797398547021844) (lf 1827033) (lf 1827033)) (node (lf 3162443) (lf 9224444009022999085138) (lf 3162443) (lf 3162443))) (node (node (lf 15637815465) (lf 9372081014206750490710) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300615) (lf 108861987029018) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 7748398207562563272730) (lf 7584211023) (lf 7584211023)) (lf 878304192522305566))) (node (node (node (lf 756688309946753156) (lf 7896044218846057807900) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 103366241058964) (lf 725164212334313492) (lf 103366241058964) (lf 103366241058964)) (node (lf 7986667603) (lf 1071933684510507020) (lf 7986667603) (lf 7986667603)) (node (lf 140204713140411) (lf 9076843009546522525732) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 117108257235077) (lf 9371927866530652176424) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243487) (lf 909820594022334506) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956382669815962) (lf 1071950179332898858) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293467) (lf 945864786552963140) (lf 3293467) (lf 3293467))) (node (node (lf 6936696433977169445004) (lf 8855337977568157040698) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1477237858288402505) (lf 141300801110090) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 16242213058) (lf 7453250299084138692628) (lf 16242213058) (lf 16242213058)) (lf 3318163)) (node (node (lf 1417261) (lf 141296640524300) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 1044928581165973546) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 882790197145141274) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 7526983229984559317008))) (node (node (node (lf 112711552868493) (lf 9372080982320913285148) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622839) (lf 88520619098132) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 8781559983183671934988) (lf 5973401625) (lf 5973401625)) (node (lf 16980599005) (lf 882798993238163498) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838921753) (lf 9372026949020989390894) (lf 5838921753) (lf 5838921753)) (node (lf 499761) (lf 17248600114) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 1071964472984059972) (lf 14832803997) (lf 14832803997)) (node (lf 3506473) (lf 9224444001326417690692) (lf 3506473) (lf 3506473))) (node (node (lf 270367) (lf 9298276008120105762874) (lf 270367) (lf 270367)) (node (lf 8560262142083443769480) (lf 1157560360137310318) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 945864783331737620) (lf 136905372803273) (lf 136905372803273)) (lf 3506545)) (node (node (lf 12684992653) (lf 141302814539880) (lf 12684992653) (lf 12684992653)) (node (lf 16174948557) (lf 945866981549686858) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 9224317877447106904090) (lf 2023543) (lf 2023543)) (lf 6641539518842936737816))) (node (node (node (lf 113261375897743) (lf 7527109338470707314718) (lf 113261375897743) (lf 113261375897743)) (node (lf 105015911211163) (lf 1044923634571608090) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150562459341049888920) (lf 1044916486940721172) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056893) (lf 8560235099588448108586) (lf 1056893) (lf 1056893))) (node (node (lf 50029859676187) (lf 7896161325630509187124) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105521) (lf 1157536168062566468) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 1126010967047487562) (lf 17114587351) (lf 17114587351)) (node (lf 3375425) (lf 137452242026612) (lf 3375425) (lf 3375425))) (node (node (lf 1026915284316102788) (lf 9372081008709192351820) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12249052440094493409292) (lf 107761670094916) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175112397) (lf 9224443974938138624020) (lf 16175112397) (lf 16175112397)) (lf 3506553)) (node (node (lf 3288719377) (lf 945844441829752844) (lf 3288719377) (lf 3288719377)) (node (lf 120410953375891) (lf 78074721222668) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204310421687) (lf 765702104391434276) (lf 140204310421687) (lf 140204310421687)) (lf 6346391615862070296604)))) (node (node (node (node (lf 13221601413) (lf 6862972507520915324956) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 141300801323082) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 9224110704167666089996) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523849851) (lf 1107994370991112228) (lf 8523849851) (lf 8523849851))) (node (node (lf 46732801187861) (lf 9150395800859894513704) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091067) (lf 1071946882073083940) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 945846091231412260) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490065) (lf 135253218738226) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 9150512902146787754038) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 135253219090550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810649) (lf 6272631656766815633428) (lf 1810649) (lf 1810649)) (lf 3539277)) (node (node (lf 128104447385737) (lf 9372063002007264231514) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858267791) (lf 90169080692772) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 9076563780872066908186) (lf 8523735119) (lf 8523735119)) (lf 981891933633462330))) (node (node (node (lf 900812294652559497) (lf 9297996768450533867548) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16577405111) (lf 1157518572655034388) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415303) (lf 891820487754678284) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578857147) (lf 882798990016790570) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 117110136283269) (lf 9372062974519473537064) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325103) (lf 1157552658992398378) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 107761669537842) (lf 6241869853) (lf 6241869853)) (node (lf 3473693) (lf 7748542345840383574084) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615890572) (lf 7822338323837052616762) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128106595147973) (lf 1071972170840522834) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876165) (lf 765693308298412052) (lf 1876165) (lf 1876165)) (lf 3490145)) (node (node (lf 97318390292645) (lf 88521021915162) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465169) (lf 1125993374458789930) (lf 5436465169) (lf 5436465169)) (node (lf 16175194289) (lf 1071965573300994074) (lf 16175194289) (lf 16175194289)) (lf 7822257235954015617040))) (node (node (node (lf 774704907479523460) (lf 7527046288075924013086) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1531963) (lf 1157562553120800788) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 9224317869750525509644) (lf 5973286937) (lf 5973286937)) (node (lf 69827243729007) (lf 945864784808132650) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 712759) (lf 9371765743541136310324) (lf 712759) (lf 712759)) (node (lf 1564857) (lf 141300800766002) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 111063963123786) (lf 6376087639) (lf 6376087639)) (node (lf 3506477) (lf 111063962910794) (lf 3506477) (lf 3506477))) (node (node (lf 1319071) (lf 9150539933640156676168) (lf 1319071) (lf 1319071)) (node (lf 5302231115) (lf 1157562559697469558) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621449416) (lf 1107994369917370388) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3309941)) (node (node (lf 131403519221931) (lf 17248092276) (lf 131403519221931) (lf 131403519221931)) (node (lf 16174948497) (lf 1126010966644834378) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 9076870025646728658970) (lf 69826975031351) (lf 69826975031351)) (lf 8043492068447412797464))) (node (node (node (lf 1225023082331373585) (lf 8043618172535514284062) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 855787295844155546) (lf 88521021751322) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909905947) (lf 1125981280233537556) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105597) (lf 9224317886243199926314) (lf 2105597) (lf 2105597))) (node (node (lf 1270064574955225115) (lf 9298113875234985246772) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1630403) (lf 1157555959272161348) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 1108000966584483922) (lf 17114587295) (lf 17114587295)) (node (lf 3506497) (lf 9224317903835385970762) (lf 3506497) (lf 3506497))) (node (node (lf 1425576) (lf 9372062995410194464846) (lf 1425576) (lf 1425576)) (node (lf 121509793849541) (lf 130851414278254) (lf 121509793849541) (lf 121509793849541)) (node (lf 16174915757) (lf 891802896507895834) (lf 16174915757) (lf 16174915757)) (lf 3375485)) (node (node (lf 7583703081) (lf 141296640360460) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 945833996469288972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144050661371822262) (lf 108862657413156) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 6862900449926877265948)))) (node (node (node (node (lf 7231862348606289805445) (lf 6863008536317934354460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987297813) (lf 130852689395822) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679573217428) (lf 8560054939110678544396) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8389615675) (lf 8781559996377811468324) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657363) (lf 8855274917277769089064) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992669) (lf 1125990077601628196) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 1107975677817045028) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293461) (lf 1071967769371164722) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 9150548930943806783542) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 963883583378350274) (lf 137452242083962) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1777873) (lf 7748371182666264117268) (lf 1777873) (lf 1777873)) (lf 3277139)) (node (node (lf 3959791659) (lf 9372081028500401651824) (lf 3959791659) (lf 3959791659)) (node (lf 113813078204559) (lf 1071946880395362340) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507191861423) (lf 945840589646479386) (lf 132507191861423) (lf 132507191861423)) (lf 5756068777307456864272))) (node (node (node (lf 42334217707533) (lf 9150503880653881835548) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 108862456889364) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 909835985775837196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663316666) (lf 1071950177184923690) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7822230218758660702340) (lf 9150503889449974857772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819292319) (lf 141298653626410) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 127552879132722) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 9076707919149887209540) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613844549658) (lf 9298113878533520130106) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 119310502125705) (lf 1108000967859552338) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642313) (lf 909808493555761172) (lf 66528037642313) (lf 66528037642313)) (lf 3260777)) (node (node (lf 11611234469) (lf 107762945163332) (lf 11611234469) (lf 11611234469)) (node (lf 7583965257) (lf 1071964472581406788) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 7748542322750639390746) (lf 16846315731) (lf 16846315731)) (lf 9372080975723843518480))) (node (node (node (lf 918828892453707908) (lf 6715425577628246376478) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 32439015923739) (lf 88521021210650) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 693635716005183508) (lf 16711885015) (lf 16711885015)) (node (lf 140204578889967) (lf 1107994371393765418) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 119307280490633) (lf 8855337974269622157364) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548473) (lf 141303216980018) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 13288718452) (lf 8523604055) (lf 8523604055)) (node (lf 3227955) (lf 1071972173323550802) (lf 3227955) (lf 3227955))) (node (node (lf 1351717) (lf 9372026963314640552008) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 945832896689225740) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1117024664621220008) (lf 909808496374530068) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3252619)) (node (node (lf 11745452175) (lf 88520216641548) (lf 11745452175) (lf 11745452175)) (node (lf 185823505580115) (lf 1071984263790706792) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537855774774) (lf 9224480007033692536858) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7822230218754297856024))) (node (node (node (lf 114908697043081) (lf 9371783745845017919518) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126004372998013082) (lf 1157562553523453978) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 50033349713947) (lf 882790198889971738) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 9076870034442821681194) (lf 3285391) (lf 3285391))) (node (node (lf 102814874558611) (lf 9371927873127721943092) (lf 102814874558611) (lf 102814874558611)) (node (lf 1459212463857270853) (lf 1126007669787672644) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761945) (lf 130851414114414) (lf 761945) (lf 761945)) (node (lf 3227973) (lf 1071967769774112842) (lf 3227973) (lf 3227973))) (node (node (lf 1333096279248805924) (lf 9150566961834990714964) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 121509793849485) (lf 738671711876317204) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980222125) (lf 8781388854094412939290) (lf 16980222125) (lf 16980222125)) (lf 3473789)) (node (node (lf 11879702673) (lf 88520619311124) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 666609714020384780) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1125990074983792676) (lf 2039929) (lf 2039929)) (lf 7822131141761518780444))))) (node (node (node (node (node (lf 13020315780) (lf 9297870667660967264284) (lf 13020315780) (lf 13020315780)) (node (lf 11879653521) (lf 93469294051370) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 8559982881516640485388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955257345633878072) (lf 882795694703280164) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161191059) (lf 8855419026968287068190) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 108862658322468) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 84671925747738) (lf 138003542139091) (lf 138003542139091)) (node (lf 3514795) (lf 909834881834975282) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 9372080995515052818484) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747322053) (lf 115462009790546) (lf 117111747322053) (lf 117111747322053)) (node (lf 663585) (lf 1126035156303298678) (lf 663585) (lf 663585)) (node (lf 3424585) (lf 8781695129655400267858) (lf 3424585) (lf 3424585))) (node (node (lf 11342749833) (lf 9372062998708729348180) (lf 11342749833) (lf 11342749833)) (node (lf 14832738445) (lf 1125981279830884372) (lf 14832738445) (lf 14832738445)) (node (lf 138553767592108) (lf 7231889373497756303386) (lf 138553767592108) (lf 138553767592108)) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 7527109337371195686940) (lf 110511187435657) (lf 110511187435657)) (node (lf 103366442524836) (lf 141303754113142) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973401683) (lf 909804095509250060) (lf 5973401683) (lf 5973401683)) (node (lf 8255135803) (lf 945846089486581796) (lf 8255135803) (lf 8255135803))) (node (node (lf 117110136283283) (lf 9371864816135868874792) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341791) (lf 1157532867782803498) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 909820592747266090) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490073) (lf 130849669234738) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 9372062982216054931510) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874309) (lf 1157552661139882058) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445732885817342951584) (lf 765693303869227028) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391835)) (node (node (lf 11678351531) (lf 17247928353) (lf 11678351531) (lf 11678351531)) (node (lf 131405532684431) (lf 108863060770858) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788145326) (lf 1125984577425653786) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 8043483056850111528976))) (node (node (node (lf 112709673787525) (lf 9298140883638609985564) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639157) (lf 1157552657516003348) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 1107994369380499468) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658288700) (lf 7748515309948968140842) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838725145) (lf 8043618181331607306286) (lf 5838725145) (lf 5838725145)) (node (lf 516153) (lf 107762944606258) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 909834886398427204) (lf 14832853149) (lf 14832853149)) (node (lf 3326245) (lf 8781695121958818873412) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627843104910) (lf 9150666026733141884986) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595131529) (lf 141302814376040) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098088) (lf 7453367392674450538516) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3441009)) (node (node (lf 11879686285) (lf 141300801273930) (lf 11879686285) (lf 11879686285)) (node (lf 16174948559) (lf 13288669300) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768820) (lf 9224281848650087874586) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 7526974227183351070744))) (node (node (node (lf 113260302041231) (lf 6863008537417445982238) (lf 113260302041231) (lf 113260302041231)) (node (lf 103916399583387) (lf 909815645750247450) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 108861584424980) (lf 16711885001) (lf 16711885001)) (node (lf 9445881518900173848766) (lf 909820591002435626) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7969822190145161560200) (lf 8855364995867386429492) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515681) (lf 108864805806148) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 1071967771518943306) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 1108016363505369198) (lf 3359035) (lf 3359035))) (node (node (lf 95119098552453) (lf 9371900864724097204300) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336231399437) (lf 90169484050468) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007659) (lf 8781695095570539806740) (lf 1007659) (lf 1007659)) (lf 3424633)) (node (node (lf 16040452239) (lf 882794047046451212) (lf 16040452239) (lf 16040452239)) (node (lf 120410819158163) (lf 666610819571810316) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204444672183) (lf 7748398213060121411620) (lf 140204444672183) (lf 140204444672183)) (lf 9372026936926361485336)))) (node (node (node (node (lf 13221568645) (lf 6641602571436743295004) (lf 13221568645) (lf 13221568645)) (node (lf 168228903354419) (lf 141300398669892) (lf 168228903354419) (lf 168228903354419)) (node (lf 121510330785989) (lf 891802895568371724) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302006923448) (lf 1044943976207810596) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29139004497941) (lf 9372026940224896368670) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 945846092506480676) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139035) (lf 882795696448110628) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375377) (lf 127556637229106) (lf 3375377) (lf 3375377))) (node (node (lf 981886983818403986) (lf 9371783759039157452854) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747289221) (lf 141303217700974) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827025) (lf 7453178241490100633620) (lf 1827025) (lf 1827025)) (node (lf 3244363) (lf 1126030756914561134) (lf 3244363) (lf 3244363))) (node (node (lf 12416524425) (lf 9298239996915272777818) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967755) (lf 909811796251590682) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 8560054946807259938842) (lf 7584210991) (lf 7584210991)) (lf 981891931754414110))) (node (node (node (lf 900803498022609028) (lf 8043618171436002656284) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 846777897163456660) (lf 738678859507204116) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 7986733143) (lf 76973598982156) (lf 7986733143) (lf 7986733143)) (node (lf 139105067229403) (lf 1071946879053185060) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 117110136316053) (lf 9298239969427482083368) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341871) (lf 1157536166317735978) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 93468018769962) (lf 6241869909) (lf 6241869909)) (node (lf 3326235) (lf 1044943978355294276) (lf 3326235) (lf 3326235))) (node (node (lf 8117288054694580748428) (lf 9150485882748046737466) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12101532535098593321028) (lf 1157560357721391178) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1908965) (lf 7748398204264028389396) (lf 1908965) (lf 1908965)) (lf 3375457)) (node (node (lf 24741897609229) (lf 10805690504) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 1071950178930245674) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161131920359472) (lf 909835986715361306) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 8043492064049366286352))) (node (node (node (lf 95118293049477) (lf 6862945487022662680606) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622761) (lf 141297177231380) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 8560235083095773691916) (lf 8120901717) (lf 8120901717)) (node (lf 16980598973) (lf 9076680883258471776298) (lf 16980598973) (lf 16980598973))) (node (node (lf 450591) (lf 9372080992216517935150) (lf 450591) (lf 450591)) (node (lf 466993) (lf 111055640870945) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 107761669931076) (lf 16980353229) (lf 16980353229)) (node (lf 3522857) (lf 945866985710436426) (lf 3522857) (lf 3522857))) (node (node (lf 270365) (lf 9372062984415078187066) (lf 270365) (lf 270365)) (node (lf 8560262142083443753096) (lf 1157562559160598638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 1044943975134068756) (lf 136905372803241) (lf 136905372803241)) (lf 3539313)) (node (node (lf 6936768500368374268044) (lf 130852689346670) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432081) (lf 1071967771116290122) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 8781695098869074690074) (lf 69827109511255) (lf 69827109511255)) (lf 6715326495137909162008))) (node (node (node (lf 1187857) (lf 7600896314765679738910) (lf 1187857) (lf 1187857)) (node (lf 138001528610987) (lf 1157552657918656538) (lf 138001528610987) (lf 138001528610987)) (node (lf 1794139) (lf 1071938084704993300) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 8781596028473365381162) (lf 1056889) (lf 1056889))) (node (node (lf 50031738724379) (lf 8043735278220454035508) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105505) (lf 945863684692525124) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 1044950571801182290) (lf 14967038111) (lf 14967038111)) (node (lf 3408193) (lf 8781596046065551425610) (lf 3408193) (lf 3408193))) (node (node (lf 1026919682362613892) (lf 9150548944137946316878) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724082885) (lf 13288718472) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175112365) (lf 1125981278891311124) (lf 16175112365) (lf 16175112365)) (lf 3539321)) (node (node (lf 3288703017) (lf 1157540562351046668) (lf 3288703017) (lf 3288703017)) (node (lf 133605092909203) (lf 882783601685987340) (lf 133605092909203) (lf 133605092909203)) (node (lf 135805995245751) (lf 9076563786369625047076) (lf 135805995245751) (lf 135805995245751)) (lf 6420178592157042720796)))) (node (node (node (node (lf 11074183301) (lf 8043564128240474112028) (lf 11074183301) (lf 11074183301)) (node (lf 29140480991253) (lf 115459526606930) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 765688905822715916) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827377979483) (lf 1126008769500626980) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1243022086335823893) (lf 9371765736944066543656) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685058221) (lf 1157555957124677668) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1044925283033743396) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522833) (lf 137452242026546) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025429) (lf 9150539923744552026166) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670170696942895236) (lf 141303754571894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810641) (lf 7231862348601457147924) (lf 1810641) (lf 1810641)) (lf 3162451)) (node (node (lf 8560118009301034107016) (lf 9372081016405773746266) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131405666967695) (lf 882795696045457444) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735087) (lf 9224137733462011756570) (lf 8523735087) (lf 8523735087)) (lf 954875284275494988))) (node (node (node (lf 1155085) (lf 9371783744745506291740) (lf 1155085) (lf 1155085)) (node (lf 16577454263) (lf 88520618557460) (lf 16577454263) (lf 16577454263)) (node (lf 122609976631495) (lf 7453367388276404027404) (lf 122609976631495) (lf 122609976631495)) (node (lf 138005018534075) (lf 108863060066346) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 6641530511650192507012) (lf 9372080988917983051816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819325087) (lf 1071950180607967274) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 13288718386) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 8560199085085080240196) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 8043699252721969889338) (lf 4228112411) (lf 4228112411)) (node (lf 110514274869385) (lf 1157555960211685458) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876133) (lf 9076563777573532024852) (lf 1876133) (lf 1876133)) (lf 3514795)) (node (node (lf 97318390292621) (lf 93469294002218) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 13288669234) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464106941382832) (lf 108861986865178) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 8043618164838932889616))) (node (node (node (lf 918820095555379332) (lf 8043555122140730982430) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 67624059232283) (lf 738678859909857306) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 9224416948942327840780) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634747966) (lf 1044943976610463786) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1253401) (lf 7822257255745224917044) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 115459526115378) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 115462009634898) (lf 6376087631) (lf 6376087631)) (node (lf 3522861) (lf 1107996572296069194) (lf 3522861) (lf 3522861))) (node (node (lf 1319069) (lf 9298140907827865796680) (lf 1319069) (lf 1319069)) (node (lf 6107537483) (lf 765688911594078220) (lf 6107537483) (lf 6107537483)) (node (lf 1117024664621449384) (lf 1126008768426885140) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342709)) (node (node (lf 11879702671) (lf 135250735857782) (lf 11879702671) (lf 11879702671)) (node (lf 1728595) (lf 1071972169162801234) (lf 1728595) (lf 1728595)) (node (lf 1684415537923154006) (lf 9224443978236673507354) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 7527046284777389129752))) (node (node (node (lf 10035389090458612408332) (lf 8855274911780210950174) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1126004373065261226) (lf 141297579884570) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 52232909840411) (lf 738675010813853722) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105593) (lf 8781695107665167712298) (lf 2105593) (lf 2105593))) (node (node (lf 1270064576834273307) (lf 9371900851529957670964) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1663171) (lf 107762944999492) (lf 1663171) (lf 1663171)) (node (lf 778333) (lf 1126015365093998674) (lf 778333) (lf 778333)) (node (lf 3522881) (lf 8781695125257353756746) (lf 3522881) (lf 3522881))) (node (node (lf 1491112) (lf 9372081009808703979598) (lf 1491112) (lf 1491112)) (node (lf 13758980293) (lf 9530572916) (lf 13758980293) (lf 13758980293)) (node (lf 16980418765) (lf 7453223280784909303834) (lf 16980418765) (lf 16980418765)) (lf 3391869)) (node (node (lf 7583703057) (lf 1157560353560641548) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 1044913188271620108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1117028513516011702) (lf 909817289648783396) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7379409283991684235292)))) (node (node (node (node (lf 92918464454789) (lf 7896026204447548293148) (lf 92918464454789) (lf 92918464454789)) (node (lf 93091568025198314593337364) (lf 141303217242222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972894631594852500) (lf 8781415867995595816972) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727731871803) (lf 909817292467552292) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99516071190675) (lf 9150422822457658785832) (lf 99516071190675) (lf 99516071190675)) (node (lf 16980091053) (lf 1157562554194542628) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855771) (lf 1125990076326559780) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326229) (lf 111058459639858) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280076) (lf 9371909859828724056118) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113263121064130) (lf 141304023007354) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105561) (lf 8560027921910960783380) (lf 2105561) (lf 2105561)) (lf 3293523)) (node (node (lf 1342104577880981547) (lf 9372081032898448162936) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 122609439694991) (lf 1107975677414391844) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773255855) (lf 1044919782925025306) (lf 140203773255855) (lf 140203773255855)) (lf 6346364587667236257808))) (node (node (node (lf 42334217805837) (lf 8043708243428550230044) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639541) (lf 909815645347594260) (lf 8120639541) (lf 8120639541)) (node (lf 999917878962176198) (lf 945864782794866700) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1135045111048782010) (lf 93466273398826) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 7822230220957683957892) (lf 8043744281021662281772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17114325175) (lf 1107978977626996778) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 130851414065202) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 8560235113882099269700) (lf 3178789) (lf 3178789))) (node (node (lf 105014032031887) (lf 8855419042361449857082) (lf 105014032031887) (lf 105014032031887)) (node (lf 128106595147913) (lf 1157560358258262098) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 1071938082557018132) (lf 66528037642281) (lf 66528037642281)) (lf 3309929)) (node (node (lf 103915460059277) (lf 141300398620740) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436416017) (lf 107761267277892) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 8560199061995336056858) (lf 68727597867093) (lf 68727597867093)) (lf 5829873772398985314328))) (node (node (node (lf 7527046286980976582788) (lf 6862999530218191224862) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 67623924949035) (lf 141297579343898) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384921) (lf 738671712278970388) (lf 14564384921) (lf 14564384921)) (node (lf 140204578824415) (lf 1126008769903280170) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 119309428007049) (lf 9150485879449511854132) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548465) (lf 10805477426) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 135253218934902) (lf 6375989279) (lf 6375989279)) (node (lf 3277107) (lf 115462009421906) (lf 3277107) (lf 3277107))) (node (node (lf 160531650773029) (lf 9298276015816687157320) (lf 160531650773029) (lf 160531650773029)) (node (lf 113263389532354) (lf 76974941700108) (lf 113263389532354) (lf 113263389532354)) (node (lf 1007727) (lf 9076707892761608142868) (lf 1007727) (lf 1007727)) (lf 3277175)) (node (node (lf 16040452267) (lf 141296774774796) (lf 16040452267) (lf 16040452267)) (node (lf 185823505596499) (lf 130851011461230) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672243) (lf 765702099962249252) (lf 140204444672243) (lf 140204444672243)) (lf 7896017195049270280216))) (node (node (node (lf 7674638256168252850316) (lf 8043681222930297585694) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 1157518573728776228) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 108861987078170) (lf 67626072694811) (lf 67626072694811)) (node (lf 3350935) (lf 9224443987032766529578) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 9150666023434607001652) (lf 120407060603027) (lf 120407060603027)) (node (lf 1459212463857270853) (lf 1157562556342026308) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761937) (lf 1108016359747272814) (lf 761937) (lf 761937)) (node (lf 3260741) (lf 9076870052035007725642) (lf 3260741) (lf 3260741))) (node (node (lf 1333122668064800809) (lf 9150666041026793046100) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 13758980237) (lf 765693309640589332) (lf 13758980237) (lf 13758980237)) (node (lf 138554573095116) (lf 738675009069023258) (lf 138554573095116) (lf 138554573095116)) (lf 3506557)) (node (node (lf 16174686383) (lf 88521021964314) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 891794099475218444) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 891820489365291044) (lf 66528440393833) (lf 66528440393833)) (lf 7895918118056491204636))))))
set_option maxRecDepth 524288 in
private def p28786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c12287770efe225c3f186810d0e1d1435b85af02420ef41e0803712221ecc01580828153014c046890f0ce619dc49386690e46181c3b2876d0d021a1c3bb86a701521f8c48fc15101b102ae0fb83c10b5d02a633a8673125219a405580a91232235425b8793850e192a391c245047e1f8c05488d480a70f8c33c86750afe1604339851905de0b8c39187931046014c09a4793921e19cc33b89270cf2249433a89290cd2147c17782e9097e0a3432586c90eee0b3c12182450d02225c3f1874501ce16bc01583bd12211c8e3398677124e19d4494851f0a3216fc20e89188d930a3425f86070c96141e3b2844b8ef21dda1f1c6790cea15fc2c0890f0ce619dc4938925125219a428c82ef05c63ea444b824303ea0f8c046844b0a0e181c3b287670d021a0c3bb87470b5e13fc1e0864b0f660a340268fbc8a0f0f8c04686730cee249c28f82ef05d2115c07187e288970f8c04686750ce619dc493892905d20b8c2e0822911a90f8e3398677124e3ea444b824307ae19d448789290cd21c8c52383e3089619e433b85571399112e3398679124a07d433b89270486243c33481810d921b2c34186850e8e1a942d78507077a0f0406c89110f66009c3f143e38cd219d433989290cee249c48783d71f52225c121872312321e4c225891f07c614b2391c5bf089e12dc30384070e461d92523cfa90cf219d42bf83650b0206b448786730cee249c49489191f5e291c2098b4715e617047dbcfab06093ebe33b86790aad0bf617e8fab8e063d5c0b14f618d8a1c0639687008d8f1b1c7b083049f5319e433a85810ce619dc49389290f260ba417182db0a5a16f47b688d50b823ebc7da8fb6921f3eec3398679124a19dc493853f112e14ec33a89290f260bb41748fab0b023db446a85c11f7e065c79e852d02f23ea42de890e9f7f19cc33b89270cea24a433c89250a7e225c1748fab0b023db446a85c115c23eec29e89110046061c7df490f9f6a243a7dfc6730cee249c33a892911aa17043c98a99042e3cc45274fab9f7619cc33c89250cee249c29e89110a7e225c29d86751252148c28f82e905c614d429b834f044e008c46a85c115c22a6410b8a4f010e3eaa7ddc6730cf2249433b89270a7a244429f88970a7619d449486690a46147c28c82e905c63eec29a853708320d3c1138919005623542df844f096e1f8c143823f134e192c049878101b21aa634486a89f7719cc33c89250cee249c29e89110a7e225c33a89290cd2146417782e905c616042bf8f6d11aa17041438fbb05f60e141838919089e12dc325877b0d061c94204808d012a3ef609a88229f7719cc33b89270cea24a446a85c1167619e4492853d122214fc44b853b0a46147c28c841915f20d3c48c8401004600ac52780c1017a014c7d84a5194a217fc5234fb985c60ba41144fb784ee243a7dacb53157a097c5704fb38b82089c46a4fb18a320bbc1718135010a04ca7d7c17903ba288a7d6c11d0d6e1a1c3bf864a9f5719cc3c980069f5319e433a82e305b614a42de8f5904ed3e9e291851f002a00241a74fa58112001a7d1c21d02c53e8633c86750afd3e7e33984f10a4d3e762a7861090273e74141827f10253e76408828b10693e6e337844b09aa14227ccc2f506453e5e7bc81209f2b03f40034f938532055c05180ff02613e360ab84c71f193e460ab829305660bc27c7c53302dd3e3627385269f17118420e4f8185e60f142738f851f02149c1ad846106313e26288851305e13e1e2dc82389f0b130426183188ddf1bbc1684f81878a3e042934f8385e60c5a7c0c33307593dfe17a80069efb1a2439c4f7b8d061d9a7bcc5090d621de439846d38ef21b4a39ac15709a2014c09947238ef21c8a389c6870e6a14221b6c28b097606cc1b686d50e6e1c4a3c1c7850f053dde07c8f758e361aae3ae86aa95072a1454182f09ee714c418b45538aa618427b8ca9d153e0bc27b2c1591eca147c1784f6f8b7214b27b6c165052e089a7b5c52f0a5905060aa81409ed32a8c55082f08cc319842d14f67856609d2110c221030a05ba51aca33146a0bc27b2c15901c93d8e0aa82b7028122661468898913f0bdc1b1489d8cba17ea373c7850dcd0c7617a831c913319b425f82d102421bbc368c7790d61189e16887490e961bca30dc6750ce6186c30e86230c4e265a310c6790cee227c44c853d1139186e33a86730c42251430d89508c43188430a89428cff19fc3684f618cfe1c0a7afc00f000d3d7600b80069eb719e433985a08e1f1d743874f59834216027abc67f0d8d3d561b283049ea714d42964f518cf219d449e4f4f8cf61afc0b14f4d87fe3d2e1ee8f49860a3d1e79187169e8b00640034f3d8cf219d479e40b5816a3d0e05380068d331dc434c40f7822a03da7a0c5c10b7e3cfe1088f3707b91c7e396871e8e3b1d0c38e4f3d837a160279dc3350aa919f633e871d07bd24f61bb857e927719dc33a893b0b8224f279cc3df04263cde38f872d0dc13cd60498a4e9e67045404d4f31810e001a797c2191e523cb60b186d91e571dc435f4f2984320842793c7430dbd25d62b08563155d174e2e989749e4b00540034f238ee21bea790c6770ce610e42f94f1f80f201a278ec11500813c6e00480069e3310fc2f94f178cf219cc0ef85a29e2b19e433b85430a8223fa789c31b0691) (ReplayFast.packedGroup 6 0x4e433a899d051a12fc33b899b0cd2147c17182790c26126c045808d06d2260c05380a112021f9c2e0823f08ae031c323898b0eee11041d9c6810b9a1d9430143698cea19cc33c899d051a12fc0a7809f0cee266c334852305de0bb42df844f0c8e1ddc3bd877f0d021a0c34386a10e621c9435b850908123f1c1b4816906b625cc1da83b30f76257404188a7004e22c43f3824301b102b6339867905b614441778145111e053c33a899d0cee266c334851f05d202b44c185bf089e1b2c07187e7018a02447e88fe900a51b2e33986770cf2266c227814f05da0ba417182db011a002c7b2821f0fce1a04122830f8d420362056c6730cf20b6c28882ef028a223c28f8519061e02b400c87e7018e262c1f08418861f19cc33c82db0a220bbc0a2888f0a3e146417480e30fce031c4c583e1083905f633c86730032003c187898302fa26ca342c6790cea161218bc539062d12de0468fb8843f19cc33c87770cea267414684bf0cee266c33485bf0c9505f633c86730a3e0bbc174808d0122039c3f3409f8cea19cc33c899d0cee266c0be89010b823f6c589888f013e1f9c1228457006e1e6433482e905b6031402982390b9a180c3b286810d620a1c425821f02463f9c003428782a212fc0478fc6843f19cc33b86791336027c3f3824508ae19a433a899d02fa24042e08b13111e031402982e905b608e42e686030eca1a043bb86e5050e3f6c3cc851905de0b8c098808d043e001c0528a77130612dc323861304c23f820f7ca51149d07ae0a8882282fb19cc33c81eb116219dc4cd809f0fce091422b815105d20b8c1148227011a057406c86a503961a1446086cb03de05f20f5c6730cf20ba47b688c11f722c4c447809f0fce19d44ce867713361bc44c185bf03d63f72378c6730cf23f6c3cc8f4283d719d43398679133a0a2c589888f0cee266c04f87e7048a115c0a8866905d20b6c0b988cd055a07ac16886f10d061d9c3018fe98b9a08e27efc7690d453f6e3398679013e1f9c0098011002a19d43398679133a19dc4cd851f0a320ba41718fda96270ba416d8fdf047219cc33c809f0fce19d44ce87990cee266c28882ef05d20b8c16d81451fca3fa40038013044a24042e089670b763c845894fe98ce619e43cc82db0a220bbc0a28fe5013e1f9c7f3c08912cd3f960088fbc9fbf19cc33c809f0fce1e6433b8fdf0bea16ec4b38011000e02147f249678cea19cc33c899d0cee266c28f851905d20b8c114841d12cd3f7e02986730cee19e44cd8675133a1e6417482e31fbe001c00980110012089448085c113a93f7e3398679013e1f9c28f85111fca02242208fde9fcb144417782db02893f8e28c82ef05c603ec0984fe184f2252a7efc0cd13153f7606280529fb7108c11789679306259c4804fd98a6215527ebc6790ce6168a7eac15101b201dc35187690d2102ce4c180b312013f4e2998554934f19d43398679133a19dc4cd85bf0b82260c0578900813f0bb417482e305b63d9400480370cf219cc3cc800705de0ba428f80e3011a19d43398679133a19dc4cd86690a32144416d8085010e028404f809d028a260c480884b111e12dc2df8287134e3f1c53b86b701da1a1c4c8877f094e184c3234f799ef2047a7e8c2450c0603643b68fcf8e6e1a9a7e6c54113993f2e1d683ab0cf219cc0f385a29f930bf40e74fc7851a04823c9c5c10f25291e4b48178914b19e433988a50a7a291a452c6790ce622944ae4fc58a7e2732367c6790cee1b3a7e1c6850d253f063c286b89f7f147c2888087087d3ef604280069f7715945964fb380320c62411c0d9104604827d4c6db0eb71dcc3ad46bf8cf61afc0af4f6187b63cd679b820e95370ebc7cc4a478a8622c2452c53f114925ae33a86730cee267c33c899d0a46147c1a789630a7a27324b4c2e905b608e24b3c5c11e69254e18289279ec20582492c1930aad2446344869691c708c410748a78a460bbc176802901050bf629986790cee06242ab416991c6085433a86790b0a06b4339867712d625b44b485230a3e146445385bf12ce05a47d085290a5e14d420c89110bfe14f44a983491e422bec17e8a9a92232a4c7db8af282d319d447186790b0a05a42bf48a791c619d433c85850ce619dc4b58969122205940b488a70a7e155c5a348e38cea19e4339867712d625b44b488e30b822444491c5370afd2466044841c922319d433c8585035a2a647d0852f0a6a2d1c57c853d0a7e243e18088d59ec2057a44bc2e905c6089a411c6b10ef21a823d9c6750cf21eca3f1c6850e911ece297857e8abb19e433b8b47153206542ae47238cee19cc2fa47098e961c22382c1cb0b011b3e29785548903023421143e38d121b3a1dec51f05de0ba4071432b810e0b3e00880068153014400340538ce619dc493867512520ba4171890f00a614dc2978fb3168d014e3398677124e19e433a851f0a3215fc1f18053089e114c48c8911060e1062029c3e30cf219d42bf890f0ce619dc49389290cd2147c28c851100a6023405485bf0b82246446a8419015e02cc17d8377060e1f8c411891102a212fc14682cf0d021ac43bb811d0c9203a4252892308fe120459142cf8ce619e449283bd0e0a0caa054c053011a243c3398677124e19e44928675125219a429182ef05da02a4411814f097e0a34364864b059e)) (q (ReplayFast.packedGroup 6 0x1263398675013e19dc4cf80270a7e22dc0c380488097027c1e086750ce619dc4cf87e908ae09140a8866901b21a9c39b874d0b59012601b809f0ce619d433b899f004e14f44b1853f116e00a43de802b0fd2008c291851f0a760d24024804b014a225c0c0c0bd1f620302052c6750ce61e6c183896d007621340528006809719d433982e905c6293c1178a31120e086451c40498cea19cc177851905d20b8c0468135045e21340478906804f19d43398677133e1bec34386fb03ea286c1a385010ce619d401387bd02a6012439b81810e921d2c3b586a70cee267c334804b116e00ac0ca87e908ae0364303808d0e49060604f86690b5d012e0bd86790cee14bc2ab40498ce619d437d8a1b03ea19dc4cf86cd032622dc121817e804f1bec50d834703ea19d43398677133e0bbc29182ed004201fc0148027006e22dc3f4824302a2115c025876513121ddc4618049109a024437880d9050a1a9c4838737112e1b340ae81808eef19d433c81ad0b091d9633986750f36147c28c84231e621062025c6750ce619dc4cf8457006e1e6c28f8519009a012c00388c3109a0a2437889890846021c20c46f1812212e40f545018cea19cc33b899f013e0bbc291851f0a320bb428084ff07820ee43de896d00fe00a4013804d009600dc45b87e911862134121828903d6024437841f5813e19d433981f503ee22dc01487bc8b4f19d4339851f0a320bec20285a68e4b19d43398677133e147c28c82e905c608bc21189070b86262237dc6cf14351a5634a87370e9a02aa378c08d0b4f108c4c445938cea19cc4bb809f119e164c33986790b4e287a372c7370d291b2e0fb83c100e51af633480ab0f791ac633b86b08d6f1d1c05546b38cee19cc2f946278cea19cc17482db0c4d1ac633c85548d433f1445b468985de147c17480e30fd11a1e1218245116e00ac3f446278472189a341cfa50261189e31389288d033f344b1467b8cea19cc28f851105d20b6c2208239131a034c029464785ea003c19b83148c4f19d433980cd1319141e0428f5c896f1cdc35b416982d2212441b80f1101105a60b4887d01da25121b4c369096e09841318aa2896f2b1412e8ae4882719d4339863c880f19d433985190a2212a425285bd0c750ece3c0813d0d121af21b4ca5b14fa097c52f423f85d2038c017421f8c4e16ba0bec09f0cee19cc4a7853f114505a607780eb111902ce17a852c814f0cdc017409f85c6027c28c82ef0ce619e4053884b026a02cc0058fb106d102ce4ea82e3013e146417786730cf2029c42581350cea267433b899b0b7e170405940ad847205da053c6750ce619e44ce84bf051a05f44c180a7015a1f9c33b899b08ae0914204808f096e2402056c0a70cea19cc33c899d051a12fc0a786690a3e0bbc05640a7814e027c33c86730a46147c28c851105de0ba416d80e9028a223c0768991094a08fc3f380e3134e104c4fa8af9165a0e241b3816882fb029c33a86730cf2267414684bf0cee266c334851f0a32144417782e905b616fc227817d01d2051444780ed132212a4252861307ae191c3bd86830e4a101c0468091076505f633986770cf2266c33a899d0b7e0a3425f814f0cd2147c17782e9023a1f9c071808d1f59029e33a86730cf2267414684bf0cee266c28f82ef05d2029c074821f130604743f380e3010a05f208ec44f029e0914048811c82fb19cc33c817d0f320c3e0058006843f05f405386790ce6141c4c8849d0a3e146410f84190cf219cc3cc8f5e843f127428f8519010a10720bec0a70cf219cc2838991093a0bb417482e305b63d943f3817d010a259a0bec6790ce6087c0be8982843f19cc33b867913360bb416d82e305d23d943f3824508ae053c048830f043d05f633986790f32001c1fe86730cf20bb429182ef013e020c3dd80a70a0e264424e89ad139600ec1ee81690e2e05f433d89bf0df60c12283c46f0a0d180e0e785808a0f029c07481130cf219cc3cc851105de0b6c44f86030a0e02140858149073a001c00589c28a0f19e4339851f05de0ba407185070fcd180e33c86730a3e0bbc17482e3011a038c3f3808f045224021d9c0e30fcd029e33c86750ce6144417782e905b6051444780a7132203b41d987e7018a014c3018a7d1f0e18e2301c6750ce619e44ce82e305b6184c30f8fe08a0f19cc33b86791336091422b8675133a0a3425f8409829e047608e86b1061f1a0418743b38ce619e416d851105de051444780ed0cea267414684bf029e19a428f80ad85d20eca053c6750ce619e44ce828d097e053c334851f05de0ba405380ad0fce0ece071808d134e3eb2056c0a70ce619e416d851105de05144478675133a19dc4cd851f0a32031c062898b00a602b41d9898307c2129c22085ef0c750ece1228457051a12fc0a7866905d20b6c2df8091023a1ac41d98238815b19cc33c82db0a220bbc0a2888f018a031c33b899b08ae029c2378675133a0a3425f814f04aa08fc4c185bf012204743598a5f0d063ce43928406814f19cc33c8799014e02b400343698f32001a11fc6730cf20b6c28882ef028a223c33a899d0f3219dc4cd86690a3e146422b8245018e03144c5805307c2110425385cd0bde184c296823f0b8210644808539112d08fe14684bf0c8e141c30140a78ce619e416d851105de051444780eb1296) (ReplayFast.packedGroup 6 0x18ea052c02b0cea19cc28f85190846262404980910d11024e33a86730a3e00ac28c8423131219dc4cf82e905c6170c527404b805619d43398677133e0bbc28f851905d20b8c074808501c6108c11487e91312241c25c82850239012633a867905da0b8c02486851246073a024c52305da00ac01386750ce61e6c33c851f0a320b8c1c489c3073a0c7c1a7852f05fa180a015c02b0cea19cc177851f0a320ba4171800f002a006c00c8135045e039c42689070fd2023c4d9402b8cea19cc3cd80070056060429886750ce619e433b82ef0a220b8c16d8049010e02147df8145112219ec35985f90aae16e40b9827912a206ac1b44049812600ac33a86730cee267c177851f05d20b8c0248a4f068e039c3f4804b0d41024e01586750ce60bbc28f82e9011a01241a380e70fd2012c4c48091014a2132025c51f0a3210741f483e50d66189a024c02b0a621ac2015c6750ce619dc4cf809f0a46147c17482e30092012c4c4844f03de14f429f8963116e0d34014802b03ea1ef43f48153078201d412286930e961a9406c808d01261a1a0f7c0491615012e0248b0b009219d43398677133e1e6c04f85230a3e146429e853f12c622dc1a68307061a00a40fa802b12da001c3de87e90772054c122845700ea1a5c34986f90e961ce435280d9011a10741f283e7131a265c2588f9a8093027c33a86730cee267c02489630a7a1e6c28f85190aba006c29c8317000e012c28389188097027c33a86730cee267c4b1853d004e1e6c17482e305b6012c0f7827903ba14b4121cf8702f107be025802700bf07740d5404b94de2b6c33a867305c60b6c02f40498cea19cc33b899f0f36027c19b804b0036090c29f88b70092001a037c4070825012633a86730f360bbc28f851905d20b8c03785070112038c0f78229083a01243f4406f85d219d433982ef0a3e144416d806e8d2b2624048884c84870cdc4e6406f828a090c33a86731122009c062806f12520c6c0b9806c80bf2ad413a825d12a1012e33a86730cee267c04f82ed05d2065c45b853f0ab9009e33a86730cee267c04f82ed05d2009c025805f0302286c29e853f12c622dc11fc337032d060633c8677066a3f6202fc0270cea19cc33b899f05de148c176805f0d0608fc0c087bd01020cfc3674181934a027c334853b0d7a060401b86950d951af60258a230e4a002c4d8468191aa0c0a02fca0f144619d4339851f0a32017c50c41818cea19cc511804b0e4a009c3cd86790cee0bbc28f851905d214bc2aa833f000e021c44b80e5083206022c9c6750ce60bbc28f851905d20b8c11780e70e4a108c48387e9149e024c4c4455d968e2a4c33a867305d20b8c1138adb0432241a229c1cf07121612121c0e50fd108fe5118a1b0bfe289a037c6750ce6031c4c6404b80de19d43398677133e0bbc28f82e901ca1fa422b8245009502d64df89d50cea19cc28f85191396017e20c83ff1311012e04f86730cea148c17682ef00de02043de81f702a6017c04682db01ae036435387370e9a02d429d896b0a72012c2c4823f012a07a211fc5890a4614442c98f51075d02d604f86730cea148c17682ef00de020435e406f8cea19cc33b899f013e01bc29f8187116d025629b8f3c80df009c037833f143501be02f801702ba19d43398677133e027c4b1853d0aba01bc0c3803080df01bc33a867312c6017c00b879b05de148c176807f047e025429c8017062e0c5402680b502e1025604f86750ce619dc4cf853d0a3e14645798419012a262211fc6750ce6017c00b879b1e61025604f86750ce619dc4cf853d0f360ffc7988b3280df19e433b8fd280bf057401386750ce619dc4cf879b013e0bbc29182ed05d20b8c02f87bd010201fc006806f12c614f42ae82430a720c540268077845205c2037c6750ce619dc4cf809f066e0cfc0148243116e14fc5a3405f804e19d43398677133e027c177851f0a320b8c02f8077026a21340378337067e108c1218989168e293c4fa80950a7e00e448388b702ca230a037c2ef00be0034037851f047d01de04f83c103ee054c33a86730cee267c01b80770d2e1be4385868112c614f4229832c8d03009c19b8a23048719d43398677133e147c28c842313120ba417185c280bf009c33a86730cee267c28f851905d20b8c34080370026090c4b1805f149e07bc19a84230d4326242e1c5c30d0f08a448341ef949e19d43398677133e147c28c82e905c607bc11489070b86262420e86838b763c8202fc6750ce600dc121896305de0ba428f80e70fd201bc0138677133e027c28c80a5109a02444c48423066a017c35042438ce619d417782e90a3e039c3f48677133e027c12189d50b4e26ca340c6730cea0bbc174851f01ce1fa404f851905c604d44d9884d0122023c4c48907084614e44d680390076230c4b68165060e22dc7d78680804f009c4e1450186f2015a121c457078207dc0a9853d00ee0cbc34b86f90e15029633a86730f360bbc28f851905d20b8c04680e702621fa400380891f1608a4024c9890126241a013c6750ce619dc4cf879b013e0bbc291851f0a32144417182db004e14ec29e853f12c622dc0fa8349005600a401187e90f7a091422b83c100923f5404681491122031c4c6843f13be1a0c02fc08d0cea19cc17482e3109a02440478989120e0c1c117816500bd))) (q (q (ReplayFast.packedGroup 6 0x208e19a83209013117430647e98432083a3f3c07900611ef6118817b02ed1eee2ff85c88f3708cc3af413f82f205d409f8271849208e2135c26b04e11e6610d820e8f270f3c040427184e20bc23c2c22302e11de6314852c8eef134c15080e48cbf197c2d0477383b21dc60c181748edb08c40bc476b82ea05ec0af476982f605d23b3c1e702e91d9610b87508ebf100c10d8f608ebb100439d475384321d46796820e8e970ffc1ed4749864a0c7a3a1c71f07b51cee7a483da8e730214091810e8e6f11f41ef472d8b5a1be63f1872e8de3053c7cb46c98cda1b22228c4510de11bae0a788988417002c10540d98cda0362335c66f0f25196e33b8f9c8aa719dc2a946078cde181a302c66f0c09047e0a7811e8243053c09046598cd6196232bc66b0cb5054e335865680e3054c038407382a601ca2d7c6710b5d192e336864a8c9319b432445ad8ce216b236bc6f90dad1aee39b86ba8dc71bac37146af8dd61aba34fc6eb0d3d1ab639686ac8d3b1cb434e468d8e5a1a32388c74b0e211c1e3b487068e4f1de439347358e861d4a34dc7430d351a2e3ae868a8deb1dcc37a47338ee61cea398c7710ea1142639c85088e5f1ccc284472b8e621422394c72f0a11138e39484e28deb1cac27142d18dea0b42379c6f305a11c961798f24827b053409e407582a601d2186c04f06190bbe0ad82ee826b056c09a4501802a140205ac2f301691b2e0a986ca815719c4055470b85e63eca37dc2f31f091bde1798f728ddb093c7b64221802e0882041c15b010502060ad80808263055c098431585e60c5203fc15b00fd04be0ab812e825b055c096413382ae04ca1afc2f706bd05260aa8148828b05540a245b78cf216da189c2f306250c66179831887ef0be41fb43f585f20fd21f9c2f907e50c46179831086430bd4190431f85ea0c7a1fcc2f907f10fee17c83fa81c3056407040e382b2038a1aec2f706b90d8617b83608c2319dc30846678ce6199a307c6770c1d183633b860c8c1719dc30546098cee18220a1c1550285051e0aa81468ccb19cc33246638ce6198a328c6750ca107d60ad81f48057056401546df898e3e4a35ec29d0e691ae60298aaa8d6f0b442848f7d0ded1ace093810e8d631bb416846a785a21be437b46a580f20162191c2f5074e0c8a351c2f91ed51a862de8f6a8d2f0b3c11745958462084a029cf170cea19cc58780530d4216f431c849b0d450fa612a81ad0351014e33b86730a3e144435083e90d2e14442918f1707622c3c28f8b17087a014c2c6c5950b1a027a351c56116091a8678b8b0f0abe2c7a34bc1dd02ea05ec3498231159a017c0d38255035a084c36f87430d8602540af8a8887d316e478c405385d20b6c11c80530cee19cc1f44695838606a2349c1dd02f118862a086208d13157c2b28b2887a719e433a83d30c351a1e13980e78cea19cc07345d38cea19cc25085b90c71014e33b86730d0e174c02946878b9e175448a46858bfe176a1b1c49d06c519ee33a8673093618e2334c7430ebd0fa61f48970889f19dc22786208c4f19dc339809f132a14fc45646038a32144425485c38112128a1d9c3b3069a19d402983b30c3224822d3c65502d1164e33c8675013e263c30c893e8abb29cc52580f713e112e653e8a5501ee27ea227c53f125d0fa648985d112dd0f561e586790cee0ef430c8621128e150c49643bd8cf219dc33a83bc879719dc339809f114a0f2c2a0896087a70d6c2bf40278c3a188c01343cb8cee19cc45288b4877b2664457854312b50ece33a80531216185c486434d8c4a187c01343178a32147c21182e905c608bc33b8a41164e2cbc5768a8d165a087420285ff11e50c36058829d01c90bbe101807e8417036c05e41f587aa082c04041ef8796130c293413587a601fa08ec67504a21832072c157026903661468648818312cc33684db029a0a0c30f80f1054e0ecc32440bb8182000405d402b849600aa05ac5350629029600b8f8e8127054c01d84bd0241012e0a7828900720482024c219043a34ea015c45f01c5009e339867500561fa41de86730cea00ac3f48027009601243cd82ef0a220b6c0058007010a05140ee8175004a0192015c04b0cea19cc33b899f0f36027c33482ef0a220b6c0a8824508ae00ac06c86a70d461cdc3b4876d0d22024c0058007010e02140a288910cf61734302853d0a7e258c45b81f500521ef41e08074805700ac33a867305de147c28c82e3011a108c05281350d29012e33986750a460bb4177804b01061ef40a9802b0cee267c334851f05d203943f4824508ae25ac29d80b50ed21d9c3518607137e036404685a6816b19cc33a852305da0bbc02580830f7a00ac4b5853b013e19a435b404b805619d4339879b0096029400380870169012602480a5009619d4339879b05de144417182db1fca047400340a58096009c33a86730f36027c177851905c607bc03c80070f7a02940a981f7078201d4426868f02623e547f180ff0f0a03a44a88891132e1ae415384db027907be17482e30ce619d428f802b0a32108c4c48677133e170c4ea404b8056002400980110b25012601586750ce60bb417180490096003400581cf0e4a230c54c89f5035e2af2025c6750ce61e6c177851105c60b6c0038fb1109a012c052811d810e09d40a2895111220da433d80e78b72) (ReplayFast.packedGroup 6 0x66c33c86750ce616142bf81a10a5218ea209c19b0cf219d43398639082614a47ac458f80a6260c57c835f113e3e641b2846f093610941808b3b0cfa1bfa0cdcfd70b1e066c4c68b4a8337163c34489830bf226247eb86770ce626440cd85970e462ae45a687690d0617cc59b842507fe0f6c38b8f2b1e46169c0af47238336163c34485f90cea19cc17185630abe2b0456287230c76174c7b345a793223f5c4c486891306163c0cd85970cf219d417682e905c60b6c0d681af0b0a0d941bf830513ee0ffc34189188337163c34489831fae066c2cbc98b15e9066e4c885a70a5e163c34489830bf226247eb859715722d143b485ff0cee19d4339851f0a32159c5a78639093611bc59b841907fe23244d9819b0d8a057a2cbc5a70a5e163c34489830bf219dc33a86730a3e14642b1855f158a2ad431c849b0bfe106455983ff130e165c464499193120bd42fc896f0b1e3f5c54b856314fd169e2fc80b31311163e34489830bf2262417a82ed05d20b8c16d80950a5a069c2bd83611362163c5418a990b4e1dae2af8a9e8b4f11bc0d5825509362a045488179136608c437082128b1f1a244c482f50bf214b40d3857b06be163c1ce8a228b1f262434482f50bf214b40d3857b06be0d8423781ad0356095429789830b1e2bcc3b4815f0d821ccc3ad85a7064205e421282310d0a2bec3418af11e722b222d3c6770ce60c9418d85490be617fc57d458f93121a2417a85f90a5a069c2bd836103560b8c16d899113621a244c482f50bf214b40d3857b06c2260c28f8519083211bc0d381ad0ed60ffc4d986c502c608542d385970b1e027a2d3c6770cea169a3b5c1a7035a270c3b549b38e3e1c044d949c38d863c9c0d58255137f3ca456c43d987fe0f624d8c68913120bd42fc852d034e15ec1b0846f035a06ac04a89831fae2bd454b8b4b0ed2057c36287010e3e26c459b89b387fe0c0c46183d893630b8c16d89918936127413c46898bf2262417a8fd70cf219d42918519132202542968535134e0e242c281ad0d1227c45948af5152e2d2c1b3876902be1b143808305080a0ffc4e88a4b166e26b60058f308d1326242fc89911fae26b44d28688935b06ac0bc86750ce6146428882e905c60b6c13c82390c721a0c25249a78386069a4cec107000d26464ba899092df14dc29648a788961caa3b6c8c30a9117e633c86750a5215fc3b685f906ee25d44c485f9030214a433a867902ea05e42c082ed05d206f40cb8337133917e63b685f9114e158457648a7931205d42fc86790cea14a42bf85230a3e1464288837f114e25ba344c5610d122cc24d2c2730355267e1ff8405148917e629486750cf215fc2fc837f05f616040d68365131205d4453899f037a05e4465832102f60c9418087031eae057c502499f8a46147c17682e3039e061c17e8179069e267619088cb8bde25a2453c39d00d2229c18f48c5843217fc1ff88f28b4f232446585c11189051e16d8511028e19cc5158a270b4e28024ccc441153517e67eb898905f614a433a86790afe148c28c83890b0201340e5876d035a144452385f9075e26647cc45f985ea144416d8065028a3f942fc89998bde05e22fcc6770ce617e4118856115aa2a343b28a408edb3f5c4c485290cea19e42bf89991652260c57a876d15ba0d940bc899d169a1a0c2dc8b37169e2d2c4cdc3ff1335267617482db1fd1266e18287030dfe1b8c38e8213069a0f724ccca471fae16e42b28b4e932f18647a0499585c60b6c13b49919fae2ae42b48b2888a719e433a85230a320bb41718452931f0dfc1af434b9306014c33c86770cea148c28f82ed05c614bc2aa85810afe155c1a5837f032a073a4c6c563157926267eb8989161d262e2b18aa69313158c35c49838a6a3d422cfc2f502ba19e433a83650b0a147c17682e905c605ec4ea81750b3e260c03081dd039e00240038057005a0274071498382ea05dc11886790cea0d942c281ad0a460bb416d8983165a0e6c2bf81e90a52070c17789890016293c3b28ae0931319dc33982e905b600c418d85f30471260e291851106a20ebc78b89778ad22af22cfc17b02ea0bd433c867506ca161433982ed05b60c7c4bb835f165a167c4fa81c30b4207a24bbc36512ee0d7c59649778a3e0bec291834f06ca144416d859f13ea3e9c03c805700ce001c07d81448b3f0d941b38af90a6a3e82099c59f0ccd04be0978133053202f24b9c19102ed25c60f481fb02ed25be5068a0f0a4d25b62de849f01120fe22a3c5ff0a8d25ae192855892cf0624483817702de091c4b1c2bb0471257622586ee92b708c40bb4951831205da4a7c49f011222624a5c18702e9251e1198212928b0be47d2492f852e07e417849298c86171a490c31f08b6110248cc9ef13da0bc248aca6b14d20bc2330c1e50cc1244e2ff85488b8f17fc2e3490d878e0c7a483c18902e92406089804091ab11bc1ee479b885a1e6a467c42507b523361ed88c3864a10941904837868e20da460c5bd07f20fdc2188486916f0e4c42548b5857607a2458c2330ec922be126860c915b0cdc190449391460fe2243c4870926149a452c08707f1228e0008318913316f41fd41d983b206340ba48978216055c09385269123100c1ed488f84661fa2426c2450d6d212e198831e90930cd418f4837801e1bda3a1c7430ec1)) (q (ReplayFast.packedGroup 6 0xd244a28009089e26e412f89da889f19e4227892c8b1f008433b86750ce60b8c16d825504ee09d42dc86390be617d4237849f084a08c479c858f16450c2e01082ed05d20b8c16d8ad50ad23da2013c0270616164c2e945d5866e07741d7831e8ba7066c1eb81dd00a60084291851f0a2226622c9cf1706170c2c2b485611572066c0f38a088b1b10b43424027804e16345a980270b1a0c2c2c9859f8ad22b122c9c0270b1a025454f8b550bfe0ba41718ae5044e086433b867911fe19cc48280210336148c2888f1703ba2d3c1d7859111d11636185867705d20b8c2c68b3f167617fc2b48ab300a6025425c8a91044e2b6410c88df066e272a2c7c56915651636185858d0ad22af478b8561169516362de82f90b1a16f433986750c760b8c16d8639093e09d22c6c6730cea18ec12a896f0b2e14b41b285350ac23c5c54b8af515ba0c0438186e31e510c2e010830b004e2cc429d858d16460be42de896f062e021c17c8021061e271a2c6c02115da0f5c25c8aaf07b21574546858f0e063d5c3718ad5004216340ce816304322cb22c7c02106060ffc596458d80423ca459644b98042148c28c85110b2e104c1c484a504e61a52185c021165e19e433a85350b0206b45968ad506162abc04a8a8d04661d4a185c02103320c264ba8b291eb62c141d38a1482fb256c10740278ace009a0a3c4b902f9009e0a3853b0a46147c013805306123dfc185834f00460ba416d80ac861714d41858fa082fb05f41a686268613009c0a386130a7600840cd86790cea148c28f851905d20b6c000858d034216142c08309069e0e242c78055005202b22c7c00100a60bd417182db1f2a09e22c6c0210c26180c30d44b98cf219dc33a84b9069a185c4a4894d0a7e228225cc6750b2612e429f88ab0c32226a25cc6770cea264c30c8940804f008401341478972008433b86750ce615940a38b2e8abb19e433a85370e090f6601086790cea148c28c83891246114a1a5c535033619e433a83d90b0206841a543d98a6a0bd43098021033619e433a85190a2214b42c081a107b2128c1f58320897300847dd443d8cf219d418083650b3e17e42c2434b869a19d4339834a87b319d4339892b12b218644ab43d39532025455e434b9266185c49840278aca2aba010c021004e184c25c41478bfe257c30a8960804f260c2c780210696009c1e9843d0a3e148c1a486770a322c7c5858b17028e17fc20c83d9161110f61e9819b0042009c1a5858f130619e433b86730a3e14642888b1f028e106421e8b0b16122c5c1ff85ff12fe261c4bc85410baa22a40b9891687a7008402983d309731ae42b38b1e87b30ffc4aa43d385c60b6c07385d304e9009e4c18ae90043260c33e802115ea009c04a898a804f260c010867d15ea009c2af8afe86c717fc2eb41478b7a19ea013c58f13060084542867d15ea19e433982e905c6158c2c68aa70b2e104c1ad822715920864473858b11d500862c781470a6e00841b18027063e3e641af889f064a10941b2857b08de0c040d487030dfe0954371871d07b226fc54840278a32260c28f858f06c610640a385370042066c33e855d035a15ec0d0859706c211bc25c83ff13661b141e98163043224ec0138ae48abb19f41ce85191306147c2c783630832051c29b80210a5214bc33c86750b0a0d941ad84130ab91af622083208abb19dc339855d0bea08c435e855f14551af659b8b4f13362b722aec2e905c6089c33b83d30aba157c5a28b37169a231456e455d8cee2d0c5a48b55118a2b9225ccb370abe2d0a1b1c1470a520d8c1ce867b0cfa28ac2af8a1e87a71dac54b4363828e14a433d80210a5e19f44c182f70a46147c4c7831f1f320d7c44f8363064a0d3c1f683650af611bc180800703521bf400582550d5612e42af855c8043051c297858f033619f44c182f70a46147c28882ed05b607a41ce831f1f320d7c44f8325069e10941b2846f06021bfc38e83d907a60d8c1f68145000e008403343d3966e158c5594147833619f44c182f70a46147c28882ed05b6051c1e9809512de07a41ce82fd063e3e641a7818702ee17bc22043d38b1e051c1e986790cea16042bf837f06ca0bb417181cf0abe1af41808305064a0ffc18f8b4306b6104a35ec6bd0b1e19d433c857f0b0206b41e9814705c60dfc17681cf0abe1c0c37f8f570e3a058c10c8ae515b20ffc46a84128d7b163c33a86790afe0d942c083d3028e0b8c1bf82ed039e157c17482db15223dc41ff8413060a0d6c37f8f990e3a233a0a3c3d30cf219d42c081ad0afe0dfc1b2858f03360bdc17682e31192073c0d0852d0b7a1da41ce835b028e0c84192855f153e2b9410c8fab0601051e2de86830a220b6c1f7814902221af40a343d38cf219d42c081ad0afe0dfc1b2858f033619f417b82ed05c61c8c46481cf152e068429685bd169e2b7410c81630d8a1c0418083d30e9123260cd867d05ee0bb416d809512de07a41ce87699f320fac44f47238cfa19d433c857f06ca163c59b83ff060a1bfc38e867d166e0f6c2128f99073a287a344c2191e6919f633c8673073616822c7c58f0d121c8c1cd867c8e47163c029856715791a262c78f5b0cfb157c5a545f9835a057a2d3c2f70a59163e5a986790ce6163c55e8563169616841d08a228b1f014c209859706b60c7c192858e8b2f) (ReplayFast.packedGroup 6 0x22ba33bc45907c211022a9c2530aa5047e25f844b0da21b4c324811f04c606c233ac4ed057e17c4331467386ee0d7a235c46b01c5189e005800901c9188635d813c8c3714cc0b546038686156a2fcc0dd068a00ba2ebc49b06c117560ef89a68ba7130c26483f88b3f017402b82030101165e0c8823502ed0086010892e8b1f008444b455d80422302243c021090d09ae010826a83df00840f7454980423e02293c0211f190bc60108f9084fb0084293427b80420bc2116c27b05a609f2115c22d05ba08aa2a0c5b70a4707fc28fc1b9034d146601081a702ea05e40dc824905e10d361a6888a8a2303b441a44b98e3e1d52229c9270605113e0d681a6887b0ffc39d44138b7a14b2203c83b110603ac49b43d98112127c08543d58fda215c077885287a701e401743cb84e606a21dec11f0d963f0c35a43b382f615221b4c7330eb615243de85da869b250c075884686970024352431788fa0f72185c54306010c261ff830285db3c9c10740bf8022048c04280be85d312741b042e390e6219c06687d085b7185c43e420d86f20d7a0cdc701060506062e68658813f006418a4095801a061c019406f801a0eca029c14f051200fc7bc402780122512010c6790cea148c28c819b0042009c192818100de2c9c10682e31662014c2bf8581038606841c4834b07960b6c1ea86190c41014e037802105c62cc40c08b27004e19dc33a86730a3e146429a8aed165a014c591841907fe025404f853d130a185c4c3409f8cf219d404f86171301025603780210a6a2bb4596805316460ffc28c851f08320b8c28884a303022c9c01386790cee25f429e897a80a70834029802100de060429a89c7012a0bd434189ad062d0b8e106805305ea02540378181004219d433985230a3214442cb841306160b8c31d852d04e614d4252838906560c5a171c02100de0834209830b165e2b5404a8a8d03022c9c013867705d20b8c2de8b2d044e12e42ff821906963c5444a420d804201bc18440e785e63d4a037c20d01ce0f4c03783a70ad228220a3c5b90881039e78b806f80de14d41068027064a066c19085110cf219d4339851f0ad215842b2858115722d3c0d0841301ce18ec1f5844080df148c10683d3004214441d7819b03ba083401082f500de001c0a38453001215a44dc42db864a19dc33a83bd0a8214f4459406f80de051e2ae83d880df0834013832506420ba40c082ed069a065c0bb88cb00020bd433a867300de051c31c899d0c75051e174818105da0d340cb80210c0626540a3406f841a25a4341808b0302008428c851105c60b6c04384a504ea01bc0a3c569156a051c562434d800208340cd8027064a0c841e98523004214441d7806105ea060428f851905da0ba417182db006200bc0b9818701c6114c7f28087094a110413a806f06d215a455a834d1ed10f4e3a480268767061c0b6420d8ad208347ad80530ac22ae2106c0210a4614447e54181804e0c9436740278cf219d417682e3041a14d4013818100a616042bf83851f910bfe10e8160804f009c5a38021004e2c9c17f8f5b0ac22d1217fc02705fe0254549820d0a6a3e8433c86750b0206b41b2838b07a61c3479583b287a7008459383590aca11bc2098b488767058c10c8ada85ff009c17f42fd835e3e8a106c0270042083417e8b270ad22ad217fcab5004215a459342fd8f660d9410682fd0a5e19e433b855702f6008433a8581035a0ecc17f890f0ad22a321d9caed0ad22a9a17fc90f14fd083601086790cea148c28c820d0a5e16042bf823f83860e22106c02700422c9c2b08f171689009e010819b0cf219dc33a86730a461464013820d00a61a0c185841305fe1a5411f83b3071215fc29485f30bea10940b9814716622d0c57f89fb07fe0d9c1808f4707b50ece11f820d05fe0084013830b0826014c04a853b0696051c572844f066e276a1a5c09500a600840cd85230a220bb417481971e2e175211fc20d05fe1a5401080270616104c02980950a76148c28c82ed05d20ecc1c48b53069608fc0a343b3833619e433b86750ce615fc2948b53076617d217fc20d0042009c185841305c60b6c13c80270ce619dc33c8675041a066c0d085810a5217cc21280210b0a148c28c85350712014c1b2868305ea3f9417f8ad915922b844cf873a85ff0084013820d00a61a0c0cd81a10ce619dc33c86750b0214a42f984250bea08c417a85850a46146429a83891fca101c29d836504aa0c2c209819904261b8436c87011e560bfc1e9843d15f10bfe2c78af1133e0bfa2c7cf390ebe11ec52a440795aa2cb4591875f14810c2e02986830a32144425186870949083601380210616163c1068aaf01ce00842b38b30841b009c185858f01ce066c203820d069a167c1d9c173028d0d362c780e70cf219dc33a86730bea14a42dd85810b3e051c3768977069a159c559434d8cee19d423d85d7128217044a1420d880e009c185858f01ce19e433b86750ce63ed42e985f50a5216ec2c0859f04be0d341d98ab3041a175c37681468baf19dc33a867311f223ec4cb88fc8ba7066c0b9830b004e163c0738407028e167a2c9c1ad0ea5113e33c867705d20b8c1138a9f0432237c449853f11b9101e013830b0b1e039c29d8021033619dc33985230a3e146428884a3080e0be434185bb0bea05cc296853507b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee429485bd0b72245453c861f131a20e4216832507b61c641b48a6d066a298a1b4c5ff06d120e61fe84030e1628b230fc5210dd205540ab810d0486299c3cb87b90b7a29d4309851b14c210641b388a5126a259441c88810502136c2b4861e8f2f29d4290851b05e60be4530841906ce22943cb47b98dd218fc0aa8157021a090c5338a750a420b9c0ad8a7114f218347b5852d14da14d42bc85ff14c20d9c45e87b9007220f2538c6e90c8205540ab810d0486299c32e856114e1090e121836094fb0d240174a6f85b20b9c11c424385ee1ba4537824314ef18fc539864084870b9c16c824294df1ba40aa8157021a0ddc530836514ea229418286ff0e6a0bdc537889e94e715dc3bc4a6f82aa055c08686e914ea298445285210a360b640ac8a6b0c8615dc2e582150ef219042de8a5d0832086c05d8a2c94d718fc31e85b90265229617382e105d60b641fe83ff080a245451685bd1149297e29785b11ed6296c314857e8dd305540ab810d0dd2296452f81df02aa055c0868a710abe29ea52fc15502ae043437481ab14b1296e2d885a294ab0e8444f4a5183ee16b2396c1f707821cb2426c4571099293e32a85dc911b0dfc1b046e982aa055c086856714f506560ca816c8c43077c0ba461f854e1884374826485b70b6c30f861911190b6e16d8874943f1aa44888a1e9497144c29283ab08722c82523c139078207dc35b82d102361b943654a4582720a3425f83c103ee115c12281370d6d0aae0aa887502ae0ac415581690bce242a511cfcf0dca11545114a418a420554120855310a128e629082e70f0e28c632c85cd0c19179629082e70bca1832515c15502ae0a8c15488690bce05a2513c521115d179e29085e7115d288e1df8a1f923e04540394a1b82aa055c07880ef0c3e201a50cc15b02aa1eac0fb8876942b05540ab887901da20ca288c15502ae1442423c15b02aa1eac1e083b510ee1664437484582aa055c0ac87c301da1f4212bc15b0296055c0ac882f108e21143d387cb1086095c12d866d048a07dc1e086a70e9e16b2444c84501d62222507c0eb097e222a3eac15502ae05643ea80eb0f9528260aa81570c4a18641a6487b82aa055c30b85118a2221ea502c0a101c528061bc8015041a0d844aa8549062911ae0c981770066156c125846a93f7126c2eb83f3099227de4b0827c92bf0c7c7cc8325084a257a4fac9f11a46100470349f187fe100c68b49ef835e057a496c9d1125927b60ee817493bf13bc0a2425184a21842101c2030105276e1bb836093ab07840d549d186420f147cc499b87360d7c4cd85a4939b16e4320497792ee11fc7bb49cb86c20f0c44f49c7801e0c4a4e1c00101fa017244cc21707d3058c1f482108d4b0f0c2de85d30b7a226435283f8937f10041ee49b988723e624d9c1af1e66058c34d86c2936319cc273836081b7036c01649ad866a14c42ac499f8002015a4cec65d0b41266e2ba81a693330c9418f89e8932f00244d7499582b60564004802e932710b479c499187fe29324c6c5210a360c4418a80190839262e290815b0a4a05640168035001e0d224c4c15b02aa0e740334987893a27fa4c2c15b02aa055c000805706b6019a4c1cf2d042126060088056827b1384158813c92ff056c0ac817b006a26aa4bec09107b525ee1bf85850c660d82493c18f124e00d248bc3c9122d037e0c780df0069093e127824702ed25e600981cb02e125de23f83de92eb0cfc18f4447848e14dc0b74443888e1434221496988fe0f724b0c46108b20c820e4c50b0a2e0eba0e2c1c9038a09ea4afc3db12b73d1c181495983c6019415e817892af1c0439f4955873a0d7a486c3d1121a16da4a6c31f1f32116c1a741ff83fe1b4c1e8831e92930e841af493b8d3e1c0a499c00d030e01bc4a5877302de079404a802089a7134c0984931830e0034299890702de01bc497c1770576091c0104095801a249c0168135012924b61a78320924f092c0bb48f983a6068447c41b5835206ac0dd81b503b609ea491c189049a05da47cc189034e06a44a8861b03b6091c47c491783fa018403f490585760acc0d548ff858604ca278c4f1057e198a47ec35f053f227c18f8f9909ca0a7a47dc1bd0a6e161a47cc28f04f523ae0d481a702da05c4475828f056a07ec13d48eb82e2093c0b644b989721eea1e8c3d10b6d237e006818711bd23a60f3817891cf132413e48df82da0a5c0b748dd837606a246ac4f10cc904ce2788132919f139c27583fa9197077444ac89500bd232624d8898918b06ac14881a69183077c0d340e581ca134c086473d832605d2334c6690e790a7e22d81ee81cb09cc31e81a9021a044414f80850d2a0392459c24d0c2122ae0e088a984d206a2080c1c30d2a016c02c82930202004409848a186ea0ccc13e4897835622560ba81a70566092441d4893835620ec0d3487d857a13bc0a44857856e0522429c1df035513d627984f50b5120ee100829104f520d620283028f6706242ad476b82b60564006818700591da60ad81550e93077403247239e8e0f72386c27702111c161b280568ddb16042c1829b099e1942369c3c70b3a07fc2db46d18b021b3e1e685b68d77077c0bc46b989de050a352c45909d609f2343c65d0be51a0e03c8009069619f602b829d026119ee12688af0c22178c7b546798bd2) (ReplayFast.packedGroup 6 0x19b40aa8801054e05643e5810d0a420b9c0a586490eea1e043c186a70476091441084090bce05a42708a308127055c025882f02aa200415381590f96056c3d3810d0a42052c28284ff07760f041da84070c3e20fc2ba8571069a204c04886490f021a9c120823b048a203441084090a9e22ca048c10d0a2605540ab82d90c261864038c1690b321992025c10d02b6055402587d501d61ebc049811b01220b1c12d8a2b0812115c08e834d141e03643bd877d1fbe3f0c48f811500e10476086804b01d6024c08d8091145610240aa8157055205a4152885b054621a412c815b0f5e0a0408e861f078204ec1ea857d110600ec08f81210e99047e0ad81550f5e0f042d7853f023d04ee1e0803903621b54090c6e500e5047e0b98850823b05543c7851305b215ac2cd86651ede199a08dc15b02aa043402580eb0f5e055c338866d0c3e222c2b885731106016c01d89a28127056c0aa810d009603ac3d7851302ae0b640f881ed03ee0f5442d861f0ae6024c2cd81198cca199c08bc5b90c7d024e0ad8155021a012c07587af03ee187c0ab81f107aa15d4441803b0ae60d3431e82db13f21a54561825d15c502460aa810d009603ac14087d50296055c170851b012213e4226845708aa2214204887f0bca29040b486a71472184c3288a0881230554086804b01d61f540ab80910476091411e8869081221942f3816901260d34507863d141203643bf87750f06045c26e88850bd2289a08bc15b02aa043402580eb0f5e052c38983c10cb2187c2e6860e81271484170851b023a273432840918296012c14086ef01261a9c3c086f30fc63f0c0ad8155021a03ac3d7851302ae0b64048807309ee00e401d83d5080e15f42ba834d0c3e1924528861305b61624332409382b60554086804b01d61ebc140815707760f04203861f0ae215d41a683d50072047a048c6f30d6e3f0c08d8072809705643f281190812115c3378091022e056c3db815510ea04340a5804b127e04dc523404b82aa21d43ca810d0a26055c29282eb05b2012c15882ad02d2231c2cd85b7011f199433385b91ed5012e0ac87e50232102422b866f0122012c08b815b0f6e052c0ab852505d6048429d85b7011e1a9c0498781117600e44f9805b0ae20d3425f864a811f05643f281190812115c337804b022e056c3db815510ea04340a5815703e207b445d88c7011e15d42cd834d126e05a425f864b0776138445341218cde1b2430389430ede15cc35381f111750466048804b022e056c3db8159021a1484173814b055626a4308853b043e24fc32d854d006a274a048c1590fca0914204823b04861e54290867a809705643f287950a42012c11d8245048619ec204404b85c2146c08c89430ca205643f287950a42012c04680911272108c20e85350825012e0ad87b7024222ec0f8811702b21f94086814b0276140c27e84570096102425b82ab05a104ee0ad87b7024222ec01c81f102b21f9409d84ff1fa904ee0ad87b702b21f9409088bb0072045c0f5411982b61edc09088bb007207c40ac87e502aa21d408681190812091409d808d026e1baa09dc119081216fc49c85c111b605643f282450276056c3db8121117600e40f88117021a148417382e10a3608bc211815d060e06cc4958a230da904660ad87b7024222ec0f88119127e19b408b81590fca043429082e702961844155865b0a9a226c495824114460b4209dc15b0f6e048445d81f1023224fc01c852105ce055c49b805b02761024308865b0a9a25fc44d413b82b61edc1dd8121117600e40f8811702b21f940aa8875021a148417382e10a3617042df8457048a236c49c813b011a08bc211815d05f60db209dc4bf0cda1bac09d86f08243045c0ad87b702b21f940aa8875021a148417382e1011e0d3433684bf012607cc0fb889b127e196c2ba8409126e170422b83bb0076236c0b2822f011a04e43784093811e0d340ad87b7023224fc2ba8937077600ec0498fc300e5024e0ad87b7011e0d3408c893f0aea24dc01d811702b21f9417382e10d6a024c143808d0452236a08cc4bf0cda045c0ad87b702b21f940aa8875021a1484173814b02ae29141e084090c220aac29d80ab0e9a1d3c3f186e50d4e195411d889b0486154c2f3892b02d21154270872e811f045c0ad87b702b21f942b9857d127e24dc01d84bd02321ad4090808d04a2023c46d425185ce0b84114411982b61edc7e186ca822f043416582cd051204641428117051a22ec46d89430ae624fc0ad87b7078205643f2852100e63f5437284570e9a10242d7853b04a1087e0fb83c1043d1ba61e086f90155187e0aa8157108603ac443460f82aa055c086851305b2198c0b4852105ce183c0ad81590b62153c2a680350c3d1956120807302321a9a30fc9d913ae19544e74409821a10244a0434d821a05540ab834c8c0306f40d2440982aa055c4444243821a05540ab890b10ce03b440e410d82aa055c086824313c21a5452c888d0ad2299a121c6e90a42144c292851b006e090c30f838905e629dc2de85b9088205540ab810d0dd229d401b82430c3e149428d838905e629dc52e82d905c20b9c17585bd122a16e453c85210c1a10b40ac823304721d7c48e8909103e1f8448d82450c020a0425a84088c3f05540ab810d0486299c3748a7505ce0b8417582d90f2e)) (q (ReplayFast.packedGroup 6 0x52c2928075096212bc3fc87fd0ae215f440183d503ee09fc10f86a70a7614f43c387f70cae196418385910b9e0d243fd831b0ffd01d6086804b00e203bc078807305521364312806b02aa05640ab87bf08ae19bc173814b05b21ca43c186590b9a174411c87f280e7055c0ad81550f460eec1e087f90ae2200a038c10d009601cc04780ed02ae12c441384af105601c4418806b108a056c0ab87a5078207dc12284570a42146c03a86910dca3f7c3a6891f0156023429e8423060e2092039c15b02ae012c086808f01da1e940388831078207dc26d806b108a115c337814b01b101c60ad81570096043404780ed0f4a136c0358845048a115c337851302aa052c16c811b00e2202c04985090e262444354877f022e20440f88073104e15c407585111026184c30b86b702d20ab4332859b1029045e08d8157108a091422b82e705c215cc288866b10320594117808d123d01ce0ad81570f4a07c401e807281d7046c0ab85750ae2204c32485108127012c086808f01da055c038880b02b61e940358845048a19bc0aa83bb076a0efc4138829104a15d42a8881101d607c40b482b1023a024a038c10d009603b408d815b02ae1e9426d806b108a091422b866f0a2605540a582d9022e0eec1da8827105215c4288811f0c26185c038411f81da055c0ad87a50296136c08d811703e604dc049411b82ae12cc25885110ae2209a08bc1f301b3142448880748127056c0ab87a5029613fc1dd88270aea15c440985110d4e1e04324408f80d604340258845048a115c290815b02aa055c28d87ab0fea12d40478169023e04741dd83c110da21dc2ba857107aa18f4144803913f211440f58385090221c2047c155011e213c0ad87ab00d6012c086851305b2024c1dd83c1108e21b443b86670cca15c408b4093908a05540ad87ab03e6055c3fa84b50f1a091422b866f02960b8428d8a1f0f021d3c284847909ae036443785110ca218a404888771ed603aa048c53f0155023e0aa878d02b61eac08681570a4a0bac0488a1903e207b41ea88590aea21b41dd811f011e166c2db4091809605540ab87f5096a056c3d5806b021a211412284570cde052c048816909b2024c435811b023a047c1dd83c1076a21b443b886f0aea15c436983d50a2221641448649055e257208fc10d009605540ab8169023a13643fa84b500d6211422b866f0a42144c173814b05c2146c16c81590e261dfc06c85110ca2273432085bd04721104171411d85c2146c309865110f5046e0aa815b0f56052c29d85510239024e1df80928123012c0aa81570fea12d43c6815b0f5601ac0868845048a115c337814b0122046c29d808f023b1ba443b408f8a260b642d8808e823705540ab87f502b61eac0a5852505d6046c43b85b7108e024a08dc14b0782024e50f8508812305543c6810d00962114035851305b213ec23b847509ae13544378873012603ac43b811b0cce199452585eb012218fa08dc15502ae1fd40ad87ab048a115c2c48a51143e1d3a075c52505d616642db409382aa135443984fb0f1a144c16c853b012616bc43b85b10cce17ac7b540938a76055426b886f08f2055c3fa84b50f1a211412284570a260b8428d82d90e8a1d1c2258f7b01b2181428885cd0ca229cc0998a5f0ccd01ae086804b00d603bc0ac815501da21e43c6852105ce18343088f6b0bc61784171406b8096043429082e702b6055c049861100d603ac42287a502360f041df88310a9a209208dc15b02ae1e9440581f300ea056c0ab87a5101607cc12081550fea136c17385210c2214ec0a5851b02b21a4437289111fbe1c1c3a685af1062153401a8825134211541978509123e0bec257808d084620aa075c2e70a42012c308853b021a056c0aa815702b203c43d187bf0fd609040f9811b100615343fb80eb0d9a05fa075c15702b605543d183bf01d5046e0aa815902ae043402580f10f7e056c3d181f3048202ac3a783e302fd01ae086804b01260b9c29086110a7601ac08e815b02ae1e9408d8830823b0b9c290804b0c2214ec086815b02aa055c07887a31006046e0fb83c101561d34075c6e500e9024e0aa8157142a03c4402406b8a420b9c0ab806b0cb620ca035c04b021a1484173815502ae03c432d88048097012c035815702b61e9c0f9880d03da205c0aa880102b21f2c062817310410246539836080d701ac170851b0122184c32840918122055c0258155100205643e582e705b2031411c88208123055c0ad804b0f4e024c03a868f0f0620bc0aa8801054e05643e5810d0b9a031406381391042210432c85f102d101ae0498157009620bc086815510020a9c0ad87a701d613dc035809102d201d4347811b0f06060208dc157009620bc1a682830cda055440082a702b21f2c29082e702961b9416882450c1a1022048c15700960d340aa882f050619b40498801054e05643e5815b0f4e052c06288210bce102412286f31f8601d2035c34d02aa055c025815b105e043428982d90c26098c30c8645012205a43328a211576078403540eb82ae012c417834d050619b4049815510020a9c0ac87cb021a052c075861902d2024441f84df018a213441085e708110246309851305b205540ab810d069a012c417861902d2198c33285890f161484173809104ae18442ef8f6a81d7055c025882f0506) (ReplayFast.packedGroup 6 0x108429484d909ae14741d8888d0a5213740db83f689bb1274248814308420f9c47680d110c1135e4468485093a12444c7837f05f612bc26b800109b70f2433e805889b30f8446b8cb7194a097463f44d785f60d2413e8995138112fe06980cd0f9912f63ee80c710c112be1fb84af07f512de35c886085830b040a444b5872616cc2d240b782b2055c05b44b383fa0202210c42118e2085c66044af8982108a256c43704fa2894510888f141512ae218833b064112060b082ed85da1b0a23bc1df118910260e681c704f50efe27385d502020f241d8423d877e08f4204447584aa097434a8ca8881314bc228840919c5114650b8257131e33c41c685630abe32a42328cf6847b114411e845799d215842b48cfd0baa32ba11ec52f144208f44468cfd0ac6157c6578d0502d2070c34a863308ad1146186852f08ea11dc10c845108f31c0c0becf570dc605f223bccb9080e15842ea8cbe88eb08f41bf898f111a0e3423783dd0e2e113410c8cbf0ac6157c6508cc308cb070c34a854112f5115e11e837f03fe161222ac1df02d1111e22383dc88a30c141818365064a0c8418f8425089a1c5c1ed444d9e561cc40b081630b9605ec0d6864302ea112e3698584888f32e423e8c7a8843086410e8c62883f08640be43bf877e335a204c5610ad233c42ea8ca8877f0c3466e83bf07a9101e65c856919410efe297888d19b211bc1ee87171e563c8c3988303196e08641df816087c71c8c18143d599aa15842b48cdb0baa32921e9c71707833cac791873102c20c0c1dfc5430b910eee23e825d1e7d0ed632e85f4871f1b14370817d82c205ec0be436d8e2e1c84795834d8dc62262186c30d0673324c2b48c8b0baa0cbe2b08c98861b3244183ca0304ae32642b1855f1916327c29781c30d2a269c0e9890d12f50b8e0c9803285b70ce418f42d199360ffc64a42cd8a560caa164ccfd07fe33c2148c43106410a36237828c84871304264836084830ff45108405052106de1f38a1105921214248849d093609f4120840d06fe06dc34a81c3048604c403542cb98d215a463042c9871e0dcc1af42c78a563c6a162c49b0bae1a9444f42b1898209f2157c33f06410ab621c83f68557108428a841e855308640b042a58aca15a4659429182b2055c05d89fc851b3d541b04289835a1d920dfc1bf11510a1e130847f1e710a161be827c8503129c025425b84320966130847f1e7d095e1cd88fc84a331ac2028cf284870b7c148829300d714ac1af806b00b509061208567047a3382120cca5047b0e6c4c7423b86be227c1b2846f1e95087e1ff840118e107de24d888c83e711bc1b2836083db026c7d1811303ab06b402e41b7836e07540d34053897a014a04ac187012907ae3b5893283670cc44504075878601d20d8c249088d06061bb89b082ff00642fc4169912e05e20a5c5310c0504ee0e98770827300241e9413788ca2812099c24b01c5048646588e8823f139433b411d8a661eca08dc5b9113904662dc8686822f077c2d4410d857a277a077c53712f103ae3b5893081b3119c2a940ab88ba19e2049c4cd061902462d88556811f32bc0ef8cfc80eb145c28e83c5083a0c4a039c4ad0a1612aa038c2950c621942035c3c901023c6c03f404b8a2605540ab82d9021a012c03880ef01e201d40b4808f00e613dc27d84d70ff601ac40382830c921df43f1811902ae056c0aa87a30b121664528880280d705540ab810d00ea05a4025807101e203bc047807308ee13ec27b806b02b21efc122815b0f461e24337814b012218a4539852d0ff215e41ea805b007a0dac0d4871513c60964049409185c2146c328408f85c2146c3098651143501ce0aa8157021a01d40b4806b009601c4077815901e21efc22b815b0f4619bc289814b05b2023c16282a50fde03ac03988070c921dfc38983c1076a200c3fd859b14d61992039c06b0cde0434025807101de03c40aa815902ae1efc22b808f058a01d40b482a30fe60a943f780eb01b21b5c12c82c902b61e8c0a580730e5e1f8c05587f9022e0f542b980911005045e01e81b0815705540ab85710156200a075c15502ae1e24170851b096612c440387f914e61942055c15702b605543d18091812205cc3f5408f82aa055c086807502d201ac025807101de056407887bf08ae056c3d187890cde144c16c808f0e9e02ac1ea827f03e2036427f84b30962201c3fc8571100616b42c48a730cc903663c081550296055c284864900e6201a055c15702b605543d1814b015614241dd83c10ff215d440140ab82aa055c055408f80d60434025807101de05540ac815701e21efc122815b0f4619bc0a5809307aa023c055c4b30962201c2be87f8811f04340ab8155009601c4078814b00d619bc077815b0f4605643df824501260f5403a816908ae1e2428982d9011e201c2b9857910061cb42c487790cc9024e13f81f10d4d023e035810d009601c4077815502b2055c07887bf048a115c0ad87a30cde052c14186490d4e1dfc0fb81f10e26200c1ea83bb0aea1fe203ac06b021a012c03880ef02aa05640ab80f10f7e091422b815b0f4619bc0a5862509b20aa403a880709660a0c324877f0f021c4c35383bb078207c43fc88030aea0f5203ac0710552012c26c862500d60434077815502b2055c07887bf048a056c3d1866f0a42))) (q (q (ReplayFast.packedGroup 6 0x7b61ff86808287050c0f6807906fe00041b080ff00ad07b60a18089006e324466e8c6719ae07b414b83791989050e01b828f192233745088c67052e33141bc814303da335a147c37f051d050e106837906c2139c000814285a700dc0218cc8828712141f3814304fa0d144e3428f80f200041b0828f0d050a9e10e840501320a6649d8304851f131c02b41ed88060d8423783dd0e2e1a6479581cd800208740f640af87fe10046a940a3880208ea03dc037052e14d4662406b84f63e24290843e8087010c10a8297049e028c0f880450a5e01ac1158011015e10e4113807b05a60a6414d81cd047205e40bb817b067205843618f27051e0ff405c802500b60e041c384ac851f114c4a9832506ca112c18f40af808a085417d852906423e641fb83fb13a224b419283fd082202bc273827d02b6280c016817b08a504f636c820e814714ac153828f0a56028c06982411fca0b8409e40a3800201ac10a852b045609047f280a3039a01741b2830512a61c0c37f817b0dc61c740bb8231041e111c65d406b849e14ac183806b0d2d0c1e446837f00021b7c12081cd00b90a3e127828f060e0854295822b1fca0ed2147c28f0d291146380871f07cb233418143d599de0ffc67d41d583aa09f41c6835e87a72dcc1ff8b76877f33a41ff8ce2877b227c1af84e50986129a1dacc9505a2324c6458c77077632321b9c39903a9015602a879300b90a5e14b80428657089c14c80b8854b0a9467682d58ace329a165c15702b60152164c24f04f50a5e14b81f10a560a9e167822a80d70dfc16f8299039a01aa14bc1fb052e0f52147c28f044d0a5e10a852f111a11bc6488cdd19ae33641e983dc8483093c11341f5852e0a3c0d441f1810e08aa0c6c529076903b679b83da817f1b7c02e40438a56010c12081f501da0044798824103ea03b41fe80bf05a204f609e818d08ae0044297852907fe08646418cef08ea3ca436d86e10db21d6c3808f2b0e622dcc0b18161035a05ec0bb8175046207c403e82a706423e64192833d0da63e7c18088b30be60d9467a89290b090a9e212868519ea10d421d827c80fb0e0403e805883e300441c3812b00b904f62978257131e0b241c6813d03e10a8612e823d8dc6035410941f18a5e158c2af8caf08ca341209ec3ff08a103b607080d302620bec076857108ae101416540ed81a604c4297845701a604f41fe8529080a31b463480ed047a0fcc212843903e20a16119827f911e09467d48684847b0fb419089d1067a121c2b28c74826314bc12b837f131e223424e8485071a0e6425e827d00020fb4190833d0b3e04c4150829d05be24342c241f5847a15340fa42458ac231ba11ec1f5010e07ea10fc43b075d07ee66e83ff19ad063665d83ff198102b616b82e5031a02b20faccdd080a319a0f8cd03080a31ca0eac373050906de0bc827102e905460c9817682870dcc26d835e827b33042028c6281db2d8c2028b7681c3326c2028c5e81a7087c12840438a5608f419581b7047a0bec29485530aae0ce421080d3008a12bc0218439086e02040a480e105ba073414a823902f205dc4b8817b08a6254c1928365063e16742c240e18102144413b849f12da140c2c74081856607d203dc2d305be0b7411c804f832e05da022c5290285010e11e81b705f6154c2ab833901a616442958007084201ec02184890d65010e074852b000e0024297859101c214a425784390c1210dc21184bd12da235c3ee88f307020544122866f11c2011445c804302f205dc46881fb018a065c43082d50291010e46b827f01d221f433a810910c223dc02182a7027a1ec47e081f10d6101162b78579009e011447888f510361ec425d8283077901ee00480d308420bec29484af01c210e435c83bf0a06108c26584cd0ba601ec040840700b606b43a8823316f1034e21085290002022427b81d501a614fc1168f6310c2144416f829300ba01540768381010210c4078c33d064103b602e805510360e040ad80ed090e23ba069c08901a603c20eac00105f60f94190832506061c0c7ab8961084613340b1838703a903c646b83f311de03c425b45918a2a147428684bc8aaf14bc17d85d503861a544d381ff0ae20ce421085568ae314bc2ea89a703fe1a540e1852b000e00242c885710a3a14341d7894c8b23145c0e4894c8ae314a42578437097a108c1c083f90b0a0b3631982cc8aaf0954000808909a60d9418287030dc6084465f85611971134e2c2805d052a134a2a9c1b7047a0dfc4c7888d05d20e341cc8485097a034c2108306897b14ac2948007132e09f40a1c43112c20fda069c14307da0f9c19088ed01a611a425e42cd852a19420dbc23d059a06da2a7c7570f751536008852b000d06de0db83d48a8722ac13d453f839a070c288cf6704ea07d615a8178838f083c066809880f7071c02d858500f607d2284c1e502f20afc2d444fd89fa09ea282c50b0a1a108a281c5170a3a108a27fc65d0c7113f611a84fb831e05da27cc5290b4215ac31c44f7990215a463c44e199b6158466a44df8e060c0a26cc8d310ba031c3ec414389d2050a069c8ed097a034c26c44dd91b2217c06387da89b304cc46844d78bf622cc2f944bf897e218c06287de81a723b40698860877f218406187dc836f08f41bf888d090a263c1df849b093a08b4248852f1922) (ReplayFast.packedGroup 6 0x349a3b7c69f010a14dc11d8475051a1b24631842106ce0264065873a8c331a0c04286190ede2ee466086b50ac23a9a3b7c6810ad234d2340c6810999186604281990aae0d342e8413d84761c5404283d705f60aac297876f0ef21dec09e83538ad238da09ec36500920e3c38f83dd07b60d4c06a861902791dee0428049060a1cec38080cb071e0a9c69d4779810a012423a8cb718ce3364266877187821a7436c83d28edf02146a98e93042e13343a2c69d0e3e026406583da8c3314dc115852f0092186238ac08504760ffc20087150ad2153238ac0850aad1b2e21d83a31f3108ee29b823a8cef12841b044478a52197427c863907460e4c326827c877f074c27e41bf8d9606fc19e80dd0cee09ea11dc44704760efc649862907fe257c1d38e1d08ea158c6f243bf888e08ec38a83bf0e8a257c34183a71eae1b8c3a3841f0e9f38e43a6c5631d391d1e3968e668e8b0ffc2008e671aba02143a1c67b0e5b158c77e43bf87ae32e41df8ce90e531a0c391c21902f91c5623a83d719720efc6748683051b086422b423b8d1e0a345018257193208ec383c563191508ee146868f191a0f5c16886830dc61a7c5018257193208ec64d805d0d9a317c5b3816903a6245c0ed80db04f622ac379c55f193d1b3610d83d381320324107428d851a1a3c366823b07360f4c3728ca10ddf158c65f43d387a632ba366c68f07fa0ffc366856d195e150e12b83d38ac633f2146c3d30d1e0f5c11d839b00ba0a34074808b0a86282c65f855f19862dac455816903b6074c48b86df81b609ea2a1c3d700ba08ec1cd867d0d1e0df45108cfd02d2157c5bb81db03a6245c68280db0a850a361e9852f0d061a7c33e868f051a330463d8cbd010a108463183c10132026c36ac717019625f2146c28d06fa1b52366c4010d990f4e1ff84010daa03a41fe868f07ae022c02e856d11fa095c67e816903b6074c48b83d301b609ec455855f1a09036e000818f01b51b5634786990da915b60ac82e102ae0b9c11380ba888f1b7c2238e0b1ca63a2c76a83ff0a5e3b4410c83c10db21c5c794820f07b60974066838f1b5e1a7404280991a95111e2b686ef088e1bcc71b8cb707421be62b18e908de715b437784470dca378c64883a10de3158c70846ef99ba396c11d83a10ac63b922b6c3d707fe07ec72d85631dca0e840f3835f0ada169236fc6df0dd21ae4377847519211bbe33e837d0dd711d466e46e987ae11d40fd46e584321a9236fc47519a913f60ed84fc8daf010c5f546d5949a0a7c63846cd87ae0ffc0698a4d053d1ade35b8d988d970dcc24a848b03a91b260218bec8d7f010c5f346b988ea32da35bc0851a7512de1d381e70ece1ad425b80688d6b0e9c0f3876700d200a418f41e19a5602146c4410393aa07841d3810300d91ace68c80851ae9071e3ae83050e061a7c37181c68d6310b411987430d091aa638f876086e7227c1b9836081e310d407846a79eee0f72352c67d071d1a660428c868d2f34d40428d928d230e6c12b85250ed62532347c39d131223f2343c3a719251a0e390870307c91a06200845080a71d9458180528cfb1c0438f81f3860a07cc1ee467b8646079c47483a7021a01b233ccc99152a0a7a33bc18f00650ade1d389d50646078403682b713bd19ae38b817b0d7d19962fb82bf857e235219dc33b086a0c8232dc24313ed0a7e4aa839d053d196627a81448caf14d46d646558b3e35c2325c5cf011217d2322cd9b010a34f2321ce990112366a320cd31010a363a09ccd2d010a362a04ec079013a04e2314c5371c3d18961e086d88c3f187c04380851b79187e6ac80891a1d186622688e48c2f347c0428d7a8c2314dc6f6419b880a066a307c52f1cc5181e2978ef8862f0ffc18b429985323cca302cd1b010e3862301c5370a6a35ca2fdcde708ea32522fcc405078117d623a8cba88d311a41a445f19a5e11d463545e799e611d473845e5810e02146c685e388ea320a2efcc5d08ea342a2e8ce3f08ea33022e7cd8508ea31ea2e0cd2708ea318a2dfcc1708ea2fb22d7c21b0527045440d412d825a0a4c2d6c29d035104d601681350065167e23a8c768b3b11d462f454d880215322cdc47519351666604847517d116460d789828b1f086410b8d348ae311d45fc455788ea31c22a9c47518d90ed60bd862086db077c0d381ab02f205d415983b48337066c1be428d88020d341b68703051a26fa2a6c3ff1a6914fe23a8c748a2303e435686e089b708c4474405d8a5e0dfc4c7888d03861a544d389c309ce1b4c02e897b094d134e000852f06fe263c0e18695134e1b4c269437d84320df2263c4a1113d0fa610b816086fb1b1437083e880bb00041be8361098e01721a6cf570699133610b838e89871b843628898897b05e41248174896f081c20844af84c225da256c1870ecd122611a817888eb1da4232c1dd112a1a4a22bcf570dc60fa2225c17b0059111e1ff823a882305d41f1c1790492065a1dac235107507b61ff83e282ff00bc016832502f6243a095c0cf1e71027604e805680f700040a1808700f601e41bf836106be0d2c02b898509ce0e441d081ad013a04ac13e8139005a05fc192817b038607b419ccedd0ac639520f6c33903da0e1e77285631cb507b60f683819c860d162b18eb086733844183c5631bc50a5e71285631bcd)) (q (ReplayFast.packedGroup 6 0x47d182ff035a05ec03e803108d200b20a1c09d0066050c71d8e8d19761a3c0e6c5691d31050e04e80330be9017604e803300ba050c0e680891b0a31ec33d85631b4107360a1805d1c7615a42ca41438332192a02ecd9901123a32019c14300f600cc02e809d05f60914043834b0ad208641c787010d3a03a402e815d05a619ec0e685611a650d2e10c838f0d3a03a402e834b04ba3ca436c8f2b02c605840d7817b02ee158c1be868f0cf62f3c0998c4c86fb0574021852f0a790d2e02e821902ba0b4c347860f07a634b2169c6d70a7e3182122c0e9048a15a4654867b0ac239ba122c21902ba190c12e8f290db23cac0b18161035e05ec16987670d1e066e2b18eee828701ec019805d028602240438219013a0e3c34e8701039a066c2ef414380f600cc02e8219013a0e3c34e870102860736202830506060c9427e4143828602142f2819b8ad218620a1c5f1011615a41a5405d813a01740cd808704320e3c34e87010286073469585691a95050e02e8143080a0c141b2844d06bd050e10c815d1a562e0412e81431e522ffc36c81af1e9d066e10c8e5519ae097479486d91e5605840bd8767011f158c76e405d8432017404480871a1a14bc1c784050ee236ca02ec219013a36c4042852f071e353476d869d07a500ce03d819b00660174043808f06fa1a7410c815d08ea14bc12284051e66010c29e424588ea27f4634816903be0912047c68f06fa021c074869d051a0864112852f09a614f4047853f880a3cca047c68f06a2021c3b189fd18de154c2af808f0a7e08cc34284250da914f610c815d0d7e2fdc1e9c4050c4a0f4a02ec09d0a7a00cc02e8475142e338c0b481df0aaf1584678405d8d1e017450b8b7302d2089447e81db03a6245c67880db04f622ac2a1c55f19ed066e019807b06fa1a741468703033202742f2853d0112066c2ef453d806601ec1be869d051a1c0c0cc809d0be2066e0cd8405064a0c1427ec31f089b0d9410c84050a5e0f4c22686d8806701ec01984fd010e0df434e828d0e06066410c8715039b14bc2028f33060a0d941e986d91e560f040e68c4089fb027423a8cd6806701ec1be869d051a1d5c10c809d000214f4044808714c63434297819b080a36cc19283c10f7602645c686d91b72035c108803304aa062c0d481ab038213f229ec28d0eae08640ae82fb1b620214297822b0556353476d819b080a0f042e486d90a7a084447882550ade06a21d2c4051a5d0c366e480851ac50b4e1698bf480f701ec1868cc11d261a3c74f85691c7d04ce000807912b20e940b98031005a0cf409943a580f23c7c03283a502890c360cc807b0ba104f62978e78811f021c4fe813d18d101ee047830d00f603a42a1868f0cf6155c2b487428aaf14447334543995e025c2b48ce8812f28842a1408f861a167c043815d03ea023c23a80970ac233a2047c475033228840478168812f021c23a855709861a7410b80e9028203a42698571025a04543f880c3012d16462978cfa844b077c4cd414182aa05040ed816883eb07d41278224827b31cc63a84390da901ee2cf830d027a021c0ae8d53042e1bac72d825d1daa2f1c03d859118891c56695847518cd179e2978ee08b3f02742f3859e8dd310ec1d28f988b3f1ba404e859e8dd3027476f46d59f322744294839913f5190e654868f1cc10c361868643190e11d42b48d928c870c3404e80890bcf15a42f3430d861a36dc6e1868f190d186630f868f1906021c62e45cf86ca19da186c089013a0c342cfcef10d1e33ca2cacad70c860a7c65d434b810a02246ac868f18d50c360448ede847736140428d2681830ffc1a5409d813a030411d830d07fe14dc2cf83170e2e1c8479186e30b9e165230bcc8b0cf603fa2e7c30506ce15842b48599008611d433d8dea8b2b32446fa856108ea38446f188e904ba16522cfc5370b3e15e62b48d7081f71314252409d861a03ec04e86831eae1b8c20f895f071608ec06085370af211f418b871b0e1e0d642b0856906ce1b2423a867b1c7915e6060830d01f602743418f570dc6107c11d85690b9d027611d80c101f60c341eb8579062e1c5c3908f2b1e461b8c1828303083e0d941b383250002022c65b8bb7013a30922bcc0c10a5e36cc6cc830d01f60d2e10c838f07821c7c36c83db01aa083a186c30d018208ec2bc847514420d2a186c23b027b337423a813c81f70c341ff83fd018214dc11d80fb0ada0d2c2bcc569195e19ec288c5611cf50d2e0cc847502d2158404740fb847615a407d430d87fe08ec374813d8ad2396a093c0d10a22084a07fc5611bd503ee1ff84010aae1532060c52f0a6e08ec09e8619018203ec64684b701fb15846fd40fb8a6e021417d89f50d061b8c34f895f0a5e08ec07d836506ce1b3404280e9000228bc30b8c5f16fa2fec3588079072a0e94692805701e2049c13e40fb8a6e0bec4fa86830dc608ec39d80d50ad2083c10d859d1a29030630c8537010a0bec09e89f504560f5c155823b000234646fa821b038e2e641b28367181e0c3403c834b00ae15e407f80fd01f623d447788d70182218230cc537027a14bc11d8e130ac238bc25b8c9a827b1c54297823b027a1a0c4af869f1eae1b8c30c876f083e1de41b28781043a026404d844d0da91e06042877b8ad217023bcc08504761cec0658569054e) (ReplayFast.packedGroup 6 0x159473a45f78ace15a477a429f853e112c2af8565061b0c3412b861e88d703a4045868f000a00cc7b782fb08d62dcc078856d0b3632a22b6c51b083215b2235c68f01d211ac1cc808b195217d63a185710a36129a2cdc0f111fa0e641c6859a8897112c534438b8b2a0a365b98475175504e637184fc814304e4002803301d202840a3868f0a5a16e41ac838b07fe1a0c146855f04b6287465687430cf10a365148cb30e860a3464f438b827200cc002852d0b7203a405081470c32157c32543598ace03162b18d00814300cc002852d0b7204e4074808b0b9a01cc0748033000a17d42fb83ff12be1a0c1c580c50dc61abc2b2847d062e1c6c27e870f04aa0d641b3872301d200cc05085710d2a3052050c033000237c42ca80a08bef17dc7408b511e0a158422a8f0e818b1c8c06286170ae21c5670e855f0531185e735855f1cc917de2b286168beb03a40cc85670ad2158c780867b0549166e0b4871505ba0efa2ccc033135e1d0c5b345718e860b6400087430376166a050c0e9045a2ed413080a0818b0e9c2c480330ae2329c509825b0e86324a050c3ff08fa0c5c35389390e42028437187e5018a084a29ec0010b2a387a27ec213019e03e209cc139010a00cc002852d0b7213f434781471912157c64244fd8a7a0ffc4af85f30b320e9c27e8565191117ce2b0855f1b8d16662fa85651b8114f62fb85650a7907be382831f1f32227c1af843b03dd04e604585f30ace157c2b281390d1e16645c28a4911fa03c438245f38066001429685b9170e294c6b780f107fe257c3828d610ad215842f984550be91c161c683990e0a09f22ccc9fd04ad04e62cc813887cb0ffc1f2425b87fe096a3a1c001037a23aa0f6c47f03d91ca61ff895b062d0a0616c851b05c209e4140471584fa05a41bd81d303b60d8413d84c50382161a382c37b091a0d82375c0330daf00147b746678cce18e2364c40103e5039613984a101ca29aa35fc21713da1a4c0bd823105db0bb41f446b98d1e3282343c0d101f119966a080851b45196e631808518f5195623a8ce2853f0a7c04380891a250c36186808701123442153c2a7010e0224685464b8d1e33f2312c45514de1aea30cc68f1a09185e733847519d118166ca80851a6d167e6ea80851ad513f627e83a70b3d17ee6e980851ad117de6b780851bb517d66eb80851ad917ce69c80851b2d17c634c8c708bcb19942f945df9b9e02146b345d1874e1d9c25b82d30aa20c7a2e0c4a1085a0d841b2875c8aa734fc0428da0871f154c6d24131871e021409845bf87fe1ac20ddc1bb0f0916961e9890705b20bac0f4459f98d20214640459d885a03b44a3459989fa11542cc8a3e8b3709e40254599810a299a2cac76b00dd1136200844c8b27387434383bc8aef31dc0428c5e877b10044af41478736095c7cc852d077a144c29081468ae33c041d38cec8aa702146a1407d9c82330c03e8ea88a7f2e3c0428b828a7b370c0428d5c89fb356c0428dc089a734540428d7088d70ef47cc44699a4202146be444d8436071a225c08514851026635808519050b2612b8989142d07e619f846a80df237c4a5818700de05dc0b781f905760b221f7c3ef0a590f4e483818902de24bc0b64021849e008215fc5f70be60afc7cc438f945e346c12b8d2086fb0ae4333434b951e095c71242d3874e079c2d242b784860fca153cd2f010a363214fcd65010a373214cce231ede3882147c52f1da1091610d8e1283e31b6439887ba837f06b41e5414387fe1ca2098ca571aee095c6be411383be1aec0d382310b25036e48b80da81c325bc717409d8aee18fa03dc16903b6074c00081be80bb100434140338a6e00cc04e807a80670274019805d011214dc07086170a6e017404380330b3a14dc019811308ea3232089c09d0a6e017404480330caa027407085370066044c202821b048a166423a8042822714dc019859a813b15a404e40d9864203642fb409d80ba021c019809d022614dc5178d1918be0a7c302411380ba14dc04480870066044c09881431aea324412e8e13080a086c1088b990dc20a3c34e8f33181d050e34781339406095c2b18678826337d43478c8c822702240198e0b192619ec081c5631c39038629b811300ba021c0448033020619546458c93191a280c62f84d303ea23f42cd80e117d204b41cc838d0436045432d881a822714dc03d41038d1e11d46f2407b80662a1c6f184651921017603d856900ba00cc04e85371c321a3c64a40d78436238a03ec103056d01ee019809d0a6e17ea02ec09d006614dc7064059843a1014122403380fa050c043805d01d200cc03d811302620874202824503e215a40008ca115422e8c2df813300f205dc4ac80d7031e0d942048058848b0d9c14c41f182ba11d436440d7880a087400082a712a6035c22541318226050c04380330ef5044e03e8143010e0174074803300f6044c0f8821d080a04c465c8e390cf61d32098c0870d1e282c65089b302622fb20f8cc630d1e34f2089c07d00f605740a181f1010e017407480330332170410e84050226050665c8ad108c9044e3478a0b028223f41cc838d0cb6218406780d101862344476802b0fb901f603d80330286021c69d84050092017417d80010d7232dc5db8e371366309403c852f00fa1b1434e870101360c14089870480fb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32820cfc23b077a0e9c6504149874e0c8c0f386b5063e116c25a834e81db15a42b08e3c81b716c42ac40a18292028406d80ed0512067c046808b03321afc14683cb0a861c8a146c1ad0eca08cc67a419f8292067c144c0ed01b60a9a0fcc4050525067e07686bb03be08c414481a681db052401980db01da023416481f9051a00cc0a4808d03f2133406d819f02921c0410b80db014200cc2d88bd904661d9410781ad0db2160c795836507d20c040bd896a83f300040fc42c98292028406d80ed042e05f43ab834b01b603b40ae82c90ac63c1c25b8cee8593028406d814901da085c0be87570ad2158c1648f0b061a3c22164c149042e036c05082c905a20c34778434b9ce639b4738830d880a1eea168cb3d04ae3bca0f8c1f10f310a5e20284de82930a5c074808b0142036c0a4862508ea0b442b0855f0caa285c67b81691156074c0ed827b00f62dca168c47519e10a9e23a853d19290a5e06d814908ea10220a4c0ed01b6052414b82a70262190a153c0db02ba1744654429781d2057406d80330ac615a414b8cf10d1e3bba14bc005028e1744671414981b60a9c22585630ad20c32076c0db01da0a5c0a480db006600042ca8643033f158c5eb414981b604c62b085691cdd03b606d858901da379c1a585691c3103b606d8033000214fc38780db006600042b4838a81cb10b41ff80ed111d036e09880db0142067c3128681011a022c23a8c9d080210b41ed87210dc6251c12a81ab03b608cc38b8f230e321d6c0cc83bd060623fc192832109d611040a4851d075e03942358a4f193d036e05081310c4a0f340a1857701d2022c23a85df046610b414385f11a0228a40b4856119da23f41c6839916f6076c0e982d104aa036a2f8c47501d2022c0508625033e0bec2b68cfd02d222ac0e981db04f61584674807b16ed177e050814308ea340a2ccc1c306fe160a2bbc3cd028611d42f843cd833e02841e685990aee08cc21682868b33067c2cc8475193d1666050819f079a189423a8c9905f603a4045819f0ada05a40e981db08ea22ac13d8561192601ec2cc457788ea32721e6c4750aed07fe0ff858085a306a434a81c105de1b7a06dc00104263ce4370846f0e020d84446836506f6245c180827d064a0374017407b91fa05a403d80da8263067c05081310d020b446f78233085a1d7c6f642d185a21a04119842d0ebe10041ed87210dc6083c1e685631c5d0f362e883cc85a31a0416885631c610b4634085d1193904c609885df05a112be06784ae8bbf050c2ef80e9195e19ec288868f1ccd177e0a180e90ad2158c2ef45f597aa3c0435a8cec8bbf00cc00285df028e192a2efcce90cf63bf2168c131033e00cc2ef82d11bd615846f2868f19150b460cf80a10ad209742fa842d128e1b8438f83db07fe387c34782d08beb38843478c9c8bbf03a400281470cf616966458569192504c60cf81310286169434b81430ac617ea2d2c19f0286174434c84d3828631c2234c5b105a504c626981310ac611a2098c5890ad204c22cfcf7501ed067e0cf853d8142074601982fb000216541ac81d10e8506ee0dd822104f507462898521088224b20cfc1d101421a3c29f819f00ba1b8c29e864104661e64657453d8dc6158c67f82330f3233f20cfc0a103a21a3c29f819f0c82074434780a10a7a087e2df8cae833f158c2cf8033000216540cf8721043e10b41ed83ff17bd087e019821e8b3f00cc000859f0b4a177c2df85fa8a7f028401982fb06b21a4229ec03306b232aa10fc0010b2a2f820e8c1d10142087c0ae80330a7e017437185f504661e6429e8bd08a7f17d429f803306b2181473385bf1cc5181600080330b2a10b40cf872107b60ffc5e8453f806600042ca853e8beb00cc000859517a5074605081d1043f00cc002852d05f600043a68743037a02142fa41d18ac215a430281d100ba1b8c3208233085a083c3ae8367043d190601980010b2a2eca302c033000216545d780e9006600042ca867b16d10746019860506b219042df8696833f1b8c33f800104ba084c1088231042a05e40b881d1035a067a2fac51b0a4a144c16581a9071217d431885868e9b00cc03b43598002259a14fc4a5009507be16c82e104f206a2050c29f01420b2400280331ede15c40f7855f1682166c5ed41ef80662cd42cd8bd6814302840028033053e3dbc046808b0d020ef4347839b06b21dbc0f780f10e991dbe54e855f15291d365d0855f17390d661ac808d006600042ca8077175e157c5da429f853e1d3401986d71dea2c842fb855f08aa3bba3a6c29f006600142b285610a5a16e42fb8b4108aa3c32391ce6f0d7e33c2387c595179901de00080768b2706f4460429f814200cc002852d0b720a7c387829f0d02164c2af8e228e1f15942b485610d022a746f884551c650a7e14f8033000216545ea89c50ace1d0c5d4429f8ad2159401980010b2a0a7a235cdeb08ea32621e6c2170436326a14fc9d90e862ed203bc743037a0b841738076843f085410d80ef1841028601980050a5a16e4050829f01d2087c0a383cd08d515c61e68e750abe39ba1e6c5670ac63c3210fc0a10066001429685b90bee0a7c074807301160bec2b884750ada11540b4870f077e07040d482950b0e16041e6854112ea087c157470f979a15945ed456d8a4215b22fbc5f71cc2) (ReplayFast.packedGroup 6 0x1f403d8217038e1b143708163041e084444c8233033a39720fdc07d03f60a32159ce150f36384a0e3c401042e1d12045c05301161bac03d80990d6e014c6cc85c11d29022e029807b07ae071c146808d011612841b08365089a1d7421686eb1dd50a3604c805300f600cc00286b31ede14fc03d80990bbe00cc2df8358838f071c02980330dae07ea0e3c05307ae023420082170116173c0e341fb813201ec2ef80e50a7d06ee6f78e2d173e067c64e4099813201ec0fd80050066014c7b7809900f606ec74a8e93085a1cec1ed83650e321d6c65b88e903ce297c11886851d1d06ee0dd809900f609c20ddc09900a601ec0dd81df15961aec0d5817504de092444941bb80f602640dd81fb87fe3a4a0ddc1bb085a01ec04c80530066001439d83650a5a3a4465b856100be3a2c31b8360837701f404c807b1d29026603d8033000207ec0dd83ff013106ee0fd807b037601f40198001051a38542ca8bc8851b167412e84de83f701ec0dd807d07ae0a3415983ff1cb63bac12e83bd08de11f40fd8a551da90ace03d81bb00fa0acc03d8e5d1dd608642bb83bb1dad0a360dd807b051a0e3e1ff838686173ea42ed428d837601ec14682b381ca167412e8e5a851b01ec0dd807d1dce158c72e41bb87ae03a4045828d00fa014c03d8033000206ec1ff8e13162207ec09d82b300bd06ee1eb80e901160004185859d04aa06ac02f81d303b628440dd8c9086172c5470a8221027606d4159c26f03750a360ae82b3051a0f5c074808b00f60bec2b6812103f50a36019800500a63dbc14642b380fa0acc03d83d7051a0ffc7758ee5085a08cc2b08ed503f6077402f81a704aa06b44a383bd0db61b8436c846f0eb61c0479583610bb6057c1b2830a8567014c01980051ede0e3c146c07b05660a321c7c3ff00f60f5c77081fb06db067c5e342b380f6039410c84570e42154c18b8ed6851b3bac2ce825500be3372138c6f91c6d01f6375805380a601f403d8e9683df0c942fe855a80fb014c03d807d04e2385a03ec07b00a607bc6dd80851aae100403e82d30cfa1332138c0330002136a136c6bb03be17b413640cd846e078c0bc4053819a014c03d8df500f600cc000846a819b159c029847700f638dc066826d071d033603d8acb011a0f5c04584011d2608740668e8f07822edc38b89bf08f63a2c2a98f5704763e8c1df844e819b01ec65b819f176d026e1468e5c80ef396c03b8e1280a7159c23b840100f600cc029809b019a09c4119842d0bba0f6a138ce5d162a1d0a066cde304da102204dc07b042e026c3718457041e08cc72e409b880201ec3908553137e0f6c23d842d1dad014e23b81ef00a6023403d80330002026c2ca8077174d026e03d8de3150e157c1b68e108133384c2ca8bc680a7100403d8217038e05f426687210e06154c34e89bf07b60c0c04d809908f611cc21383b7019a014a136c2b30d76077c0d5817504da09c22f6c5ed14b5177638c87210eb61b8c2ee8623128d0d661ac85fa88ef159c23b451987fe086422b855288ef01ec0f781e10abe17c415986bb03be11dc0428905147a14622fdcdb3010a353a2f8cdb5010a35422efcdb9010a355229fcdb7010a354a26dc595179507be0f7807b09b60ffc77644db80f614fc0cc82d303de01ec29f8e9704ba06642a982c90dc6084c26d8ce08b370e2c64f457787fe1b922accd010ac233b22a9c7030e4207ca29fc1ef00f614fc72f407d80f63a5c10b84570e421c0c03e86c91db114fe0f7807b0a7b03a41c58ce088d716545db41ef88d601ec0f785671c6d11ae0f7846b0ace01ec019800109bf378c2ca8ba688d701ec12d83cd8ace396a0f7c1ef01d20ace35d847703be0acc0d541ef806603a40f7807b079a10262af8e10879b01ec1e6825b071d0e2e0ee88c507150f3603d83cc87d31a4c4f6890504e10f362af8ee4877b08cc4c9438f8abe3a421c5c05f0d260ace159827883df1d0c0de81ee851b2c54146434b8e361aac34342d385a63b642b48e5e85a7159c2b28e5285930b2477485631cbd0b262b3855f1cb10a363a18e14833f064c4f6407b87ae01ea0a3cdfb0abe37f20a0ce230abe3872077c5f30aca375a03ec4010e421c0c4df8357060901ee03e80ef014201ec046808b028e067c1de868f0281067e0a38625033e0a26751855f1d39051e0468033079601dc0d6805d1eae11d46608fa3191905061cd83511986157c144407b81de02840198005051a03a4164807b02821a3c0a382d1998607462af8cbe80f703bc168868f11560a34074808b00fa028417d81d10ada05a40e981db04f601ec5b542d1859203bc0508140859303bc03e80a10c4a11d4153c561197d0a36050828d0c8a1a3c32d428d81420a341ff8664851b0284077807d071e10b41ed895f0e2e3c8c1818325064213ac22085210ac211542a9419f8ac21594754407d814203bc019807d033d08ee0e082670351067e23a8cb91416166c5b5407d8066001407780a11ede06642b2856100f903be05080ef04761ae471c403182ea245c01840ef8476067c05085631d3a1a3c65f40bf911a0dfc0e580bf01dd0a2674e839d197d08ee05080ed033f08ec07480050066051c050819f0cf632e211dc0a1033e08ec2d882d30cb60ef41cd8cb884770bec0a4865b077a0e6c203419f814215a40cf80e90cf6)) (q (ReplayFast.packedGroup 6 0x1a3c0cec2f700a6001c1eb819d01a61a0c34f86e3062e1b3464d800d16ed0c5e62f800d16c50676029801701c62d9a03dc07b02861a3c04bc097195d01ee347814300a601ec0ce829996ee038c638407b8286014c22b842101c62dda037c07b053228446488b6f001a14dc037429981d20334159807b00a608f414c8317071e097409c836506c211bc1ee86a7069604aa18bcba7001a378a150c02d1c1e00345e1407b805a01ec66c80c119b901ee016829900f6030406680e905420ace0f383a10cb201b2150c299070d01ee72b825d00f63b8214cc29903f60bdc0298c91000e00345b7429983f60a1e17b8053000e2dbc004800b17e2026463341fb83ba1da424481fa8133100410b80991e6506ee2578286824f0cfc2ad40eb8a660f4a016c1bb01d6049c01683d7033e0a343478233085a0a641ff81430ebe167412e89b717262dfc29983bc85332ec42b48bd0851b2da414c8b76837700b4093847501d610b411983d7033e06ea0f9c3d717f2004c0088c9b01a6108422b868283770bd40298b7702861d7c5b38f5d16c5067e2978975055e0cfc0c984eb0ab6117422040eb833e049c01681bb051a03ac0f98c9d0286340a146cbb30ad22f4a0f9c975067e064c0ba815100c20aec49382388377067c0168127015a06ec3478b78837725d40c9817502a20e6c1ce88b4833f049c0cc802d033e1a3c4f68189032601f45cf81f317a5067e29d8d0316f2050c07581ba824f067c093828d178e2e9c14cc3ff051f09742ce428d81d6064c12d83ff01ca167412e8de284b733743b38386833f049c0168e5d033e15a476b419f824e00b472e805305ee2f2411e80eb03263c6c0058e1502ee311c6aa8231035e1d92093c127033e0ffc072859d04aa017c5b780eb1921067e1b68cdc824f00b466f819f1791047670f85691bd9038e17a830e814b003400582b31a3100b6071802d0b720a32016c0e3014a047429785b91ed600b4001856909bd047607180a5005a04745e38ba707fe08641dd411d832605dc11885691cb61a2418b402d8b723dac2cb88ab005a27040fd825a805b000c0c98175077e05640ad802c81c7029407181f30ad2159409385650e5214bc1928321016617bc2f08177023a064c5d041f38aca050c2b481279d0203a41c58d0481c70294093847d01c611f418b871b0e421aac37181f3084d049e052847d024e038a12dca1116de0efc39e412788fa0ffc12d821907763cfc72f825500be3382071ceed04c22f1c0c981770462049c14340a5814a16e4071828d85ea3daa0f7c17d0d05038e05280e30a760a3c05280e303de382c0758bc084b3000c1e941ef814a038c12c8e531daa09741ff82191e521b8436c87010e622f0418185c9032607ba12cc0a501c62c042cb8cd503f727b40ee80cd1125038e29780e282730c1439d82a10e05038e17b8f6e814b14bc05280e30b1204e42fa8ed882730a6477683ff0272097472f81fb081104e62138eed07fe086479486d91e561cc40b085c902f617f404840a58a5e038c09c8053014a0bd412c840107fe3574167828c84b309844b487210dc6084c11888e90d760b52052ced5065a0ffc12c82150436352c0c480a4827304e414cc39b01660c7c7cc85ef0bd605dc2a885a0827304e407581890ece0a641ff8bc68533096410a8cdd014a086c6334139853204e41ff83cc827309844b487210dc6084c11888e90271038e29780e2865b382c12d8ed4853303a41c5813999ba096c64840e381c604e47808ee91a020e744ba8be28273038c23f826105320cb44b4871b0e421aac09c432d87fe3bf214cc299065a0ffc325432d84c225a439086e3042608c40bb81890d1e19e412d8cfc85330a641ff8ee4853309844b4872119b61b8c10982310d260b22071c0e307fe157c78286191dd90a365e8803192ea0cfc0c9800b006108f617b800681c708f42af80e3084a113429d832d03f703a40ce838b1eae1b8c44c8c9f145205a42cb828c81c7157c11e808d01d20f6c39086e303f633b476c86e9067603342cb814501c60a641168e6b04ba084c06480cf0fa10a6617a85cd03ba1afc483829883f70f6c38b8f2306060c942af83590ac607ea1acc0eb031204745e583210bd205da11ec359084a10ac11e844d9db20abc5ea442b8a7608f4204832c884f385c0758bca865b10941968f990d060e741508cb2865b10ac2138b1d1632397c15087210e060f74182830308e20edc397870906591026074838b05ee014c6708c751eba1a0c204859a847b09844b4823d0e41102622b82191a090d6607485630abe0d6430b838b0ab10d6602982f703f603ac1ac8bb483f707ec164868f19650ef600b83d286b33d742cb890714a60a3647c81b483f70f6c074838b03f61c84371871b0d5603a42cd847f03e507ee1ed87210dc61c6c355873b08ae0d9410c83611a0a11bc0f9c26109f9071e2d88554817f000405f419d8e421c0c36441918ad204862b18ed28137086c18640998d361a7436186e11131022e3b4812080fb1da40ee805f13da069c1378191107501ee1ff8f290dc6154a03bc7210e060ffc0f940538132014c03d8033000a022c03b86b71d1615a42b08e371d223dbc74a842d0eba17541b38c2480ef022c03d803300fa07ec046819d013610b4119875f1daa15a403b409b9dae15a404d419d83f6) (ReplayFast.packedGroup 6 0x86c595441385ea25ba204caa1157e2ac455d879b14650fc6554856916010f7e14f876b14260f562b489b6879b0be42de83cc87a7144c170851b05b209dc251804a81a7144c170851b05b2034a1e6c96f053d0ef60ad8157133d0a7e14f82eb05c2073c0ad815700ae0bac17081cf00120eee4db83a58ad227121ceca21080a27f21c2c5130a3612a41b9429f81520bac17081cf070a2bac2b48aa48397144c0aa81570a36042c08482730945034e13a829e81530d940e581bd015206b406981a182b605540bfc749135d034e000815b02aa05fc069415f9f46101436340a9839606f4054815b02aa034e3a48a028153072c05483a505ee001c00485750af6002c0aa81ad06ca055c069835b0096042c12a81a102ea05e40bd823102be1b14361868d1e4e084c4f28a371e3a2972069c89f02b605543a481ad073a261c17b80070016056c0aa8749035a055c1dd81090342034c0ba43bb945a028c534439d913e11bc17b80070016056c0aa87490a42144c173851b01d20e742538f6f0c1a24940ad815901a600d44c58177064a3e641188301084a1bfc38e83df15ae1d4c59c40d382f6057c362870101a60c121cec2f7000e0024005815b02aa1d2429682e705b216ec11c817702f6243c0af89990d8a1a34020811513f902a61d280a906b60e721d2c1cb05f608fe292851b047d02a617b80a907490eae2dc84fe874b072c0de857b02aa055c085804b05f60b8416c823d003a09e42d385bd0ad9072e17d815502ae0b84292851b05b201441c481cb074a0d6c02583ab021609d21d5c053075602244e443ab80960b8416c8274874b072c1cec15b02aa019c4d741cb80a2072a1c5c15b02b200ba0e5c2eb05c21dac0e74051839601421b9c04b05c20b6413b405180a20dcc1b2837f07150dce17d85250a360d441c481c30af601441b9438f8a26056c0aa852500ca019c0f383aa86e70dcc2b48aa886e70bd4059800700a60dcc0508ad686e70b8416c8372871706b4545817f13890dce04483f104ea012a0bfc15b02b205fa1b6c415082e09f21acc4eb08810d2e23183f68677116c789432d840e020a0cac53303290c5e22c84cb04f90a6e14d865085cb18b433142a18e561c9c24141d78316075c0ba429d853a073a0fec1fd034d0a660058944851f00345ea428d897e1362143c5230b45096e4fb83b084b316b4084421f9242110a0f9c3a30cbd071e29781c683db130422c84e504f907560bd848083773e0c18a845911cd068e08484e9021d06761bc831482cf0ffc1d2412382460152021c037008503be1a880ee82730bdc209409585ca0252095c53304b1040629b874281830be420940918a5e0242053c00f014d01ee00487e680e70dfc080888c805b00b424b837280df048c084402d86e612340ea400380de000c0398569018201ec095802d1956087c658412b80f603040398569005a0bec0a481390ac239f42df8e7a80f711d4060807300f60954095856110a633fc2df8cfc825711d4039807b04aa00b42b0885319f10306039807b04aa030409585b90ad203a41eb856102ce03ee32e86cb139a03ec31d412b8ad2159401682fb0256052465941678b720bd44b78e7b028637aa09cc02d00e615a417d81490ac239da095c5611cfd0306039812b0ac20bd47b785b900a603a4016807b04aa03044b7813903be19740d2856f0b4504e667e8143193104ae039805301d200b403d8255018215842b28d011a0a077c0a18601193d030617a86e903ba27b406680070346051410081670e92025e00f841080e701cc04b802d0182339204bc073012e00b409581390ac60bec0a48eff0b7e3bf209cce690b7e399a095c073012e00b47318efb04ba16741ff8ef880e704ac03985b905ea25bc09c8143192504e6674812b80e6025c01685b905ea0bec0a4896f014a158c77e81431c3902966f281431ccd01ce04b82a501d21ba40668145012e03a411683d700e600b405282fb1cd60524072c5631e01029623f82610376034443a4097812e11d401680a5018333ac2df8ce8814b2c942328ce4812f025c23a85b905ea33a40a1896f1925025e0748097071633b204bc0e903761094190832503da0e2c6744003805a000c04b807b04aa097405280c11cba16fc72d40c1805a017c07240a59cae017c66c4097800601bc0168ed11dae16fc76a4003812e029403d826104ba397c2dc80c11bc614dc4b7800309bd030603d825d005a395c0608e5a81f3158472c40a5812e01bc66a8e53014a382c09081e712962f02052c06f005a3b440608ed4812f01bc04b807b04aa098429e85b900be02640ef865d034a168c2b9863a8133158466d409783f6335203dc47d00f603e435586dd0e36084c06a873680f70344095406f80de01ec04b80990d1e029414681390b7e326c4a5818702ee0aec11c800d036104e601683d707aa0a3c65540a581321a3c04b8cb11a060ffc09c40978d1e02640a1809681331a3c0ce814305ee014c003868f03e6026414c407b80f601bc016805301ca08f41f480a504b60a842df8bc881cb337c66c85bf19b901ee03d806f005a014c07280c104b733745e38387047a096c0f383a1003e01a2072cee301ca3b8203dc06f07d20a1a037c07b00dd04e612e868302721abc371836509fa084c237823106ba05dc2b1839b1932061c5ba407b80f6))) (q (q (ReplayFast.packedGroup 6 0x227c3e4833b0f8902de01e802f00b726244d74057807a00e41bf802f131200dc1b282eb02b204d40bd8057060227f43818f570ed600ec501405782b20bac01e803906fe00bc4c4813502f600dc1b283010e061dac7ab8a0302c2085405b4051807a00bc4c489fe805f00bc4e08037007202a4290815b0a4a0564028800d14f900be01b803d00720dfc4f48a6301520b9c0ad815705c20564543805b018e034c0ca802f00ae002c5548a3d07be2c4411781af043a203a0cac2e705d600fc0cb40d3818e056c0ac80351381031e531805b0a42149401f834880b700f401c837f00b605ec4e082e705b2262c11c815080b700dc4f4803906ca056c0ac8057155227bc0d786c5121e1a341928041138200bc00583de80af056c0aa8749142101460068194807f00f429782f71ed616ec14f403d807a0eec0d0803d807200dc28d8525089e0e2201dc2ff144100de01c803713ce0f9c01e803b059500de28d8525007200dc1f38388807b08fc069403b801226f201cc051141a01441e6805102b6055c0ac8a0d0ed2034c02d805713ce030c01c803d007600fc3cf403d82b6055c0ac80390f8200f43ce405780a2056c0ab805b0482279a028c05100ae19dc06389ff1312298a063c05100ae175c0638a1713122c1a063c0570006089c02b80c7155228444a481cb8ac62c32063c05100ae19dc1b087690936285c4ff80031415015e0ad815700ae08a406389e100b609dc06940c784520144173815502ae0b8417582d9018e072c1ec83bd0895031e114805105ce056c0ab82e105d60b64069805b04c62464029815b02ae016c4f489ab13ba1dac22684090ba218cc063426382ae01440aa83d8839705540ab83d9039508a602b805104c60d9c533822902aa055c1ec845b0395098e146876901a600e406182418482098a01cc15702b200e43e3428d80a2015c0aa815713fe0a341c2827307b204240298a16870b034c50389af0ed600e450180c3035e098a01cc15b02b21f5c01c87a0851b05540ab81590ff2030c3e3424182b605540ab82410ff200e43d6424182b605540ab803f007a1e8a02bc0570ed20904114c15b02ae034c02d8159155a27ac4e2876b151606bc13180c3045109060ad80570ed2055403281e70ad2158455b4057942626bc02b89dd0ed6280c1708a2100b227f40058241016d08a6114879e84c7056c0aa815710aa1fb401d87a88453055c0ac87c100761f5a0d5cb070886298a083c00b0171031e29282eb05190146289815502ae14940638051070a041c12a810907da02240d54107818e014420c81070886056c0aa87491425041e08380c700a20e1420c846508de056c0aa84710452072c131817f82b6055411e800b02fd098e290815b02aa146c20d8263019305540ac89bf08021c8437182130192033c3e94471818e105e0ad81550e92285a083c0c700a20e1420c84650a26149428d8089020e128c0d5c415014206ac1af8769082d11960aa815706c2042c044845b80a62c82225c05312311066063815b02aa1d242b28a2887db144c0aa81570a36012c2e18108870b056c063815507090f9e50683cd93122b9a028c0c702b6055402883858e922832028c0c702b6055402882298e92282a113c9891415014616c82e104f2031c114805113f2113c4ec40518a420b9c170851b0ed22774028844f070a089c21189b504c20f341ce88d68453056c0aa82290e922882114c281045209de3b489fe84530be41148277010e1da418789ae84ef056c0aa82638e9227f2114c52105ce055c170851b011a045410d84050452108c40d40c7818e0b8416c827702aa055c0848262870b056c0ab898084c70e1423885671452262458d40c785c20b6413b804b05ce0ef420c808701120fb41f382290896031c56f8ae31542279452e8a37080a098c22d8934818f031c232856714a5031e06389e288cb05540ac846509ba086c2b38b5088970b841738419010e08a416c827700960fb4044815502b22b1c57b8aa51476119410d84dc88330b8416c82770a420b9c28d82810832105407480850452112c57b8aa515fa2bbc51d825f080611ca225c05316722d04558844b04be1014239c21b11ad105620a8ac688e3281c4c48aa888d70be4296446584ba097c53d445b82b6055c3da803b1055031e173815502ae0b8417582d902b22b0c51a8a5904c204543e187f5018e20b2227c009089e015a146c5870b0a14bc2db40bb82aa055c146810a816f14840ab851b02b202dc05d444f81520b2a028c01300a111360aa81570211110e044849d081102de20c8087016d11060ad8159001e0d1c017442b84e61284025442784321202210c2f50a42144c29888231ede0304220441783be0ec220ac05315ad015e0ad81570012015a204c15502ae042a1efca3d022a27a21eac5350b0d0a3624e84a1051901460ad81570596014402b43d382aa055c17082d90b7a0fac025810b04f10bb610b82ec816b0ddc05a43cd93fa085c501429f9ede0a02147c3350ded0a36140815502ae0b8416c870c8503144c14040d381a60e3c1ef41658b7225ba069c0d3053e0bd44b785bb0b720f4a069c29f0ed60f540b2838501a60a7c4a28aad0ace0a3a0b2c3cd01a70f7c14f82e705b2034c1c782f50472141c0bb81650a26148422082d905ce08e40aa8159051a10242b48ad1147e) (ReplayFast.packedGroup 6 0x37d2172c64f0c750b8e10b8e2e85c312ec33888a70c91091612282170432354a122c2451a310b66276837c840b08142db42cb89ce122c1c68050846b08dc11a804e856f00247bf40b586ee14d405a84610631027e29a83770ce6060404f422580020564190419785ee16ec21c852d01a217940cb8485056d065e21c8399032e0c820abc7010e3e0f92095c47f0b3e25a204fc70b013e0f140ab40bf8d1e0ac44ed81810ce600fc11284c10255004e00980bf000d0b16137804e85730bd40508006834702a418c4169866a05a201bc2f9006d024e17c8093000d062e00281a282cf059c0c58e70838f11740e342b38a1e147421f411b86de014208cc2f9023214b4055811a85630e3442540ab8a5e14a4055834b11650a7e15983a10a110a5621b840f00a10a3e29b84b6851b0e441af41698a620c8418f81690a620562140c32106b20c7a031c4f300c60b020c7c3a3031d0926456823f063d05be1e4824882db0bdc17a8bc0803714a40bb816f02ea006c0b642238446013a13ecb7316d6000c5b2427b800209de21c827587f60fdc135cf9913a2139c260896100a1099e233860c82b313ac0ac42638a62003c15788370c8e25d422c84c909d605a402841158a660454296425b8a72165212cc479106901d603a884a80770bcc1a3800f106e00ec0034257934e1664369898e84a7208c4248335047f13ac11f424980c212ca120c219035e1d4211fc019062a3e0c1e18156845f0bcc7ae40bd865602f2116c10b10ae043a114c5651d01024e4b6849f079609cc049810e825f383410c8ede817304bc05c404d8a5201341fd422789360fe2104c2090492013a10ac65d0b45080e28e845d06420ec20fec4e7075d07b613c822d056a069a0e5c40f039e072c28a850b063614d424985bb0889073e1898311000214a41fc41cb87e60fd429488a2838b14c479d89ad04a6202441141bb852a013a0dac21d080a1e4201cc3cf007106ce15c82e480370aec00d41ab8ce614d44ed805b0169068626389a5094209cc53540db8a5e036a0cbc467078a01420cac43b1f31063e1c98050831b27d47018e27080a34720b3c1671c8e100c694418b8a9a39320bfc26704b105ce0c5818f009d05a61e183410629056e275831507860562010c2f90d41006e00d802082b3006c0dd415780360db20aac01b062d04de00d81ec8257006c12d402d803600b208ac01b025503ae00d80ea820f006c22a410180361c1207bc01b020103ce00d83be81a7006c22340d180361b52065c01b0589032600d8256818f006c50040c3803606d205dc01b038902de00d88f88153006c0d940a7803623f2051c01b02d101fe00d855c80d7006c2434067803609aa02dc01b0a91015e00d8f9e80a3006c13e404f803609ea026c01b1f32139c4e883f7008a0ac2020c7610e7e17fc020858b0a8e15140bd832502ee0c8411884250d0901062ff87610e7e0d8c2ec842504620c840bb8325076500fe00d83770a6a0c4419a83330662060412b89db04fa13142bf8587040a0f4201dc15105c6092c09b4039809a080a017c07f05de07f200dc01b005e013c1bb815b02aa1d24028802e803700fc027815b02aa019400d802f02b20e3c0f380a7139e158c4db401b803619dc1b9846f007200bc0ad815502b2034406a80cb0f9e00ec05381a1135e26dc4c483a4807700bc0ad815513822844220898b02e6019201cc01b005e0b9c0ad815705c20bac16c80410a02110c01f803b155201ac4f489c100721dac58d8a87039e12840d788be807700ec020403f8082006c215802f02b605640d080a7007d0106017815b02b2015c3b4804080af013c017815b00a305641dd80a7071d013e017815b02b201060208a10807f2c6c01cc15b02aa28443a485671551006e00d803f00721da40ad81551552019c1d081ca807f006c01f83f0809716f41f9403f8ed200e6508801b805e00fc00d800105b200e4173823902b2056c05382f305d6012c14085350a5a05dc1e98823032d012e017801b02b2056c05382e705d61084027403f85c20b64028804b04ea0564017815b007d014616c803905ce08e40ac802f02b6029c17985130a360bac01d84a9094a16f4028852d0a72013a01dc159005e056c01d4051805e208c08f828e8083029c4d7403f814e068201ec65d031a05cc2d14039805e14d401c403b814e016a01cc02f05e60a7c01bc5bb0a5900be01c803d00820d6c237803706ca055c0ac803b00a200bc0518f4b137628dc1fe8106805f00f4017803b017600fc0aa8157007a00bc01d810904aa0104237851b0072110c01b83650a42106c06489911e95014601e802f0176110c20b403b807a00bc074803b006d010601e802f01d200dc0aa8157021600ee029803b035500fe0bf803c807700f40178443006e028420a402f807a0bdc01c82e105b200bc01d80411ed600fc2de827900960d6c1f5831c807f010401d802f0a42144c01f86bc808300f401d802f13120cfc4d7403b807a00bc4c48041064a00ec1c589ae807700f40178989135e0104192815b02b200d4006800b02f600e401e802f131200dc1b289fd140600ec3628701073a0c12020c03700a200f401c837f005e2624054836502ae14940ac80b700ae00340058301140627744fe86fd022a1a2c3558041035e281c0d4825501ee03cc23780d10186)) (q (ReplayFast.packedGroup 6 0x46e1ba811a85070d7c165836084bf060c19d825f06bd09961af836104bf0e341054137807e0ac409b89da8397072c028424384a21e6210ec42d043a100c25c889083db16f40734129825207b211ac5370655084621b84310305082e24882bc83070dec1b88050823f060c0c2804e816b0ddc05a89db06321bec20e40f585d63a9a06cc0330a52233a03bc24308c20142026c077009a14ac294896f1815013603b8c2f009a03d406c80770a6a308c08f8b5901e204f4614820b07b60f74212846f1f320844616832317d908462b08c2707320cea105c535184600cc38b820b0781054e1348234823f00cc29483fd07fe0ab4614404d80ee2d6403b80d90a6a30bc6118033009a10140a9404d80ee30c407a8c2f01b214d41088c290066013421284370a76011430485ff18460574294825f04562ff410e85f911e61d6408f850302aa0d8c48186530c2a18e4619425f84be0362108cc23185e055c6178c2307fe2d6401987550f76082e10e815381c62ff20a6c033009903d603b814c81b301dc61240d58e961aa4342407780ee14d461a80770a6a2fbc295852912de14d42e8868f1876158461b407780ee14ac294896f188a2fe42e8847518b2158c61040cf80160db203bc2110a5e01dc295852912de0864067817b01aa1fa436d86d90eb60f042fc83fd07fe036461f8bf50ba211d4628856318350366019852907ee109434280d917fe04f460140d982ee03640ba8bf108ea079c1b940d9806605d409e82bb16c208e4127820a81ab1ef4067c211043214bc03b848102c21b143618f2b0d5a1c0479387351e520a8c06c8329064e0d2c1fe8341060a1eec2e582830c3a12ec32487750efa1dfc3c186e70e220dac2b4856106aa0d5c132815301ea1c4c06a80cf09c50d2e2978077042203641938329043212040b086c31e4e3ca415187350d8a1c0435686c10a5200cc1a583f707f21094237835b06820c143dd85cb0506187425d86490eea1df43bf87830dce1c441b585690ac20d54132815301ea033c37a871286b700cc29483f7080a0d6c5ff836f16b50d6e21c823316c200cc0718c0286970d2c2978077042203641938219090205843618f271e520a8c12a87350d8a1c7c38083050f76172c141861d097619243ba877d0dce1c441b583510ad215841ab826507ba03a461f8c5318aa03ec628434b880a0ffc1a540d98432058436287010d821ccc2408231006614a4229830907fa0d6c21283f7187e05dc06c891318a50d6e10c848102c21b0436287010612114c41a823106960d6c5f8847511d20dce60c856318850dbe0058bf108ea0db460c825d18090d6e1fe80330a520fdc21c83691806038c5b0434b987e30045ae825f8066038a108c52b0a5225bc6078be90ba211d460985631811053e019852b001a001a09ec03306b5027633a84f11f3101de0a7813d0696086403b821104aa14a412f825d18ae301c2b48c4b0cee128404e4077829e01dc2b48c4a80ef053c29a8c39027a1b8c0198077189e032c2b38c5686db14ac7de435b887201321acc1190cba267421984f90b6601aa1a5c52b0a5214bc4b78c10829f14bc5fb8475183905362978c2a81eb05340a780f4868319b433785c4827b164423a813d068215a43034009801208f21a0c5910d1e179a091c01102450386295852901c10ad6216843c83770ad40dd424982e605d211fc31f047e0c8203ac24900e9031e01980c68677272c1b0837b00a10c2e1cf805085230ccc14840338a6a00ca16bc179097a104416b8238849710b439b41d58bfe10b4119830b111d04d611881d4806700cc09a40d3891e034a0cbc5371c0900ce019834104960d040cb803308ea0cec29d814905fd0d264748767046205ec17643418ad2065a17fc5611c950a3e29b8de0832f00cc1478196853f158c722419780663aac0cb8da908ea390c2b18eb10742295408282fe851f1a3c19d84751c8a14ec14785631d71065e0198eab032e092e23a8e42832f03a42b1829f1d6104d601981970066331429b8135191d065e6668033032e041c6514197806633140648569198d04d601981350ac2331a09ac03301921a3c66681350ac6328a09ac0330d1e0d2c66483490676021c1a0853b01923334053838d0002028c2a0819703b6074c668823305da1d940bd81ad02ee2db42af81a90472092c669897b02690d2e19d8349019200cc3478ccd0ac6328c667821908ae1a3c01980c9199a158c6518ccf0ec6157c66988ab06963344119858c8697028c347803301e62db21a4c033196a00cc742868f08ea00cc74385691c6903ee29480fa868f123c1d5434180660d04694847518c90d0601983410ac635221a0c0331a8a03246a38569020e34a219dc52f00663abc19d8e490ac615a476380c91d6d0cee019847519950af6242805082b317fc3b68684828b0af40a24075801e22b419b807502b20c7a101c4670405065e1cd819684930cdc12441eb895a07aa009c2f70025096e007825a844f16f411342538a62094a19ac53512790a1e0e98286833b00540ce432b801a165213dc5bb04f50b3626282cc863b074c28f40f781ee001a18bc2f31e890c56000816885670acc09b4313842e326217fc1e700d90bbe27584ed0b5102f6028815508be02f2171c21b05c50bae6e98ec900063c22173c43500a101261228e930092) (ReplayFast.packedGroup 6 0xbf474f42839cb239ec15b8f4d06ce307a13bc403052509b62008d3e80df09cc03789a484931c0438f830506060f6c1ee84d5096211241db82a080df1ce403784990581090e1c18050846f0bcc7af42258cd21a12108c3c70759067629a831082730ddc2eb405b806604e200ac01500b606720d0c4a10cee09cc4d283cb0afa0684161863c83b300cc11241c9810a038a08dc0d5023506ce64880c9193105a660780c91825046e08d828282c3000c5f6415383060a0a077c88d06fe263c34a89a7038618cc15140b5802208f204fc09f016903561cc8495113d01ae10888c8807703540ec803b01de054c06a806b02c2077c31086bb046e0a2c1f182df040209e40d2416181aa11d40ab85611909015e2dd8475052210e44dc810713a2135c0e480568077054c0d9806b01aa03bc01d816102ad00ee298803b1046094c0b48849057a00541568107048607220d9c06b01de16ec07340ef82a6055c0b081b302a603540358157041603ba0d9c06b01aa06cc63f847501a9090e4f68693072a0cb40868748836711d40dc41538366054c06a827702ad06ce035830100d6035423a81b902a6055c2b081b3048614d4060815b05ae077c6ea8dc903aa373a121cda10417077c29a815b05ad070601982c683670bec6e98657036506e60e2882310920f1c2758107075d054e06a815303f631da0a9c06b01aa055c0a98d7505f615846be86030367077c0ad8411037216d414381a503e606cc2c0415380d600ec5c440d582ae09b403581570a6a056c2b48b8a80d701ac0e0806b0632055a035c0d502ae054c13b847500d631ec0a18c8682a701ac06a820b048503560ab8d75063e0bd406a806b07ae055c7b785610ad235f46b8865d01f61aec1438152822709a412440d5822603540ab824304ef09dc2b08db484ef366435d8621046205ec24082191b6d090e136815681ab055c06a8319038311d463e40d581aa055c2b2824308ea322206ac06b04ee01ac18d81c102ae0c9c0a18d9f0ac203546d043278636055c2b081071ba507060e0856102ad070617a8f6b03820c9c0a18da0864f11d4643431b80d6082e0ab8569041509de6ec81431b49082e6c281431b25044e0358d731aea044c6bd81571b0235fc2b48d710ac235f406ac6bb0c4205ec06a411382260bd40ab8f6b04160c6c6c1420b85ea3dac2b081c11af9044e2bc815680d701ac2f181570ad23632035c06b022616ec17c820b006614b2117c13d006d044e117806b02260be47b78033041709dc0ecc47518fd044e0ab82e104d901ae0ab806b1af2372c2b48d8d1b3a08642b081351b9101ae03581130675025e3a481dd13da081c04b80068227055c035811302c315946dd411382ae0764035831f02260c9c2b280ef1b4e077c31086bb1bb605ec04e82190b4605842d5820a864f01ac117411382ae15946e8406b83b2055c0358561064e35d46db8d99022636d209ac621026a1aea193c475190a01160ef8044863315a46c3406b82ae01ac136c5691b1101ae0ec8157063212dc27b40458b7a0be4296803304ea10dc022817905ae12d425e818f00d608e4326832683b30ca46d881d9045e0be413641278326049a19dc1570aca3772198c2f503be18842d1854b0a590ca617a81d9065209b623a8f6b0be609b4642432983b208be121815683b307640108db083b3055c01082f51ed60ca46c685611b9207062d881d903be08bc33084bd034a070402743298ac6372412c8b90864f020431f431f8aca360a18dc55f04da35f218cc5610ad23642185c56b078e01ac31c4309806616e41ac42e1827a16e4235428b8a6a056e00788ad066e056c18f42438aca15a46cb40d58462090c46180d484b71d6c3428425029908be2d8852f0c6a18c47ac8a5a82af36bc0ab83090626055c117825b171d07c6201821b03e108be6e282e1046208bc6d5830b1b7e0a2c6e1430b8616055a189c2f502c90b860ab8177030e2e3a0abc2e102ae0c266e385f30ace37046c5808b1901055e0ab830185e614d47b742e19b860b846df8dc51aee08bc0ea8d9a85c3055c01d8b8e85b70a1c1f141579aee36ac6d781571b850a2e21680d482af08bc0ab86c50dc2107c6cd425983260cfc06d42438612255c489422f9b5e09646d5822f115a2e3a117c2591b560b6c6df8dbd084a10e46e28dc31b3608cc12186851a1e1d6c30f86db111e08bc6bb425984b208d45c742599b3635dc16d8dbf1b7a29941898321064a370c10c828b1b8a096413b428b843208cc2ff888f0ea21b6c37086d90e661d6c1b487010e6215142ec8429085e0c042e383b90c2a0a2c17043139b7e35dc21284391b8a08cc13f8dc285b7366c16d8d77061714cc1958b8e85b736f416d84391b8a08cc29780b30b7a370c6e382190abe12046e0817b0c42159c6c5425984b2187a16dc2af171d09de2dd8276831f01440c782da85d70c4c63742a38b0e161429786d283970e4418540838396020a0d5c0150355082e36087330a8d072e205833305460114188408385620c6410583990395011e10383cf008e007c04141cf85d610dc218811b071a0c6c14a820b039d0bae42584370862046c175431985620bae105835c818f031c173c01504790b6601983ee857b145c28e841d05790b2e31f82d90c710af619883110786212a156c43b05cd0a8e00080331f05)))) (q (q (q (ReplayFast.packedGroup 6 0x11d417f40f780d61ad407ac06b08ea03d2015c2af067e25d4015815081eb009c09840ad8aca1584786406b846a01aa03fc02705ea3c6c628406b80d60bcc035807f0006009c2b28cf68103009c0cf407f80d61594669406b810201fc03580e9004e0bd407b80f51ede03ec05680030ad2377a07ac00301f902b613780ac810301fc03580e9004e0bd407b80f51ede03ec04080ad0006101a07ac2a702861584074802701e903de03580e9004e0bd407b8f6f01f602040568569194503de2b08ccc80ff01ac074802705ea01fc7b780fb010202b4072c0270ad232a2056c1df022502a62c781ee813b0d9c7a54083804e1584784406b804e01ac1578975067e0a0428e84eb038e0eba035c2f500d6020c04e800300a611f46608f4d06ce3c6c0b0409d804e32ec0138c95004e15a467a823319e6086424083b51951020e65a8083199e323c04acccb03aa3342041c0271c063b1475f8ec3111e08cc2b486db1c8e1ccc3ad862102f60562035c2a700d6000c03fc0270aad01ae01a82a100d615847648ecb03aa3b1a035c027199100d62b08e04804f08bc01340318ac615a42e88eb88057064c39e8031005600d2021c1710281009e02183e9004d003600680f680af15a42b38ea2808b08a47334027804e011402183a711d201fc0f3809d0b5101160138083008a015c0f680ac80af020c73281ed03f9009e021802708d2009c02b8045004202b4255821f175e01862978126804f010c34780430292011401380ed1d39009e0218149008a02544a2806b00c23bfc765802707fa25b4111402797c20a64013800d1ad6316c71882e3052501860228043029201ac056806b0086052417a85bd0ad23bdc77e896f00c23872035c0430292399403581fc812b010c0a48045012a02b405440d1830e00344a581770362078c11c40ad8ad20142054c1fd1cc9025617a85bd00d625bc02181490076097404a85691dfd02562de8043029208cc4a386db0eb602cc0a684250ad202a42ed406b8b7a010c0a482f51cfa39dc73d806112de37aa030c233111e1b6c12d80b2808b010c34780450ac61624035806101da38e2030c0610b1201ac2b08e6880c308cc2c4806b0b7a0bd42b0896f016637940a6860f01a2399c212825080af1a3c021403580c200d2022c5890ac20142021c045019201ac0418057008602b404a8d010ace091c6564095808602542af8045019201ac5bd405784f616ec21c80450192010c07589b9064204f415f89d10656080c1a74045808a015c02285cd008602545b840a99dee17fc77e405182aa039430b40438086020c021804500a2098c5b84057845e33aa028c04500860144673807f19da015c16a4051808a014413a4083839e020c1908f99073202a2068ce39111e399a028c5bd01ce010e0228051019232e40228051019208bc6758107194e331c11980430ace33b2021c0c9008a041c6538c930182010c674824117e501c62b38de480a303440008051197e011465c80cb05650146068827b00a200040228ce70196340464c8071093a0ba405383990ace08b46568b7509a208ec31340719a020a5c67f82330146076c67e82190ea612040d6817b035205dc13c82dd0471014606880510002011464980cb0de5014613280d104f6000406580510abe341a028c2330abe000406582270146029c1c6839900a214a46828753035a097c0d48515095601c40ff426581a2011413282758abe33b2132c0010b7a09d4212804504f633ac11980c10a5e33a413f8ce480a309d421882650ba60142068c28501a20b42159c55f19850a562b18df081a30a1406886f3193103460688295199a08f40438c6f05d605f438182b306420c9441a8cfc852f159c6564295850a034411e855f010e334c63a821705660c84192817d052e3412113c563196505562b3861681a30a140228ced0abe339a035c49b0b7a02cc09e803301a2089c21b82cb02aa01ac1c6835c850b3dfc01985bd0165025604a81c1065502560c380951296258c0bb42598ac2088e2b28f1083fb15a42b085651cfd07a62b485651be105c62b085651c65012e1118170808b0bbc17082ef03d20bbc12c81fd00960a9c1a88045080d012e2de80e7009501fe06088b70066053414a807e80970d4417d804b084a158467e8c99050a33fa17dc0c1008a053421285691962322c1428cae83fb0bbc12c85690ac232ac0228cf8809716f47cc89d104ea0ebc0fe80870a0a012a177c2f505de16ec09e852c85df096417782f38aca330a177c2ef06a2091c15242ef86a2159464f8d071a0a08641198481054a0ed42ac42bb8ad21594720424d8ad22ed2123c13b05ea14dc08381bd0a5a24342c08583099e01c446e865083d316f420940ad92a206240ba82bb015a08e4123824d0c3602440de81e884b3008412c40858b7a0c2a037c08500dd087e10f8608813f14d404f429588160a52101c50d04050b661bb83d485670be416c420b87c20aca055c033015504662dd811880af015c10542598ad2096408384ab0d4614a42dd821f024e2dec2af8b7484b332cc2af8cad04b22da20e2c5b10389087e30688af12e5024e19185a905de197410f40898112024a16fc2191cb50b1e1848036858700cc06042bd8802114426142ad8ad20bfa150c5611d1109b61368ea4852706bc1b38fb6821f24040874291984e) (ReplayFast.packedGroup 6 0x1164c7837f134e22340e182cd054501060e5818306bd008e0208023008a0d442b485650ac201ac12c81071d0501ae01a81c51cf9008e022804106a2008c2b485650ac22ecc5f28be100c7018c073404586a2008c02285690aca15845da810717c50116020807b008200c402282170ac20d440118035026a05f4035809717b9011610b856906a2008c022817d08061c843ab83db0f7610944118bac80f701ec2b0803106a2008c17a80350a6a14b4031806b03aa2f7203dc5610ad20d440118b7f175e14d41298045116e08fc5d682190bfe0c94199817d0e821d5c2a287bb0b560ff40f982430e15018e0ef86210822080414386350349010603180410062050c1a88023020e01ae2b08bde80c70d4401180410ac22ef409a8219177d01162b48bb0808300c41a880230ad22e940a18bb0806b14c417a807d1ede06e2018c03503320d4401840358ad2009c1a88023175500c60068031001a009c23a8b728063009c5d5400d846a009c01a80411d320034019805302b63a1a006c035008237dc0228e39006200d402082f51e363a1c0718d3d006a015c013803500823a642008acf15a6003430982490d8a0a42022c041006a01140318e9a808b01140404063806a010400681571bee038c69e80271d3201ac750821d1d3d01062b480350082018c0838035054d018e01a8ca080831ad423a80ec806b08d40154031801e3dfa015c28b004600ac01a80310082018c03d82f502863c0c2b38f6f1e0901ee2b18eb90d6a331a020c5cd006200d40cc802b001a008c0ab8081008203dc70d81c91a3610042288755013603ea020c02b0046010434081431aba003401181c902ad010601185cd01023adc081802a806300d4015800d0046055c020803100c7158c64986b51c3900c6018856702863c0c39680f10d96063c0698f04806300c4663404180460034015852f0082380470d80631a36100422886290eaa026a020c0230056010434081431aba008c0068063819e055a020c52f00f500d6015800d0046055c01a806300820bd408387150392020c340806b1abd020e0358ebc8083055c2e681c9020e020404180f71a36386c70e840108a2010470f40838b9a0204041406380560034011815705ea39146f286811a5a002c7de40358056003401181570066025401a81c900c63af471086811abd0256006802302ae00ac01a81c90a5e028c0ed823b02e605dc11880951a36386c0f88628812b14bc006802302ae020e0e4807b0d02050c6ae407b82063ada01ac0a51c8900ae006802302ae009c75a8e19005639842b18eef05ea028478d85671dea00d477980f10d96063c3268346806b009c6248ef104660902015c0270ca9008e145802b001a008c01a807b065600ec01380a1012a0cac04181e900c711d403140958d02050c01380a10106038c2b28d6e81070bd47b7407b8ad20204195807b010637a408385611c55020e03d832b004e02840718561031a11443aa8083020e38c46908e2f05c60c32041cdef1a2a026c08e407b80f615840a1807f020e043203fc54d015101ee01380a101c500d601580350ad20bd42b285611ede39440838ecc806b008c015856901020cac03d8de1020e00d203dc56100f6041c23a8ccc80f7393c72481d51c99011615781510bd20182011c02b0656008c2b4856100fd008e01380450656003401d80a100f61ad4011407b801a00ec01380a10ad2008c0838ca880470bd478d85690ac201ec1b38027026202b41e580e30046020a03dc0271836041c628406b847603cc0514045804e15a42b08e47020e3b02015c02b00d6003404a84750d6a15a42b0807b1c96011429b8dea812b00cc006856900f6018c65180450a6e322a022c5610ad203c40a18e7b0d96063c069804480d700ac035800d08ea1ad4068803b019e15a42b08deb01d2392a035c02b0ac215a4019800d004e0bd4040807b1e36013404a836701ca044c08380e3029e05c469080e113e20f2c10d82ab045601aa089c0810c220ffc29b8def0d6237a2072c081012a1584019814301ca041c071810d857a35a2074c569004e03a40b3868281d315a42c7817c81cb020404a81430ad232ba04ac5610ad202541478107032d02562b08033012a041c0718ec71d92352476582190219025e201854e812b15a404a8e4c80c7028c079817f0582018c0ca402b804e00ac35a8475026100ae01585690ac214dc03fc0271bce041c712407b8a6e00ea015c02b020e0392035c57b11c100ae006815d007600cc0138561026202b4760807f07960d9c0718f09004706b40af8d62801b0a2c03580970226008c0068df68047044c03d806b012e3a1c02980e902ba32e40158022822701ac04b8113046a37da089c06b012e057471c85631d3a174465c410d88060d342a7410383aa3aea07ec40104c204aa07dc32b023903de1958e00813b399c2b38f0481270e9c049409780f6000c04b86b500d6331a04bc07b000601ac04e809681eb040c6f2409d88ea331a04bc29f1d7101ee035807b004e1ad4671407b80d6009c77785630caa3982035c28b00d61ad403d400d85ea003203dc0fb01ee03d402980e3056e11f40138561185a09b404e402385ea001c4f68693012e008c086832080570cfc0c9807b005503de03586b501ee01ac07d8027014215a423a847d0ac20a0a07dc06b0ad2)) (q (ReplayFast.packedGroup 6 0x11e02382f501c60b3c0288bef05ea0b3c0a18b5e80a30bd41678bf4808f2dbc662800b047a335c001803b00de2fc2020c04116d2038c65280418042010402380e316da038c02881a104f90146671814319d1011e5b7800b047a3352020c351008200ac5b68023008e00c40a1856119f9011e2dc865d03be188419882da808300840208cc506ce335c66f82b519b901066628351008e00ec4d2827300822dba023c00319ad010618780f302fe04940c582c0805b0224065803a80430084012c02701963352010c02d004e32941a880c10042077c01381b70cc2009428440398ac23ac2016c027194a0d4401380c1004219740ef8117042a009606c82108043009c04c401f88ea007c003802706a6001c010876702f623a4118801f004e0092010c007003e009c07c8569003f001c01380391d1611d40038047058600e400380210076011c0288027003e23a43b380c1046205ec72982ed05f2097410986d91e5627bc0268f1b059e2e0a00fc00700720144010803b004e394c17c856304ba3bf45e78f1b003d008600380470042127c02b81e711d2010403484bd03ae00b202bc5bd004e253c4b6849f128a0b2c22c864d00fa020421187250eed01460038039004e382a023c039008e0144045805680a300e414480478072011c474808b04621d9c0bd8051084e0272028c0711c45011e23a80830073001c02d8007003211d4014c027059100660548096800f001c347801908ea026c2e880288033001c23a85d10d1e006401c804700a21a3c23a80ed008d01460a185690a21011e3a781430e8d00e6028800708ea174401c804706020ab2023c0390032001c23a85d1004603b201cc0070d1e003423a8ba9000e1a3c00685d10ac62f3a00fcf2f035e313200cc0190ad2001c23a85d101fd006600384750ba21a3c07a400788ea0064003801f015239542b48ece803f0ce400cc007003202a400f80070066014400280191ede1d9c0bd88e9046202a401c8de31ca6396c72e80b10fd21b8438f824a80731d9c0bd88e9046202a40308569084e3b5200cc019007239642b08e528073006400380530002027c72140198322001c029807b0689001e00c8007012a001c01c805d0ece05ec4748231025e120201cc0071c1900a6098819a800f0064003801f86a63a2a003c019000e01744748767046205ec00f8025804a15a42138e5a804b15a46f1401f8ece05ec47482310076382c729825d04261b6479582a91da9001e028801900ba079c4748767097a08c4023804100e601b403283970752081c033802d021211bc24780390a4e01a402f8029003e009403c800707120a7429585870c161ddc05e846d07fa0f7439086e30ad2083c16f8de2808f079c25e876711d216e406682150cba011a039ce531c1623a411881e7097a1d9c0208065040e00b401c806900f230f41208ed480bb006402e80f9003215a402ec1211ca5011e2da820900ce0b9201cca5b0b6214bc39e862b0b0200e42bf404183ce04fa00cc0191caa08f4023808e8033010400c823d008e01741384049809202bc352405d847a011c02e8577070d017611e8047070101066f1823d008e1bc200cc351047a011c00c823700ba014411e804701ce276c1bb81810c5e11bc245828d05b20cd402081ad040a0d0c0ce83fd08c60f74335814a80bb38440398df480a311d4069805d00a202a42fb40d380a215c2068c00f1c49014623a8050815b003c7024051815a014434780ac819f003c71940ad88ea02b416940b185da0782056c47500ba014c05680b11c8502b62b380ac816301ec02e40ad80ba014c000809f1d6502a60f388e914aa0e84036810509ea051204dce3b0062398204bc047047902560e68e3a80af0aec02b8e3880bb01740fd83e900bb017404a80518ba207f42e88050812b1a3c02ec05d05a5020e0fe805080d3079c16b405f83ce08dc16b405d847a0b24023c3a103ce2524034804702e900b608882f10215003e2c4800f004e32440078027005a16f402e805f03ba07ec13781a70ac2382c24d85d7113e15f41cf866680bb003c013830680b7016c065400f805a020c0078095012e00343478c95001a07d43478c8d0d1e026c0d0805d0006342202ec0a303a6076c02e86e31156013c27d80d71935026e68b80ef031a010c606812d0556381c2d78d72812f003c041800d0d1e1c1a04ac0830516003e041802d001e158468c8e0d1bfe10040298df51c16002460785631bc606846ba85530d3e0914799400f812a020c007809e81072e542b0807380e62e640168083173603bc04b408380e62e6405f8b9a806b02fc01a40738ac62e4a016c02d004e020a016c1470abe00b4714808301360034053838d014a000c704402d8106026c016807318ed029617a833703b23d7a04dcb670abe11d40418df10ad21a3c71140958ac2382a030c5691c1500b6035802d010601cc00680610086070412b40738d1e0032021c23b0146029c18e81db122e0404027833d01bd00b60168565174100b65cc8095008601ac05180a702de00b400e8097047a37e40298df2805b00b428a8072812f007415c8b96812b2e6401f8b9a80c325d403082030201020e2af8e16807f04dc4ed826b007d02061fc83fb0162103403ec20b088a13bc085407b8002027a022c0450d2901ae03582951c6501ae2b3855f1bd5) (ReplayFast.packedGroup 5 0x157c3408027014231d40718b7a802b032400a8cad017e333200ac03f0abe334a001c0a1016900060008003196d00060008351001a000c5b54001800600040648cb88003000c37780008007000c00080150ad2335200ac0030002324400e8023002a07dc010402385ee00740198f6f19be2fc40d7802319ae021c4588c66804700741eb807b0041007666e801d17e2032c66b81ab0aee331200ec219035e058c362868d1e5e095412e8c7f094219dc1b2810e80070004001802b0ad22dc2001c0010006009c064856319e1000e0008133000200fc0648563199a050c67e4001800232dc0018001004e007465d80531969007600180010066009c03a8b6a8007000465b80011942000c002c00d16d5000e053838d16d600240174001800600146488001004e0ae46478c8b003a00b2002c003000a008c6524015806608341bc801506c1008e00080270572328c1458057003b00cc00082b1014e0e640ec807703450016001801d05860014010ccd700a6331200ec003003a001408384e0803b04e403d4005800a00cc7b78001004e0ae4011801d004200ac5dd4021814e0e340108045005f00bc0184021803a009c00082b916d90076013801d008e00140198f6f00460c5400e8ceb19ca0754674401d8562029c08d833303b1000e00e8c8b19220084001802d9926041c1974003804e325464781a1000631da010c035004200b40158c930ac2018c64c402d81920c5c012c00f1a41008601a8027011a003c64c8c95192e326c35d8301046207c464e401d803a00840168ca5005600e40128c60807300ac02b402d803a00846528027007e00b46548681194500b60138d2f00fe34a2012c027174a1a045d5401d804a00b405f8025005a008400e80a70146002448b80318146074c0ed80d51156013c493833d02a5007611e80ef003900b6012802b005a01445b8402d804200940158027005a31942698c6a805b00b4018868116d900b60138ce9198e050c6714025804200940168c6700720b9c5f84039834231fc0658cd7042e130c34e8f3308063372016c02118ce335410b8040804b00845b78cdd0456009401681a1001204b401c8c3f0a3230d201cc21902fa1c8438180391a1a36a43648db080730aac11582190072351413b8eac807308ac10c804903f23532016c0250556319c6628cd5036a3c6c5f8805906ce00ec0df815e804b0be478d8025009a0302012c02d004a086409a803900b215846a8405780a22ea2010c317004101461808022808f00c46714041826a0262010c0210082011c028805701c62d5c65182f5002208f47f280030075015e04d80b5183501460108041194a))) (q (q (ReplayFast.packedGroup 4 0x8d40034015846a003a002cba9000600145e08b7103ce005200fc1890122248c00f4025804a08d4001816d02c90096003800105f2009c2dd852d0066394c0c882d302320b1c47487670cba10cc04280ab0079002606e80870a2a0022011c6ed0b6e1b3c28b829b11f500862de82f912dd007e06d82670121007605d804a802b009c049401188ea0002007c01f000100362e88000800f001c0004009881a02e2002c5630ad22f3a001c0030aca0932001cbd50ace2ea2000c005192200146468027000a000400e800f001a002406480c7000602842af8e04801f001400885a5000a000400e8107193200540074011803a001406380270366323c00780110571000e01380c9018e033c0018e08803b001400e8021004e038c01980a100ea323a010c00516cd00760028001001e007400680c902d201ac00780c9004a009c0688e33014e0e3405280ad01fa010c6be401d803a15940008005193d0076002801d01922e6a00ec00f19310016002800119c200742b38ca4803b3384083855f19b50056008831d03861a54091812900a9001600a8001000a330c06481d0802b00542b38015000215a467680c9018900560008015005600745bd82a50aca041c673401d8ac209d200ac02701920054050801d19e21a0463780e316e9007600a80270a86) (ReplayFast.packedGroup 3 0x262b18b68800b2e9c2b18bc4800700142b08569001200340018baf17462dfc00580211756003c5d68ba706262ec45d984030d61003e08a85b9003d003601382350ac215a40008de31cb238dc1a48d2a801315842b48009001a009c11a800111d23962006c0090ac215a45d7800b0a6e005c110817902ee079408f80bb0f0900262b08569046200240018baf00162e9c0108bab0a6e088400b831301661dcc0758bb11766006c5d6817b003a19842d58547085a0892005c00d174d00262b08569004e002c11a80070002003c17c80871e363ef472c82d30cba0b1c01b800903ce02142d14005804a00540024027804e)) (q (ReplayFast.packedGroup 2 0x14dc0d381a9016e00140dd8185004605aa002c537037a1b4447d40038006000409d8007000a030a003c003030a00040de8537049e05aa002c2690589000e008800180060014003805b000600140038001003200a2002c003000a14dc00981eb019200645b74005800a08d40048b74800b000c11a868f0009) (ReplayFast.packedGroup 0 0x30002004409d8593037a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28786 : (runProg 6 (evenMask 217) (s28786,get4 s28786 0) p28786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h53 h57 h69 h75 h83 h89 h115 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u11 (R u3 (R u1 Z90 1) 3) 11)
  have u7 := (R u11 (R u3 (R u1 Z99 1) 3) 11)
  have u19 := (R u11 (R u3 (R u1 Z102 1) 3) 11)
  have u35 := (R u11 (R u3 (R u1 Z103 1) 3) 11)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s28786 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5068,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1238 96),(R Z6112 u7 7),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2145,Z6910,Z2145,Z2145⟩,⟨Z3055,Z7523,Z3055,Z3055⟩⟩,⟨⟨Z404,Z5278,Z404,Z404⟩,⟨(R u32 Z1522 32),(R Z6360 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R Z7074 u7 7),Z2315,Z2315⟩,⟨Z3331,(R Z7686 u122 122),Z3331,Z3331⟩⟩,⟨⟨Z654,Z5649,Z654,Z654⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6570 u35 35),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R Z7169 u7 7),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3639,Z7814,Z3639,Z3639⟩⟩,⟨⟨(R Z1015 u4 4),Z5848,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u118 Z1966 118),(R (R Z6755 u4 4) u35 35),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7409,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3879⟩⟩,⟨⟨⟨Z180,Z5133,Z180,Z180⟩,⟨Z1347,(R (R Z6158 u7 7) u122 122),Z1347,Z1347⟩,⟨(R Z2187 u122 122),(R Z6979 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u53 Z3119 53),Z7544,(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨Z489,Z5371,Z489,Z489⟩,⟨(R u96 Z1561 96),(R Z6450 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,(R (R Z7107 u7 7) u89 89),Z2341,Z2341⟩,⟨Z3433,(R Z7710 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z697,Z5700,Z697,Z697⟩,⟨(R (R Z1815 u67 67) u115 115),Z6602,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2483 112),Z7211,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3706⟩,⟨⟨Z1070,(R Z5875 u4 4),Z1070,Z1070⟩,⟨Z2019,(R Z6805 u4 4),Z2019,Z2019⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7440 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4742⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5178,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),Z6204,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2238 u75 75),(R Z7003 u35 35),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3157 u117 117),(R Z7642 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z511,Z5505,Z511,Z511⟩,⟨(R u96 Z1606 96),Z6488,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7125 u7 7) u89 89) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3489,Z7750,Z3489,Z3489⟩⟩,⟨⟨(R Z771 u75 75),Z5744,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1856,Z6650,Z1856,Z1856⟩,⟨Z2647,(R (R Z7245 u89 89) u122 122),Z2647,Z2647⟩,Z3800⟩,⟨⟨(R u118 Z1130 118),(R (R Z5994 u4 4) u35 35),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u48 Z2050 48),(R (R Z6848 u4 4) u35 35),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,Z7464,Z2959,Z2959⟩,Z4906⟩⟩,⟨⟨⟨Z336,Z5240,Z336,Z336⟩,⟨Z1485,Z6310,Z1485,Z1485⟩,⟨(R u112 Z2279 112),(R Z7041 u7 7),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3252,Z7660,Z3252,Z3252⟩⟩,⟨⟨(R Z613 u75 75),Z5618,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1650 96),(R (R Z6524 u89 89) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R (R Z7144 u7 7) u35 35),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3560,(R (R Z7784 u35 35) u122 122),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5787,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6729 u4 4),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u53 (R u49 Z2693 49) 53),Z7271,(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,Z3856⟩,⟨⟨Z1190,Z6042,Z1190,Z1190⟩,⟨Z2110,(R Z6879 u4 4),Z2110,Z2110⟩,⟨Z3028,Z7502,Z3028,Z3028⟩,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5072,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1245 96),(R Z6124 u7 7),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2162,Z6947,Z2162,Z2162⟩,⟨(R Z3099 u122 122),Z7530,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z5304,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1533 32),(R Z6368 u35 35),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2328,(R Z7081 u7 7),Z2328,Z2328⟩,⟨Z3339,(R Z7693 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z665 u69 69),Z5657,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1750,(R Z6576 u35 35),Z1750,Z1750⟩,⟨(R u48 Z2471 48),Z7188,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3656,(R Z7827 u122 122),Z3656,Z3656⟩⟩,⟨⟨(R u83 Z1019 83),Z5852,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1972,(R Z6779 u4 4),Z1972,Z1972⟩,⟨Z2787,(R Z7425 u35 35),Z2787,Z2787⟩,Z4124⟩⟩,⟨⟨⟨Z186,Z5140,Z186,Z186⟩,⟨(R (R Z1356 u89 89) u122 122),(R Z6166 u7 7),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u11 Z2199 11),(R Z6985 u89 89),(R u11 Z2199 11),(R u11 Z2199 11)⟩,⟨Z3132,Z7551,Z3132,Z3132⟩⟩,⟨⟨Z497,Z5400,Z497,Z497⟩,⟨(R u32 Z1576 32),(R Z6458 u35 35),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R Z7111 u7 7),Z2345,Z2345⟩,⟨Z3439,(R Z7729 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z714,Z5707,Z714,Z714⟩,⟨Z1832,Z6616,Z1832,Z1832⟩,⟨(R u113 Z2508 113),Z7228,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3750⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R Z5943 u122 122),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z2023,(R Z6821 u4 4),Z2023,Z2023⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7444 u35 35),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4769⟩⟩,⟨⟨⟨Z287,Z5186,Z287,Z287⟩,⟨(R u96 Z1444 96),Z6218,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),Z7009,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3182 u54 54),Z7646,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u11 (R u3 Z520 3) 11),Z5569,(R u11 (R u3 Z520 3) 11),(R u11 (R u3 Z520 3) 11)⟩,⟨(R u32 Z1629 32),(R Z6496 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R Z7130 u7 7),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3510,(R Z7763 u122 122),Z3510,Z3510⟩⟩,⟨⟨(R Z775 u75 75),Z5748,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1865,Z6672,Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),Z7253,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3829⟩,⟨⟨(R u118 Z1139 118),(R Z6002 u4 4),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2065 112),(R (R Z6854 u4 4) u35 35),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7470,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4915⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5253,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1501,Z6322,Z1501,Z1501⟩,⟨(R u112 Z2286 112),(R Z7045 u7 7),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3264,Z7665,Z3264,Z3264⟩⟩,⟨⟨Z618,Z5629,Z618,Z618⟩,⟨(R u96 Z1654 96),(R Z6536 u35 35),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),(R (R Z7149 u7 7) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3595,(R Z7793 u35 35),Z3595,Z3595⟩⟩,⟨⟨Z927,Z5813,Z927,Z927⟩,⟨Z1937,(R (R Z6736 u4 4) u7 7),Z1937,Z1937⟩,⟨(R u53 (R u49 Z2700 49) 53),(R Z7287 u122 122),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩,Z3861⟩,⟨⟨Z1198,(R Z6066 u35 35),Z1198,Z1198⟩,⟨Z2119,(R Z6887 u7 7),Z2119,Z2119⟩,⟨Z3035,Z7506,Z3035,Z3035⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5091,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6134 u7 7) u35 35),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2169,Z6953,Z2169,Z2169⟩,⟨(R Z3104 u122 122),(R Z7535 u35 35),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z472,Z5312,Z472,Z472⟩,⟨(R u96 Z1547 96),Z6376,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,(R (R Z7086 u7 7) u35 35),Z2332,Z2332⟩,⟨Z3394,(R (R Z7701 u35 35) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R Z670 u69 69),Z5671,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1759,(R (R Z6590 u35 35) u122 122),Z1759,Z1759⟩,⟨(R u112 Z2475 112),Z7198,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3675,Z7851,Z3675,Z3675⟩⟩,⟨⟨(R u83 Z1024 83),Z5865,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z2007,(R Z6786 u4 4),Z2007,Z2007⟩,⟨Z2795,Z7430,Z2795,Z2795⟩,Z4444⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5144,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1360,Z6180,Z1360,Z1360⟩,⟨Z2217,(R Z6990 u89 89),Z2217,Z2217⟩,⟨Z3138,Z7562,Z3138,Z3138⟩⟩,⟨⟨Z503,Z5414,Z503,Z503⟩,⟨(R u32 Z1582 32),Z6466,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R Z7116 u7 7),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3452,(R Z7737 u35 35),Z3452,Z3452⟩⟩,⟨⟨Z720,Z5715,Z720,Z720⟩,⟨Z1845,Z6628,Z1845,Z1845⟩,⟨(R u113 Z2551 113),Z7232,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩,⟨⟨(R Z1119 u54 54),(R (R Z5960 u4 4) u7 7),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2028,(R (R Z6826 u4 4) u122 122),Z2028,Z2028⟩,⟨(R u118 Z2867 118),(R Z7454 u35 35),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z4831⟩⟩,⟨⟨⟨Z292,Z5203,Z292,Z292⟩,⟨(R u96 Z1452 96),Z6228,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),Z7018,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3207 u122 122),Z7651,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u11 (R u3 Z530 3) 11),Z5591,(R u11 (R u3 Z530 3) 11),(R u11 (R u3 Z530 3) 11)⟩,⟨(R u32 Z1642 32),(R Z6502 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),(R Z7135 u7 7),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3525,(R Z7770 u35 35),Z3525,Z3525⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5752,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,(R Z6706 u122 122),Z1871,Z1871⟩,⟨Z2673,(R Z7261 u35 35),Z2673,Z2673⟩,Z3842⟩,⟨⟨Z1148,(R Z6016 u4 4),Z1148,Z1148⟩,⟨(R u112 Z2073 112),(R (R Z6860 u4 4) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,Z7478,Z3006,Z3006⟩,Z4926⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u7 7),Z5261,(R (R Z374 u4 4) u7 7),(R (R Z374 u4 4) u7 7)⟩,⟨Z1508,Z6334,Z1508,Z1508⟩,⟨Z2302,(R (R Z7050 u7 7) u122 122),Z2302,Z2302⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7670 u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z634,Z5634,Z634,Z634⟩,⟨(R u96 Z1658 96),Z6544,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),(R Z7154 u7 7),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3616,(R Z7800 u122 122),Z3616,Z3616⟩⟩,⟨⟨(R Z934 u81 81),Z5827,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u118 Z1953 118),(R (R Z6740 u4 4) u7 7),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2774 118),Z7399,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3866⟩,⟨⟨(R u32 Z1215 32),Z6088,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2128,(R (R Z6892 u7 7) u35 35),Z2128,Z2128⟩,⟨Z3044,Z7511,Z3044,Z3044⟩,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1316,(R Z6144 u7 7),Z1316,Z1316⟩,⟨(R Z2183 u122 122),(R Z6973 u35 35),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3109,Z7539,Z3109,Z3109⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5363,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),(R Z6392 u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2337,(R Z7091 u7 7),Z2337,Z2337⟩,⟨Z3412,(R Z7705 u89 89),Z3412,Z3412⟩⟩,⟨⟨Z679,Z5692,Z679,Z679⟩,⟨Z1763,(R Z6597 u35 35),Z1763,Z1763⟩,⟨(R u112 Z2479 112),(R Z7206 u35 35),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3699⟩,⟨⟨Z1042,Z5869,Z1042,Z1042⟩,⟨Z2014,(R (R Z6797 u4 4) u35 35),Z2014,Z2014⟩,⟨Z2821,(R (R Z7435 u35 35) u89 89),Z2821,Z2821⟩,Z4720⟩⟩,⟨⟨⟨Z261,Z5158,Z261,Z261⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6192 u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2229,Z6995,Z2229,Z2229⟩,⟨(R Z3152 u117 117),(R Z7635 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z507,Z5436,Z507,Z507⟩,⟨(R u96 Z1602 96),Z6480,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R (R Z7120 u7 7) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3460,Z7744,Z3460,Z3460⟩⟩,⟨⟨(R u11 Z737 11),Z5733,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨Z1851,(R Z6642 u122 122),Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z7237,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3764⟩,⟨⟨(R u118 Z1125 118),(R Z5984 u4 4),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u48 Z2044 48),(R (R (R Z6836 u4 4) u89 89) u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),(R Z7459 u35 35),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4873⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5224,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1480,Z6302,Z1480,Z1480⟩,⟨(R u112 Z2269 112),(R Z7031 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,(R Z7656 u35 35),Z3234,Z3234⟩⟩,⟨⟨(R Z591 u4 4),Z5602,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1646 96),(R Z6508 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),(R (R Z7139 u7 7) u35 35),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3553,(R Z7775 u35 35),Z3553,Z3553⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5782,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6720 u4 4) u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2677 u115 115),Z7265,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3850⟩,⟨⟨(R u83 Z1181 83),(R Z6026 u4 4),(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6867 u4 4),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7486 u122 122),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4979⟩⟩,⟨⟨⟨Z380,Z5265,Z380,Z380⟩,⟨(R Z1515 u89 89),Z6342,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2311,(R Z7070 u7 7),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7675 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5644,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6560 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),(R Z7159 u7 7),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3620,(R Z7805 u122 122),Z3620,Z3620⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5840,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1957,(R (R Z6746 u4 4) u7 7),Z1957,Z1957⟩,⟨(R u118 Z2778 118),Z7404,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3875⟩,⟨⟨(R u96 Z1229 96),Z6098,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2134,(R (R Z6898 u7 7) u122 122),Z2134,Z2134⟩,⟨(R Z3050 u115 115),(R Z7515 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5069,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1241 96),(R Z6114 u7 7),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2146,Z6915,Z2146,Z2146⟩,⟨Z3075,Z7524,Z3075,Z3075⟩⟩,⟨⟨Z405,Z5280,Z405,Z405⟩,⟨(R u32 Z1523 32),Z6362,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,(R Z7075 u7 7),Z2319,Z2319⟩,⟨Z3333,Z7687,Z3333,Z3333⟩⟩,⟨⟨Z656,Z5650,Z656,Z656⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6571 u35 35),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R (R Z7170 u7 7) u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3641,(R Z7815 u122 122),Z3641,Z3641⟩⟩,⟨⟨(R u83 Z1016 83),Z5849,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u118 Z1967 118),(R Z6756 u4 4),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7410,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3880⟩⟩,⟨⟨⟨Z183,Z5137,Z183,Z183⟩,⟨Z1350,(R (R Z6160 u7 7) u122 122),Z1350,Z1350⟩,⟨(R Z2188 u122 122),(R Z6982 u89 89),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u53 Z3120 53),Z7545,(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨Z491,Z5372,Z491,Z491⟩,⟨(R u32 Z1573 32),(R Z6452 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R Z7108 u7 7),Z2342,Z2342⟩,⟨Z3434,(R Z7711 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z702,Z5701,Z702,Z702⟩,⟨(R (R Z1817 u67 67) u115 115),Z6604,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2484 112),(R Z7212 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3708⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5879,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2020,(R (R Z6818 u4 4) u89 89),Z2020,Z2020⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7441 u89 89) u122 122),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4751⟩⟩,⟨⟨⟨Z284,Z5183,Z284,Z284⟩,⟨(R u32 Z1431 32),Z6206,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2239 u75 75),(R Z7005 u35 35),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3158,(R Z7643 u35 35),Z3158,Z3158⟩⟩,⟨⟨(R u11 (R u3 Z517 3) 11),Z5508,(R u11 (R u3 Z517 3) 11),(R u11 (R u3 Z517 3) 11)⟩,⟨(R u96 Z1607 96),Z6490,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),(R (R Z7127 u7 7) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3493,(R Z7751 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R Z772 u75 75),Z5745,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1858,Z6652,Z1858,Z1858⟩,⟨Z2648,(R Z7246 u89 89),Z2648,Z2648⟩,Z3823⟩,⟨⟨(R u118 Z1131 118),(R (R Z5996 u4 4) u35 35),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u112 Z2058 112),(R (R Z6850 u4 4) u35 35),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,(R Z7465 u122 122),Z2962,Z2962⟩,Z4910⟩⟩,⟨⟨⟨Z346,Z5241,Z346,Z346⟩,⟨Z1486,(R Z6314 u35 35),Z1486,Z1486⟩,⟨(R u112 Z2280 112),(R (R Z7042 u7 7) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3260,Z7661,Z3260,Z3260⟩⟩,⟨⟨(R Z614 u75 75),Z5624,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1651 96),(R Z6530 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2427,(R Z7145 u7 7),Z2427,Z2427⟩,⟨Z3561,(R Z7785 u35 35),Z3561,Z3561⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5788,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6731 u4 4) u7 7),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u53 (R u49 Z2694 49) 53),Z7274,(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩,Z3857⟩,⟨⟨(R u83 Z1191 83),Z6054,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2112,(R Z6880 u4 4),Z2112,Z2112⟩,⟨Z3029,(R Z7503 u35 35),Z3029,Z3029⟩,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5077,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1247 96),(R (R Z6126 u7 7) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2164,(R Z6948 u89 89),Z2164,Z2164⟩,⟨(R Z3100 u122 122),(R Z7531 u35 35),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z5305,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1534 32),Z6370,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,(R Z7083 u7 7),Z2329,Z2329⟩,⟨Z3375,(R (R Z7697 u35 35) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R Z666 u69 69),Z5658,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1751,(R Z6580 u35 35),Z1751,Z1751⟩,⟨(R u112 Z2472 112),Z7190,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3660,Z7828,Z3660,Z3660⟩⟩,⟨⟨(R u83 Z1021 83),Z5859,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1977,(R Z6781 u4 4),Z1977,Z1977⟩,⟨(R u53 Z2789 53),Z7426,(R u53 Z2789 53),(R u53 Z2789 53)⟩,Z4172⟩⟩,⟨⟨⟨Z187,Z5141,Z187,Z187⟩,⟨(R (R Z1357 u89 89) u122 122),(R Z6168 u7 7),(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u11 Z2202 11),(R Z6986 u89 89),(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3134,Z7553,Z3134,Z3134⟩⟩,⟨⟨Z498,Z5410,Z498,Z498⟩,⟨(R u32 Z1578 32),(R Z6460 u35 35),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2346,(R Z7112 u7 7),Z2346,Z2346⟩,⟨Z3445,(R Z7733 u35 35),Z3445,Z3445⟩⟩,⟨⟨Z715,Z5712,Z715,Z715⟩,⟨(R Z1839 u35 35),(R Z6618 u122 122),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2509 113),(R Z7229 u35 35),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3752⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R Z5954 u4 4),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z2024,(R Z6822 u4 4),Z2024,Z2024⟩,⟨Z2840,Z7445,Z2840,Z2840⟩,Z4773⟩⟩,⟨⟨⟨Z288,Z5189,Z288,Z288⟩,⟨(R u96 Z1445 96),Z6220,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z7010,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3184 u54 54),Z7648,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u11 (R u3 Z521 3) 11),Z5570,(R u11 (R u3 Z521 3) 11),(R u11 (R u3 Z521 3) 11)⟩,⟨(R u32 Z1632 32),(R (R Z6498 u35 35) u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),(R Z7131 u7 7),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3512,Z7764,Z3512,Z3512⟩⟩,⟨⟨Z777,Z5749,Z777,Z777⟩,⟨Z1866,(R Z6692 u122 122),Z1866,Z1866⟩,⟨Z2667,(R Z7257 u35 35),Z2667,Z2667⟩,Z3830⟩,⟨⟨(R u118 Z1140 118),(R Z6004 u4 4),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2067 112),(R (R Z6855 u4 4) u35 35),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7471 u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4916⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5258,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1502,Z6324,Z1502,Z1502⟩,⟨(R u112 Z2287 112),(R Z7046 u7 7),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7666,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z621,Z5631,Z621,Z621⟩,⟨(R u96 Z1655 96),Z6538,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R Z7150 u7 7),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3613,(R (R Z7794 u35 35) u122 122),Z3613,Z3613⟩⟩,⟨⟨(R Z931 u81 81),Z5815,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1948 u54 54),(R (R (R Z6737 u4 4) u7 7) u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2771 118),Z7288,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3862⟩,⟨⟨(R u32 Z1203 32),Z6070,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2121,(R Z6889 u7 7),Z2121,Z2121⟩,⟨Z3037,Z7508,Z3037,Z3037⟩,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5100,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6138 u7 7),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2171,Z6955,Z2171,Z2171⟩,⟨Z3105,(R (R Z7536 u35 35) u122 122),Z3105,Z3105⟩⟩,⟨⟨Z475,Z5342,Z475,Z475⟩,⟨(R u96 Z1548 96),Z6380,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R Z7087 u7 7),Z2333,Z2333⟩,⟨Z3395,(R (R (R Z7702 u35 35) u89 89) u122 122),Z3395,Z3395⟩⟩,⟨⟨Z671,Z5681,Z671,Z671⟩,⟨Z1760,(R (R Z6592 u35 35) u122 122),Z1760,Z1760⟩,⟨(R u112 Z2476 112),Z7201,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3677⟩,⟨⟨(R u83 Z1025 83),Z5866,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z2009,(R Z6794 u4 4),Z2009,Z2009⟩,⟨Z2797,(R Z7431 u122 122),Z2797,Z2797⟩,Z4512⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5145,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u11 Z1376 11),Z6186,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2218,(R Z6991 u89 89),Z2218,Z2218⟩,⟨Z3141,Z7563,Z3141,Z3141⟩⟩,⟨⟨Z504,Z5415,Z504,Z504⟩,⟨(R u96 Z1599 96),Z6468,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),(R Z7117 u7 7),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3454,(R Z7740 u35 35),Z3454,Z3454⟩⟩,⟨⟨Z721,Z5716,Z721,Z721⟩,⟨Z1846,Z6632,Z1846,Z1846⟩,⟨(R u113 Z2552 113),Z7234,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3761⟩,⟨⟨(R Z1121 u54 54),(R Z5964 u4 4),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2035 48),(R Z6827 u4 4),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2869 118),(R Z7455 u35 35),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z4848⟩⟩,⟨⟨⟨Z293,Z5211,Z293,Z293⟩,⟨(R u96 Z1457 96),Z6230,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z7020,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,(R Z7652 u35 35),Z3211,Z3211⟩⟩,⟨⟨(R u11 Z531 11),Z5592,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1643 96),(R Z6503 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),(R Z7136 u7 7),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3528,(R Z7772 u35 35),Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5760,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1873,(R Z6708 u122 122),Z1873,Z1873⟩,⟨Z2674,(R (R Z7262 u35 35) u122 122),Z2674,Z2674⟩,Z3847⟩,⟨⟨(R u83 Z1175 83),(R (R Z6018 u4 4) u122 122),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u112 Z2074 112),(R Z6861 u4 4),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,(R Z7483 u122 122),Z3009,Z3009⟩,Z4930⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5262,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1512,Z6336,Z1512,Z1512⟩,⟨Z2307,(R Z7051 u7 7),Z2307,Z2307⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7671,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5635,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6548,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2436 112),(R (R Z7155 u7 7) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3617,Z7801,Z3617,Z3617⟩⟩,⟨⟨(R u83 Z967 83),Z5834,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1954,(R (R Z6741 u4 4) u7 7),Z1954,Z1954⟩,⟨(R u118 Z2775 118),Z7401,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3868⟩,⟨⟨(R u32 Z1218 32),(R Z6090 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2130,(R Z6893 u7 7),Z2130,Z2130⟩,⟨(R Z3046 u115 115),(R Z7512 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5120,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1317,(R Z6148 u7 7),Z1317,Z1317⟩,⟨Z2184,Z6975,Z2184,Z2184⟩,⟨(R u53 Z3113 53),Z7540,(R u53 Z3113 53),(R u53 Z3113 53)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5368,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),Z6396,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,(R (R Z7092 u7 7) u122 122),Z2338,Z2338⟩,⟨Z3417,(R Z7706 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z680,Z5693,Z680,Z680⟩,⟨Z1796,(R Z6598 u35 35),Z1796,Z1796⟩,⟨(R u112 Z2480 112),Z7207,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3701⟩,⟨⟨(R u53 Z1046 53),Z5870,(R u53 Z1046 53),(R u53 Z1046 53)⟩,⟨Z2015,(R Z6798 u4 4),Z2015,Z2015⟩,⟨Z2822,(R Z7436 u89 89),Z2822,Z2822⟩,Z4732⟩⟩,⟨⟨⟨Z262,Z5160,Z262,Z262⟩,⟨(R u32 Z1419 32),Z6194,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2232,Z6997,Z2232,Z2232⟩,⟨(R Z3153 u117 117),(R Z7636 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z508,Z5459,Z508,Z508⟩,⟨(R u96 Z1603 96),(R Z6482 u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R (R Z7121 u7 7) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3465,(R Z7745 u122 122),Z3465,Z3465⟩⟩,⟨⟨Z740,Z5735,Z740,Z740⟩,⟨Z1852,(R Z6644 u122 122),Z1852,Z1852⟩,⟨Z2628,(R (R Z7239 u35 35) u89 89),Z2628,Z2628⟩,Z3794⟩,⟨⟨Z1126,(R (R Z5986 u4 4) u89 89),Z1126,Z1126⟩,⟨(R u48 Z2045 48),(R Z6840 u4 4),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),(R Z7460 u35 35),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4900⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5230,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1482,Z6304,Z1482,Z1482⟩,⟨(R u112 Z2273 112),Z7032,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3235,(R (R Z7657 u35 35) u122 122),Z3235,Z3235⟩⟩,⟨⟨Z605,Z5603,Z605,Z605⟩,⟨(R u96 Z1647 96),(R Z6512 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),(R (R Z7141 u7 7) u35 35),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3555,(R Z7776 u35 35),Z3555,Z3555⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5784,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1899,(R (R Z6722 u4 4) u35 35),Z1899,Z1899⟩,⟨(R Z2678 u115 115),Z7268,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3852⟩,⟨⟨(R u83 Z1185 83),(R Z6028 u4 4),(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6868 u4 4),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7487 u122 122),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4980⟩⟩,⟨⟨⟨Z391,Z5266,Z391,Z391⟩,⟨(R Z1517 u89 89),Z6346,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2312,(R (R Z7071 u7 7) u89 89),Z2312,Z2312⟩,⟨Z3318,(R Z7682 u122 122),Z3318,Z3318⟩⟩,⟨⟨Z645,Z5645,Z645,Z645⟩,⟨Z1712,Z6564,Z1712,Z1712⟩,⟨(R u48 Z2458 48),(R (R Z7160 u7 7) u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3632,Z7806,Z3632,Z3632⟩⟩,⟨⟨Z989,Z5843,Z989,Z989⟩,⟨(R u118 Z1958 118),(R (R Z6747 u4 4) u7 7),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2779 118),Z7405,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3876⟩,⟨⟨(R u96 Z1232 96),Z6100,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2135,Z6903,Z2135,Z2135⟩,⟨(R Z3051 u115 115),(R Z7518 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5070,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1242 96),(R Z6116 u7 7),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2156,(R Z6937 u35 35),Z2156,Z2156⟩,⟨Z3077,Z7527,Z3077,Z3077⟩⟩,⟨⟨(R u65 Z437 65),Z5298,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1531 32),Z6364,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2326,(R Z7078 u7 7),Z2326,Z2326⟩,⟨Z3335,(R (R Z7688 u35 35) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z657,Z5651,Z657,Z657⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6572 u35 35),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2468 48),(R (R Z7171 u7 7) u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3653,(R Z7816 u122 122),Z3653,Z3653⟩⟩,⟨⟨(R u83 Z1017 83),Z5850,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u118 Z1969 118),(R Z6760 u4 4),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7423 u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3881⟩⟩,⟨⟨⟨Z184,Z5138,Z184,Z184⟩,⟨(R Z1354 u89 89),(R Z6162 u7 7),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2189,(R (R Z6983 u35 35) u89 89),Z2189,Z2189⟩,⟨Z3121,Z7548,Z3121,Z3121⟩⟩,⟨⟨Z492,Z5381,Z492,Z492⟩,⟨(R u32 Z1574 32),Z6454,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,(R (R Z7109 u7 7) u35 35),Z2343,Z2343⟩,⟨Z3436,(R Z7714 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z703,Z5704,Z703,Z703⟩,⟨Z1818,Z6606,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z7213,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3710⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z5882 u7 7),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2021,(R Z6819 u4 4),Z2021,Z2021⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7442 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4757⟩⟩,⟨⟨⟨Z285,Z5184,Z285,Z285⟩,⟨(R u32 Z1432 32),Z6208,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2240 u75 75),(R (R Z7006 u35 35) u122 122),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3164,Z7644,Z3164,Z3164⟩⟩,⟨⟨(R u11 Z518 11),Z5514,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1627 32),Z6492,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),(R (R Z7128 u7 7) u35 35),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3495,Z7752,Z3495,Z3495⟩⟩,⟨⟨(R Z773 u75 75),Z5746,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1859,Z6660,Z1859,Z1859⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7248 u35 35),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3827⟩,⟨⟨(R u118 Z1134 118),(R Z5998 u4 4),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2061 112),(R (R Z6852 u4 4) u35 35),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7466,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4911⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5242,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1490,Z6317,Z1490,Z1490⟩,⟨(R u112 Z2281 112),(R Z7043 u7 7),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3261,Z7663,Z3261,Z3261⟩⟩,⟨⟨(R Z616 u75 75),Z5625,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1652 96),(R Z6532 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R Z7146 u7 7),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3564,(R (R Z7791 u35 35) u122 122),Z3564,Z3564⟩⟩,⟨⟨Z920,Z5797,Z920,Z920⟩,⟨Z1924,(R (R Z6733 u4 4) u7 7),Z1924,Z1924⟩,⟨(R u53 (R u49 Z2698 49) 53),Z7277,(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,Z3859⟩,⟨⟨(R u83 Z1192 83),(R Z6058 u89 89),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2113,(R Z6883 u4 4),Z2113,Z2113⟩,⟨Z3031,Z7504,Z3031,Z3031⟩,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5083,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1255,(R Z6130 u7 7),Z1255,Z1255⟩,⟨Z2166,Z6949,Z2166,Z2166⟩,⟨(R Z3101 u122 122),(R Z7532 u35 35),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z459,Z5306,Z459,Z459⟩,⟨(R u32 Z1535 32),Z6372,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2330,(R (R Z7084 u7 7) u89 89),Z2330,Z2330⟩,⟨Z3378,(R (R Z7698 u35 35) u89 89),Z3378,Z3378⟩⟩,⟨⟨(R Z668 u69 69),Z5661,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1753,(R Z6586 u35 35),Z1753,Z1753⟩,⟨(R u112 Z2473 112),(R Z7193 u35 35),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3661,Z7829,Z3661,Z3661⟩⟩,⟨⟨(R u83 Z1022 83),Z5862,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z2004,(R (R Z6784 u4 4) u35 35),Z2004,Z2004⟩,⟨(R u53 Z2790 53),Z7427,(R u53 Z2790 53),(R u53 Z2790 53)⟩,Z4212⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5142,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1358 u89 89) u122 122),Z6174,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u11 Z2205 11),(R Z6988 u89 89),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3135,Z7555,Z3135,Z3135⟩⟩,⟨⟨Z500,Z5411,Z500,Z500⟩,⟨(R u32 Z1580 32),Z6462,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2347,(R Z7114 u7 7),Z2347,Z2347⟩,⟨Z3447,(R Z7734 u35 35),Z3447,Z3447⟩⟩,⟨⟨Z718,Z5713,Z718,Z718⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z6620 u122 122),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z7230,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3756⟩,⟨⟨Z1095,(R Z5956 u4 4),Z1095,Z1095⟩,⟨Z2025,(R Z6823 u4 4),Z2025,Z2025⟩,⟨(R Z2864 u54 54),(R Z7450 u122 122),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4775⟩⟩,⟨⟨⟨Z289,Z5192,Z289,Z289⟩,⟨(R u96 Z1446 96),(R Z6222 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),Z7012,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3192 118),(R Z7649 u122 122),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u11 Z522 11),Z5583,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1633 32),(R (R Z6500 u35 35) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),(R Z7133 u7 7),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3514,Z7765,Z3514,Z3514⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5750,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1869,Z6696,Z1869,Z1869⟩,⟨Z2671,(R Z7258 u35 35),Z2671,Z2671⟩,Z3831⟩,⟨⟨(R u118 Z1141 118),(R Z6008 u4 4),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2070 112),(R Z6856 u4 4),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,Z7473,Z2999,Z2999⟩,Z4924⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5259,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1506,Z6326,Z1506,Z1506⟩,⟨Z2292,(R Z7047 u7 7),Z2292,Z2292⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7667,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z622,Z5632,Z622,Z622⟩,⟨(R u96 Z1656 96),Z6540,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R Z7151 u7 7),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3614,(R (R Z7795 u35 35) u122 122),Z3614,Z3614⟩⟩,⟨⟨(R Z932 u81 81),Z5816,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1950 u54 54),(R (R Z6738 u4 4) u7 7),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2772 118),Z7289,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3863⟩,⟨⟨(R u32 Z1209 32),Z6074,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2122,(R (R Z6890 u7 7) u89 89),Z2122,Z2122⟩,⟨Z3038,(R Z7509 u122 122),Z3038,Z3038⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5104,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R Z6140 u7 7),Z1307,Z1307⟩,⟨Z2177,Z6958,Z2177,Z2177⟩,⟨(R u53 Z3107 53),(R Z7537 u35 35),(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨Z478,Z5349,Z478,Z478⟩,⟨(R u96 Z1549 96),Z6386,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R Z7088 u7 7),Z2335,Z2335⟩,⟨Z3397,(R (R Z7703 u35 35) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z676,Z5684,Z676,Z676⟩,⟨Z1761,(R Z6594 u35 35),Z1761,Z1761⟩,⟨(R u112 Z2477 112),Z7203,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3679⟩,⟨⟨Z1031,Z5867,Z1031,Z1031⟩,⟨Z2010,(R (R Z6795 u4 4) u89 89),Z2010,Z2010⟩,⟨(R u53 Z2801 53),Z7432,(R u53 Z2801 53),(R u53 Z2801 53)⟩,Z4536⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5146,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u83 Z1395 83),Z6188,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2223,(R Z6992 u35 35),Z2223,Z2223⟩,⟨Z3144,(R Z7633 u89 89),Z3144,Z3144⟩⟩,⟨⟨Z505,Z5416,Z505,Z505⟩,⟨(R u96 Z1600 96),Z6472,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),(R (R Z7118 u7 7) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3455,Z7741,Z3455,Z3455⟩⟩,⟨⟨Z723,Z5718,Z723,Z723⟩,⟨Z1847,Z6638,Z1847,Z1847⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7235 u122 122),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3762⟩,⟨⟨Z1122,(R Z5970 u4 4),Z1122,Z1122⟩,⟨(R u48 Z2039 48),(R Z6828 u4 4),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2870 118),(R Z7457 u35 35),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z4852⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5213,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1466,Z6232,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z7021,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3222,(R Z7653 u35 35),Z3222,Z3222⟩⟩,⟨⟨(R u11 (R u3 Z532 3) 11),Z5597,(R u11 (R u3 Z532 3) 11),(R u11 (R u3 Z532 3) 11)⟩,⟨(R u96 Z1644 96),(R Z6504 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R (R Z7137 u7 7) u35 35),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3533,(R (R Z7773 u35 35) u122 122),Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5771,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u53 Z1874 53),Z6712,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2675 u115 115),(R Z7263 u35 35),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3848⟩,⟨⟨Z1178,(R (R Z6020 u4 4) u122 122),Z1178,Z1178⟩,⟨(R u112 Z2076 112),(R Z6862 u4 4),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,Z7484,Z3018,Z3018⟩,Z4932⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5263,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨(R Z1513 u89 89),(R Z6338 u122 122),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2308,(R Z7052 u7 7),Z2308,Z2308⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7672,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5636,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6556,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2437 112),(R Z7156 u7 7),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3618,Z7802,Z3618,Z3618⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5836,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1955,(R (R Z6744 u4 4) u7 7),Z1955,Z1955⟩,⟨(R u118 Z2776 118),(R Z7402 u35 35),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3873⟩,⟨⟨(R u32 Z1219 32),(R Z6092 u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2131,(R Z6894 u7 7),Z2131,Z2131⟩,⟨(R Z3047 u115 115),(R (R Z7513 u35 35) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨Z87,Z5127,Z87,Z87⟩,⟨Z1327,(R Z6154 u7 7),Z1327,Z1327⟩,⟨(R Z2185 u122 122),Z6976,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u53 Z3114 53),Z7542,(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨Z486,Z5369,Z486,Z486⟩,⟨(R u96 Z1559 96),Z6398,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,(R Z7093 u7 7),Z2339,Z2339⟩,⟨Z3418,(R Z7708 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z694,Z5695,Z694,Z694⟩,⟨(R Z1812 u115 115),(R Z6599 u35 35),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2481 112),Z7208,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3703⟩,⟨⟨(R u53 Z1051 53),Z5871,(R u53 Z1051 53),(R u53 Z1051 53)⟩,⟨Z2016,(R Z6802 u4 4),Z2016,Z2016⟩,⟨Z2823,(R Z7437 u89 89),Z2823,Z2823⟩,Z4733⟩⟩,⟨⟨⟨Z263,Z5162,Z263,Z263⟩,⟨(R u32 Z1425 32),(R Z6198 u35 35),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,(R Z7001 u35 35),Z2236,Z2236⟩,⟨(R Z3155 u117 117),(R Z7639 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z509,Z5478,Z509,Z509⟩,⟨(R u96 Z1604 96),(R Z6484 u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R (R Z7122 u7 7) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3467,Z7746,Z3467,Z3467⟩⟩,⟨⟨(R Z748 u7 7),Z5736,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z1853,Z6646,Z1853,Z1853⟩,⟨Z2645,(R Z7240 u89 89),Z2645,Z2645⟩,Z3797⟩,⟨⟨(R u118 Z1128 118),(R Z5990 u4 4),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u48 Z2047 48),(R Z6844 u4 4),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2936 113),Z7461,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4903⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5235,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1483,(R Z6306 u89 89),Z1483,Z1483⟩,⟨(R u112 Z2274 112),(R Z7038 u7 7),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3248,(R Z7658 u35 35),Z3248,Z3248⟩⟩,⟨⟨Z606,Z5613,Z606,Z606⟩,⟨(R u96 Z1648 96),(R Z6520 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7142 u7 7) u35 35) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3557,(R Z7778 u35 35),Z3557,Z3557⟩⟩,⟨⟨Z883,Z5785,Z883,Z883⟩,⟨(R Z1919 u69 69),(R Z6724 u4 4),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2679 u115 115),(R Z7269 u122 122),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3854⟩,⟨⟨(R u83 Z1186 83),(R Z6030 u7 7),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6870 u4 4),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7488,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4984⟩⟩,⟨⟨⟨Z392,Z5267,Z392,Z392⟩,⟨(R Z1518 u89 89),Z6348,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2313,(R Z7072 u7 7),Z2313,Z2313⟩,⟨Z3324,Z7683,Z3324,Z3324⟩⟩,⟨⟨Z650,Z5646,Z650,Z650⟩,⟨(R (R Z1733 u33 33) u50 50),Z6566,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R (R Z7167 u7 7) u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3635,(R Z7812 u122 122),Z3635,Z3635⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5844,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1959,(R Z6750 u4 4),Z1959,Z1959⟩,⟨(R u118 Z2780 118),Z7407,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3877⟩,⟨⟨(R u96 Z1235 96),(R Z6102 u7 7),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R Z6906 u89 89),Z2136,Z2136⟩,⟨Z3052,(R Z7521 u89 89),Z3052,Z3052⟩,Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z5071,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u96 Z1244 96),(R Z6122 u7 7),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,Z6940,Z2159,Z2159⟩,⟨Z3078,(R Z7528 u122 122),Z3078,Z3078⟩⟩,⟨⟨(R u65 Z441 65),Z5303,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1532 32),(R Z6366 u35 35),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,(R (R Z7079 u7 7) u122 122),Z2327,Z2327⟩,⟨Z3337,(R Z7689 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z663,Z5652,Z663,Z663⟩,⟨Z1749,(R Z6574 u35 35),Z1749,Z1749⟩,⟨(R u48 Z2469 48),(R Z7172 u7 7),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3654,Z7819,Z3654,Z3654⟩⟩,⟨⟨(R u83 Z1018 83),Z5851,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u118 Z1970 118),(R Z6763 u4 4),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7424,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3886⟩⟩,⟨⟨⟨Z185,Z5139,Z185,Z185⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z6164 u7 7),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u11 Z2193 11),(R Z6984 u89 89),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R u53 Z3125 53),(R Z7549 u122 122),(R u53 Z3125 53),(R u53 Z3125 53)⟩⟩,⟨⟨Z495,Z5389,Z495,Z495⟩,⟨(R u32 Z1575 32),Z6456,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R Z7110 u7 7),Z2344,Z2344⟩,⟨Z3437,(R (R Z7727 u89 89) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z706,Z5706,Z706,Z706⟩,⟨Z1830,Z6608,Z1830,Z1830⟩,⟨(R u112 Z2487 112),(R Z7227 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3735⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R Z5942 u122 122),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z2022,(R (R Z6820 u4 4) u35 35),Z2022,Z2022⟩,⟨(R Z2838 u115 115),(R Z7443 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4763⟩⟩,⟨⟨⟨Z286,Z5185,Z286,Z286⟩,⟨(R u96 Z1440 96),Z6212,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2241 u75 75),(R Z7007 u35 35),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3181,Z7645,Z3181,Z3181⟩⟩,⟨⟨(R u11 Z519 11),Z5537,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1628 32),(R Z6494 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R Z7129 u7 7),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3496,Z7755,Z3496,Z3496⟩⟩,⟨⟨Z774,Z5747,Z774,Z774⟩,⟨Z1860,(R Z6664 u122 122),Z1860,Z1860⟩,⟨(R (R Z2650 u50 50) u51 51),Z7249,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3828⟩,⟨⟨(R u118 Z1137 118),(R Z6000 u4 4),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2064 112),(R (R (R Z6853 u4 4) u35 35) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7467,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4912⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5247,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1500,Z6318,Z1500,Z1500⟩,⟨(R u112 Z2285 112),(R (R Z7044 u7 7) u35 35),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3262,(R Z7664 u122 122),Z3262,Z3262⟩⟩,⟨⟨Z617,Z5628,Z617,Z617⟩,⟨(R u96 Z1653 96),(R Z6534 u35 35),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),(R Z7148 u7 7),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3589,(R Z7792 u35 35),Z3589,Z3589⟩⟩,⟨⟨Z921,Z5801,Z921,Z921⟩,⟨Z1931,(R (R Z6734 u4 4) u7 7),Z1931,Z1931⟩,⟨(R u53 (R u49 Z2699 49) 53),Z7279,(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩,Z3860⟩,⟨⟨(R u83 Z1193 83),Z6062,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2116,(R Z6884 u7 7),Z2116,Z2116⟩,⟨Z3032,Z7505,Z3032,Z3032⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5089,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6132 u7 7),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2167,(R Z6950 u35 35),Z2167,Z2167⟩,⟨Z3103,(R Z7533 u35 35),Z3103,Z3103⟩⟩,⟨⟨Z471,Z5309,Z471,Z471⟩,⟨(R u96 Z1546 96),Z6374,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2331,(R Z7085 u7 7),Z2331,Z2331⟩,⟨Z3392,(R (R Z7699 u35 35) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z669 u69 69),Z5662,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1756,(R Z6588 u35 35),Z1756,Z1756⟩,⟨(R u112 Z2474 112),Z7194,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3665,(R Z7850 u122 122),Z3665,Z3665⟩⟩,⟨⟨(R u83 Z1023 83),Z5864,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2006,(R Z6785 u4 4),Z2006,Z2006⟩,⟨(R u53 Z2791 53),Z7428,(R u53 Z2791 53),(R u53 Z2791 53)⟩,Z4236⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5143,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1359 u122 122),Z6178,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u11 Z2208 11),(R (R Z6989 u89 89) u122 122),(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3137,(R Z7561 u122 122),Z3137,Z3137⟩⟩,⟨⟨Z501,Z5413,Z501,Z501⟩,⟨(R u32 Z1581 32),Z6464,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),(R (R Z7115 u7 7) u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3449,(R Z7735 u35 35),Z3449,Z3449⟩⟩,⟨⟨Z719,Z5714,Z719,Z719⟩,⟨(R Z1844 u4 4),Z6624,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7231,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3758⟩,⟨⟨Z1101,(R (R Z5958 u4 4) u7 7),Z1101,Z1101⟩,⟨Z2027,(R Z6825 u4 4),Z2027,Z2027⟩,⟨(R Z2866 u54 54),(R Z7453 u35 35),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4779⟩⟩,⟨⟨⟨Z290,Z5197,Z290,Z290⟩,⟨(R u96 Z1450 96),(R Z6224 u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z7016,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3193 118),Z7650,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u11 (R u3 Z529 3) 11),Z5586,(R u11 (R u3 Z529 3) 11),(R u11 (R u3 Z529 3) 11)⟩,⟨(R u32 Z1636 32),(R Z6501 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),(R (R Z7134 u7 7) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3515,(R Z7769 u35 35),Z3515,Z3515⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5751,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1870,Z6700,Z1870,Z1870⟩,⟨Z2672,(R Z7259 u35 35),Z2672,Z2672⟩,Z3832⟩,⟨⟨Z1142,(R Z6014 u4 4),Z1142,Z1142⟩,⟨(R u112 Z2071 112),(R Z6859 u4 4),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,Z7475,Z3005,Z3005⟩,Z4925⟩⟩,⟨⟨⟨Z353,Z5260,Z353,Z353⟩,⟨Z1507,Z6328,Z1507,Z1507⟩,⟨Z2295,(R Z7049 u7 7),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7669,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z628,Z5633,Z628,Z628⟩,⟨(R u96 Z1657 96),Z6542,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R Z7152 u7 7),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3615,Z7799,Z3615,Z3615⟩⟩,⟨⟨(R Z933 u81 81),Z5825,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1951,(R (R (R Z6739 u4 4) u7 7) u35 35),Z1951,Z1951⟩,⟨(R u118 Z2773 118),(R Z7291 u122 122),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3864⟩,⟨⟨(R u32 Z1212 32),Z6076,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2125,(R Z6891 u7 7),Z2125,Z2125⟩,⟨Z3041,Z7510,Z3041,Z3041⟩,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5110,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1315,(R Z6142 u7 7),Z1315,Z1315⟩,⟨Z2180,(R Z6971 u89 89),Z2180,Z2180⟩,⟨Z3108,(R Z7538 u35 35),Z3108,Z3108⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5362,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),Z6388,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,(R Z7089 u7 7),Z2336,Z2336⟩,⟨Z3399,(R (R Z7704 u35 35) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z677,Z5690,Z677,Z677⟩,⟨Z1762,(R Z6596 u35 35),Z1762,Z1762⟩,⟨(R u112 Z2478 112),Z7205,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3697⟩,⟨⟨Z1041,Z5868,Z1041,Z1041⟩,⟨Z2013,(R Z6796 u4 4),Z2013,Z2013⟩,⟨(R u53 Z2802 53),Z7433,(R u53 Z2802 53),(R u53 Z2802 53)⟩,Z4596⟩⟩,⟨⟨⟨Z247,Z5147,Z247,Z247⟩,⟨(R u83 Z1404 83),(R Z6190 u89 89),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2226,Z6993,Z2226,Z2226⟩,⟨Z3150,(R (R Z7634 u35 35) u89 89),Z3150,Z3150⟩⟩,⟨⟨Z506,Z5417,Z506,Z506⟩,⟨(R u96 Z1601 96),Z6478,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7119 u7 7) u35 35) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3456,Z7742,Z3456,Z3456⟩⟩,⟨⟨(R u11 Z736 11),Z5720,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨Z1848,Z6640,Z1848,Z1848⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7236,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3763⟩,⟨⟨Z1124,(R Z5982 u4 4),Z1124,Z1124⟩,⟨(R u48 Z2041 48),(R (R (R Z6830 u4 4) u35 35) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2891,(R (R Z7458 u35 35) u122 122),Z2891,Z2891⟩,Z4854⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5217,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1476,Z6294,Z1476,Z1476⟩,⟨(R u48 Z2261 48),Z7026,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3233,(R Z7654 u35 35),Z3233,Z3233⟩⟩,⟨⟨Z565,Z5601,Z565,Z565⟩,⟨(R u96 Z1645 96),(R Z6506 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R (R Z7138 u7 7) u35 35),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3534,(R Z7774 u35 35),Z3534,Z3534⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5781,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u53 Z1879 53),(R Z6719 u4 4),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2676 u115 115),(R Z7264 u35 35),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3849⟩,⟨⟨(R u83 Z1180 83),(R Z6022 u4 4),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2083,(R Z6865 u4 4),Z2083,Z2083⟩,⟨(R (R Z3020 u51 51) u57 57),Z7485,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4957⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5264,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R Z1514 u89 89),(R Z6340 u122 122),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2310,(R Z7068 u7 7),Z2310,Z2310⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7674,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5637,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6558 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2456 48),(R Z7157 u7 7),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3619,Z7804,Z3619,Z3619⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5837,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u118 Z1956 118),(R (R (R Z6745 u4 4) u7 7) u122 122),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2777 118),Z7403,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3874⟩,⟨⟨(R u32 Z1221 32),Z6096,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2133,(R Z6895 u7 7),Z2133,Z2133⟩,⟨(R Z3049 u115 115),(R Z7514 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨Z179,Z5132,Z179,Z179⟩,⟨Z1330,(R Z6156 u7 7),Z1330,Z1330⟩,⟨(R Z2186 u122 122),Z6978,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3115,(R Z7543 u122 122),Z3115,Z3115⟩⟩,⟨⟨Z488,Z5370,Z488,Z488⟩,⟨(R u96 Z1560 96),Z6400,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2340,(R Z7094 u7 7),Z2340,Z2340⟩,⟨Z3420,(R (R Z7709 u89 89) u122 122),Z3420,Z3420⟩⟩,⟨⟨Z695,Z5697,Z695,Z695⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6600 u35 35),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2482 112),Z7209,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3704⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5872,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2018,(R Z6804 u4 4),Z2018,Z2018⟩,⟨Z2833,(R Z7438 u89 89),Z2833,Z2833⟩,Z4736⟩⟩,⟨⟨⟨Z267,Z5167,Z267,Z267⟩,⟨(R u32 Z1426 32),Z6202,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2237 u75 75),(R Z7002 u35 35),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3156 u117 117),(R (R Z7640 u89 89) u122 122),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z510,Z5494,Z510,Z510⟩,⟨(R u96 Z1605 96),Z6486,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R (R Z7124 u7 7) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3488,Z7748,Z3488,Z3488⟩⟩,⟨⟨Z764,Z5743,Z764,Z764⟩,⟨Z1854,Z6648,Z1854,Z1854⟩,⟨Z2646,(R Z7244 u89 89),Z2646,Z2646⟩,Z3799⟩,⟨⟨Z1129,(R Z5992 u4 4),Z1129,Z1129⟩,⟨(R u48 Z2048 48),(R (R Z6845 u4 4) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z7462,Z2958,Z2958⟩,Z4904⟩⟩,⟨⟨⟨Z299,Z5236,Z299,Z299⟩,⟨Z1484,(R Z6308 u89 89),Z1484,Z1484⟩,⟨(R u112 Z2275 112),(R Z7039 u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3251,(R Z7659 u35 35),Z3251,Z3251⟩⟩,⟨⟨Z611,Z5614,Z611,Z611⟩,⟨(R u96 Z1649 96),(R (R Z6522 u89 89) u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R (R Z7143 u7 7) u35 35),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3559,(R (R Z7779 u35 35) u122 122),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5786,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6728 u4 4) u122 122),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u53 (R u49 Z2692 49) 53),Z7270,(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,Z3855⟩,⟨⟨(R u83 Z1187 83),(R Z6032 u7 7),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6878 u4 4) u122 122),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3026,(R Z7501 u89 89),Z3026,Z3026⟩,Z4985⟩⟩,⟨⟨⟨Z403,Z5272,Z403,Z403⟩,⟨(R u32 Z1521 32),Z6356,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,(R (R Z7073 u7 7) u35 35),Z2314,Z2314⟩,⟨Z3328,Z7684,Z3328,Z3328⟩⟩,⟨⟨Z651,Z5647,Z651,Z651⟩,⟨(R (R Z1734 u2 2) u33 33),Z6568,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2462 48),(R Z7168 u7 7),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3637,Z7813,Z3637,Z3637⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5847,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R u118 Z1960 118),(R Z6752 u4 4),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7408 u122 122),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3878⟩,⟨⟨(R u96 Z1236 96),(R Z6110 u7 7),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,(R Z6908 u35 35),Z2144,Z2144⟩,⟨Z3054,(R Z7522 u35 35),Z3054,Z3054⟩,Z5067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28786 ok28786)
