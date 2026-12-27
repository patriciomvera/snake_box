import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s23371 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 9371765743541136310324) (lf 122889) (lf 122889)) (node (lf 8523341871) (lf 1157555959406379078) (lf 8523341871) (lf 8523341871)) (node (lf 2105561) (lf 111055640870938) (lf 2105561) (lf 2105561)) (lf 3506553)) (node (node (lf 32437673631771) (lf 8855401037858544992332) (lf 32437673631771) (lf 32437673631771)) (node (lf 128106595147973) (lf 135247849275400) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144046262788145326) (lf 1098989367538040868) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7379409283991684235292)) (node (node (lf 475182) (lf 88520215658510) (lf 475182) (lf 475182)) (node (lf 7583965261) (lf 8560181039900245147660) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445950812216) (lf 1108019656671526962) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7600869293167915466782)) (node (node (lf 65425170161715) (lf 107760797122596) (lf 65425170161715) (lf 65425170161715)) (node (lf 51133398212635) (lf 5503221780) (lf 51133398212635) (lf 51133398212635)) (lf 3547567) (lf 9150666016837537234984))) (node (node (node (lf 24191134990349) (lf 9371846809433940754486) (lf 24191134990349) (lf 24191134990349)) (node (lf 1548473) (lf 141303216980050) (lf 1548473) (lf 1548473)) (node (lf 62129453998121) (lf 1044943972181000218) (lf 62129453998121) (lf 62129453998121)) (lf 6346382602065745772560)) (node (node (lf 52228882915343) (lf 9372081009808703979598) (lf 52228882915343) (lf 52228882915343)) (node (lf 119860593524939) (lf 909818389160312840) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007157) (lf 891803990382493734) (lf 2007157) (lf 2007157)) (lf 6715398554930970476572)) (node (node (lf 3288719375) (lf 10804822036) (lf 3288719375) (lf 3288719375)) (node (lf 6040502355) (lf 78068681310222) (lf 6040502355) (lf 6040502355)) (node (lf 9372081034555501134010) (lf 1126010965704982602) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 8043618172535514284062)) (node (node (lf 8120639513) (lf 141303753916452) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967399051466) (lf 5503336468) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3359007) (lf 7600896322462261133356))) (node (node (node (lf 43433863667727) (lf 8043744288718243676218) (lf 43433863667727) (lf 43433863667727)) (node (lf 117111747322053) (lf 1157560360539963508) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846282987) (lf 909818389160312868) (lf 16846282987) (lf 16846282987)) (lf 7822194185559232315408)) (node (node (lf 2953117733) (lf 9372063002007264231514) (lf 2953117733) (lf 2953117733)) (node (lf 121509793849485) (lf 1071964470836232200) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104664330421) (lf 9002902911963730853926) (lf 139104664330421) (lf 139104664330421)) (lf 9297996768450533867548)) (node (node (lf 3288719377) (lf 10804822042) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716100) (lf 882783596854001678) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2089087) (lf 9371927861033094037534)) (node (node (lf 3959840795) (lf 1157560355305472038) (lf 3959840795) (lf 3959840795)) (node (lf 14832804045) (lf 111056177938452) (lf 14832804045) (lf 14832804045)) (lf 3506497) (lf 9371873825534146887724))) (node (node (node (lf 46731190542357) (lf 8855365006862502707272) (lf 46731190542357) (lf 46731190542357)) (node (lf 13826064583) (lf 107756703088648) (lf 13826064583) (lf 13826064583)) (node (lf 69826438094895) (lf 909834881834975268) (lf 69826438094895) (lf 69826438094895)) (lf 8043492068447412797464)) (node (node (lf 57727112241189) (lf 17247272968) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 1098955282677137420) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204444672215) (lf 108857154650162) (lf 140204444672215) (lf 140204444672215)) (lf 6862963501421172195358)) (node (node (lf 1482805) (lf 141303216979994) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 91262015455252) (lf 5973401625) (lf 5973401625)) (lf 9445881521099733975230) (lf 9297996775047603634216)) (node (node (lf 8389107765) (lf 891820483057057825) (lf 8389107765) (lf 8389107765)) (node (lf 17114587343) (lf 130849265975322) (lf 17114587343) (lf 17114587343)) (lf 3440993) (lf 9150404811357684154414)))) (node (node (node (node (lf 581647) (lf 9298059832039456702516) (lf 581647) (lf 581647)) (node (lf 12819226783) (lf 1126008767151816774) (lf 12819226783) (lf 12819226783)) (node (lf 9445732885817342951584) (lf 134148203626522) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473789)) (node (node (lf 49481915793435) (lf 9298239989218691383372) (lf 49481915793435) (lf 49481915793435)) (node (lf 1044953874766045382) (lf 107756703219720) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7584211025) (lf 130849266352164) (lf 7584211025) (lf 7584211025)) (lf 7895918118056491204636)) (node (node (lf 368677) (lf 747686058359308302) (lf 368677) (lf 368677)) (node (lf 14027448525) (lf 78068681179150) (lf 14027448525) (lf 14027448525)) (node (lf 9445854497302812229816) (lf 9002902928456405270596) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9150395795362336374814)) (node (node (lf 11437512784544570728486) (lf 141300532297764) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 52232909840411) (lf 135247849357332) (lf 52232909840411) (lf 52232909840411)) (lf 3490065) (lf 9372062974519473537064))) (node (node (node (lf 112711552966797) (lf 9298239977124063477814) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515697) (lf 141303753916498) (lf 1515697) (lf 1515697)) (node (lf 61579698176040) (lf 1107996566926999578) (lf 61579698176040) (lf 61579698176040)) (lf 6346391609265000529936)) (node (node (lf 999903581619609742) (lf 9372026969911710318676) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1679437) (lf 1107976775717404680) (lf 1679437) (lf 1679437)) (node (lf 68727329169461) (lf 1071947978161668134) (lf 68727329169461) (lf 68727329169461)) (lf 7822230220953321111580)) (node (node (lf 7449600047) (lf 108862456250388) (lf 7449600047) (lf 7449600047)) (node (lf 64327135158341) (lf 78070828793870) (lf 64327135158341) (lf 64327135158341)) (lf 9372076526007534436538) (lf 9371783745845017919518)) (node (node (lf 16711622837) (lf 882796790993436705) (lf 16711622837) (lf 16711622837)) (node (lf 6241869901) (lf 135247849472020) (lf 6241869901) (lf 6241869901)) (lf 3391797) (lf 9371783753541599313964))) (node (node (node (lf 113260302041231) (lf 9150566947541339553850) (lf 113260302041231) (lf 113260302041231)) (node (lf 1026937276964864197) (lf 76968229961736) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8389533773) (lf 1098969576328445988) (lf 8389533773) (lf 8389533773)) (lf 9371765723749927010320)) (node (node (lf 30239724216359) (lf 9372081028500401651824) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1044946171204288520) (lf 1695823) (lf 1695823)) (node (lf 9150688575524852891828) (lf 1071947978161930278) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043708243428550230044)) (node (node (lf 7583703081) (lf 10804936730) (lf 7583703081) (lf 7583703081)) (node (lf 65427317907539) (lf 1044913185855258638) (lf 65427317907539) (lf 65427317907539)) (lf 69826975227999) (lf 9298275992726942973982)) (node (node (lf 94905178124558541550665754) (lf 141300398063666) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087631) (lf 1107996566926999572) (lf 6376087631) (lf 6376087631)) (lf 3424585) (lf 9150548925446248644652))) (node (node (node (lf 1302681) (lf 8855401035659521736776) (lf 1302681) (lf 1302681)) (node (lf 57729259987013) (lf 130849265844232) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735787) (lf 1098986069003108388) (lf 140203907735787) (lf 140203907735787)) (lf 6862999526919656341528)) (node (node (lf 57728185999369) (lf 10805198856) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813078204559) (lf 747674506507878412) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204310192311) (lf 1044946171204288562) (lf 140204310192311) (lf 140204310192311)) (lf 9150359766565317345310)) (node (node (lf 64324987412501) (lf 141303753916442) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 111055640674324) (lf 8120901705) (lf 8120901705)) (lf 1056895) (lf 9298059825442386935848)) (node (node (lf 16980091067) (lf 107762944720964) (lf 16980091067) (lf 16980091067)) (node (lf 761945) (lf 91262820859930) (lf 761945) (lf 761945)) (lf 3539297) (lf 9371783754641110941742)))) (node (node (node (node (lf 22541666230281) (lf 9298239976024551850036) (lf 22541666230281) (lf 22541666230281)) (node (lf 1056831) (lf 1044946175029739594) (lf 1056831) (lf 1056831)) (node (lf 16242262244) (lf 909834881834975258) (lf 16242262244) (lf 16242262244)) (lf 3383707)) (node (node (lf 51129237069845) (lf 8855392031758801862734) (lf 51129237069845) (lf 51129237069845)) (node (lf 49483258363979) (lf 127550328438792) (lf 49483258363979) (lf 49483258363979)) (node (lf 111225898279995991730552880) (lf 1099005860212703268) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9297870667660967264284)) (node (node (lf 3020201997) (lf 88520216166414) (lf 3020201997) (lf 3020201997)) (node (lf 14027432137) (lf 1044913185855012878) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 9076707919149887209540) (lf 69827377979483) (lf 69827377979483)) (lf 8855256897381701435422)) (node (node (lf 3825655861) (lf 17247649828) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694811) (lf 891803990382395412) (lf 67626072694811) (lf 67626072694811)) (lf 3473689) (lf 9150368781461153497132))) (node (node (node (lf 112161730035853) (lf 9372080996614564446262) (lf 112161730035853) (lf 112161730035853)) (node (lf 2105521) (lf 1157560359734657128) (lf 2105521) (lf 2105521)) (node (lf 136905372803273) (lf 1071984262045827098) (lf 136905372803273) (lf 136905372803273)) (lf 8855148803294062952464)) (node (node (lf 270361) (lf 9371927891819419615318) (lf 270361) (lf 270361)) (node (lf 5167996941) (lf 5503336456) (lf 5167996941) (lf 5167996941)) (node (lf 139104664576213) (lf 7453367402570055188518) (lf 139104664576213) (lf 139104664576213)) (lf 7379535384781250838556)) (node (node (lf 97318524477583) (lf 17247649812) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762089264516544363790356) (lf 1125977980355772430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389615709) (lf 8043708244528061857822)) (node (node (lf 1531963) (lf 1157533967026012198) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 107757643005972) (lf 8389369941) (lf 8389369941)) (lf 3522871) (lf 7600977387255553949740))) (node (node (node (lf 82209907356971112272592904) (lf 9298239979323086733370) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 125358554316997) (lf 747675606019325960) (lf 125358554316997) (lf 125358554316997)) (node (lf 8322416716) (lf 111055640870948) (lf 8322416716) (lf 8322416716)) (lf 9372026932528314974224)) (node (node (lf 29689901285415) (lf 10805583898) (lf 29689901285415) (lf 29689901285415)) (node (lf 61028197556295) (lf 1126027458379579400) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827109511255) (lf 909834881834975282) (lf 69827109511255) (lf 69827109511255)) (lf 9150566931048665137180)) (node (node (lf 11879686289) (lf 141300532297754) (lf 11879686289) (lf 11879686289)) (node (lf 14564384967) (lf 882783597793673230) (lf 14564384967) (lf 14564384967)) (lf 115457138711704186634616894) (lf 8855220874082240544808)) (node (node (lf 137451705696443) (lf 10805198898) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376054815) (lf 1126034055449444372) (lf 6376054815) (lf 6376054815)) (lf 3457359) (lf 9298140892434703007788))) (node (node (node (lf 1761439) (lf 9372026963314640552008) (lf 1761439) (lf 1761439)) (node (lf 57729796874309) (lf 91262015455240) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203907735727) (lf 1044943972181000228) (lf 140203907735727) (lf 140203907735727)) (lf 9372026936926361485336)) (node (node (lf 1044936280432255142) (lf 134151224066056) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 131405532684431) (lf 76971317166092) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144050661371592886) (lf 1126010965704917042) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 6862972508620426952734)) (node (node (lf 134153036562613) (lf 91268122460196) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384969) (lf 134148203429908) (lf 14564384969) (lf 14564384969)) (lf 2105599) (lf 8855364989270316662824)) (node (node (lf 4228341815) (lf 1157559257807093828) (lf 4228341815) (lf 4228341815)) (node (lf 1827037) (lf 91264968343578) (lf 1827037) (lf 1827037)) (lf 3482023) (lf 9371846805035894243374)))) (node (node (node (node (lf 1155085) (lf 9297996782744185028662) (lf 1155085) (lf 1155085)) (node (lf 1564857) (lf 1157560357721391178) (lf 1564857) (lf 1564857)) (node (lf 134155989721284) (lf 1098986069003108378) (lf 134155989721284) (lf 134155989721284)) (lf 3506559)) (node (node (lf 120958896832669) (lf 9150666037728258162766) (lf 120958896832669) (lf 120958896832669)) (node (lf 120410416455883) (lf 137447141048328) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011328954544) (lf 1126030756914511908) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 6641602571436743295004)) (node (node (lf 103365905588364) (lf 1107974028549603342) (lf 103365905588364) (lf 103365905588364)) (node (lf 50033618231379) (lf 882783596853805070) (lf 50033618231379) (lf 50033618231379)) (node (lf 68177976049722) (lf 8560199086184591867974) (lf 68177976049722) (lf 68177976049722)) (lf 7527109338470707314718)) (node (node (lf 3825639449) (lf 134148203511841) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356811) (lf 1107976775717404692) (lf 138003676356811) (lf 138003676356811)) (lf 3391773) (lf 8855247897879028072492))) (node (node (node (lf 25840603766799) (lf 8855364999165921312826) (lf 25840603766799) (lf 25840603766799)) (node (lf 46184589230149) (lf 1157560360137310318) (lf 46184589230149) (lf 46184589230149)) (node (lf 1117024664621449416) (lf 1126035154961088538) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 8855193839290336739344)) (node (node (lf 1319065) (lf 9150666044325327929434) (lf 1319065) (lf 1319065)) (node (lf 100344237589254090412032012) (lf 137447141163016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104933028021) (lf 7453376409769309945894) (lf 139104933028021) (lf 139104933028021)) (lf 7896044218846057807900)) (node (node (lf 1071953480082833550) (lf 141303619682324) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134705007206597) (lf 7453232281387094294542) (lf 134705007206597) (lf 134705007206597)) (lf 114852675792889672658288700) (lf 8043744273325080887326)) (node (node (lf 4228341811) (lf 141298384912422) (lf 4228341811) (lf 4228341811)) (node (lf 8389369885) (lf 108857154650132) (lf 8389369885) (lf 8389369885)) (lf 3375425) (lf 9298077842039919706156))) (node (node (node (lf 97316511015053) (lf 9372080998813587701818) (lf 97316511015053) (lf 97316511015053)) (node (lf 5839118407) (lf 1744994312) (lf 5839118407) (lf 5839118407)) (node (lf 1957999) (lf 134148203626532) (lf 1957999) (lf 1957999)) (lf 6862891440528599253016)) (node (node (lf 12215189671) (lf 137449759055994) (lf 12215189671) (lf 12215189671)) (node (lf 61028197556239) (lf 639588116256112652) (lf 61028197556239) (lf 61028197556239)) (node (lf 69277286588502) (lf 1098986069003108402) (lf 69277286588502) (lf 69277286588502)) (lf 9372080982320913285148)) (node (node (lf 32439284441139) (lf 17247649818) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650887) (lf 1044913185855520782) (lf 16577650887) (lf 16577650887)) (lf 140204578889951) (lf 8855256902879259574312)) (node (node (lf 4094124077) (lf 134151224066098) (lf 4094124077) (lf 4094124077)) (node (lf 14967070935) (lf 108856349065242) (lf 14967070935) (lf 14967070935)) (lf 3490135) (lf 9372026947921477763116))) (node (node (node (lf 10330573028833030774804) (lf 8855365009061525962828) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 99135754527527676485877768) (lf 111055640674312) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203773255855) (lf 1126008766681628708) (lf 140203773255855) (lf 140203773255855)) (lf 6420178592157042720796)) (node (node (lf 3959808045) (lf 88520081489932) (lf 3959808045) (lf 3959808045)) (node (lf 8781650092566125265038) (lf 882782497342373900) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440393817) (lf 135247849734194) (lf 66528440393817) (lf 66528440393817)) (lf 9297942726354516951070)) (node (node (lf 134153036562613) (lf 8657453092) (lf 134153036562613) (lf 134153036562613)) (node (lf 16711884953) (lf 3355738132) (lf 16711884953) (lf 16711884953)) (lf 3416479) (lf 9150548923247225389096)) (node (node (lf 4228309039) (lf 1157536168196784198) (lf 4228309039) (lf 4228309039)) (node (lf 1810641) (lf 1107976775717404698) (lf 1810641) (lf 1810641)) (lf 3408249) (lf 9150666020136072118318))))) (node (node (node (node (node (lf 319497) (lf 7822257255745224917044) (lf 319497) (lf 319497)) (node (lf 8523341855) (lf 1157559257941311558) (lf 8523341855) (lf 8523341855)) (node (lf 1777825) (lf 5503336474) (lf 1777825) (lf 1777825)) (lf 3539321)) (node (node (lf 50029859676187) (lf 9298122895628379537484) (lf 50029859676187) (lf 50029859676187)) (node (lf 128107668906183) (lf 137447140966408) (lf 128107668906183) (lf 128107668906183)) (node (lf 1144045712696787118) (lf 1107996566926999588) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 7526983236581629083676)) (node (node (lf 1417261) (lf 88520215707662) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 78067070566414) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445145505848) (lf 1126034055449444402) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7822230222052832739358)) (node (node (lf 65424633258023) (lf 141300398063652) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978075) (lf 127550328438804) (lf 67626206978075) (lf 67626206978075)) (lf 3408145) (lf 9298239969427482083368))) (node (node (node (lf 41784394874893) (lf 9371864823832450269238) (lf 41784394874893) (lf 41784394874893)) (node (lf 1548465) (lf 134151224066130) (lf 1548465) (lf 1548465)) (node (lf 66527500509225) (lf 1098987168514752538) (lf 66527500509225) (lf 66527500509225)) (lf 6641530507245635469328)) (node (node (lf 52231030431771) (lf 9298140914424935563348) (lf 52231030431771) (lf 52231030431771)) (node (lf 128656686547147) (lf 91264968343560) (lf 128656686547147) (lf 128656686547147)) (node (lf 68727597867093) (lf 909818389160411174) (lf 68727597867093) (lf 68727597867093)) (lf 6862972507520915324956)) (node (node (lf 7449485359) (lf 91262015512596) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 882783596853886990) (lf 1744981) (lf 1744981)) (node (lf 9372081034555501002938) (lf 1071984262045827154) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 8855274911780210950174)) (node (node (lf 12416639145) (lf 137449758998564) (lf 12416639145) (lf 12416639145)) (node (lf 137453719216330) (lf 127550328553492) (lf 137453719216330) (lf 137453719216330)) (lf 3490079) (lf 8043618180232095678508))) (node (node (node (lf 113811198713999) (lf 9298122885732774887482) (lf 113811198713999) (lf 113811198713999)) (node (lf 125907840344261) (lf 1157562559563251828) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943819) (lf 91264968343588) (lf 16040943819) (lf 16040943819)) (lf 8043555114444149587984)) (node (node (lf 3489988645) (lf 9372081016405773746266) (lf 3489988645) (lf 3489988645)) (node (lf 990906280989769924) (lf 1098986069003108360) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9298276040563618513108) (lf 909818389697478694) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 9371783744745506291740)) (node (node (lf 7583703087) (lf 8657338394) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 891790796242960398) (lf 1761367) (lf 1761367)) (lf 69827243729007) (lf 9150666011339979096094)) (node (node (lf 8254873651) (lf 1125991177113255974) (lf 8254873651) (lf 8254873651)) (node (lf 16980353237) (lf 1044946171204288532) (lf 16980353237) (lf 16980353237)) (lf 3522881) (lf 8855392013067104190508))) (node (node (node (lf 46732801155093) (lf 9150512912042392404040) (lf 46732801155093) (lf 46732801155093)) (node (lf 14362935495) (lf 111055640625160) (lf 14362935495) (lf 14362935495)) (node (lf 69276749652046) (lf 107757643005988) (lf 69276749652046) (lf 69276749652046)) (lf 8855148807692109463576)) (node (node (lf 57727112241161) (lf 141298384551944) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967751) (lf 1125976880844013580) (lf 131405666967751) (lf 131405666967751)) (node (lf 140204444672183) (lf 1098987168514752562) (lf 140204444672183) (lf 140204444672183)) (lf 7379472335485979164702)) (node (node (lf 31339638579237) (lf 134151224066074) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385289) (lf 3355656212) (lf 5973385289) (lf 5973385289)) (lf 9445881521099197104318) (lf 9371783751342576058408)) (node (node (lf 4094009373) (lf 891820489163980868) (lf 4094009373) (lf 4094009373)) (node (lf 14966972575) (lf 134148203511834) (lf 14966972575) (lf 14966972575)) (lf 3473761) (lf 9371765740242601426990)))) (node (node (node (node (lf 581671) (lf 8855355988668131672116) (lf 581671) (lf 581671)) (node (lf 17114325167) (lf 1157562556476244038) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 135247849472026) (lf 1925349) (lf 1925349)) (lf 3506557)) (node (node (lf 49481915809819) (lf 9372026965513663807564) (lf 49481915809819) (lf 49481915809819)) (node (lf 1044953874766045380) (lf 108856349065224) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7584210993) (lf 134148203888676) (lf 7584210993) (lf 7584210993)) (lf 8043492070646436053020)) (node (node (lf 499757) (lf 141296774037518) (lf 499757) (lf 499757)) (node (lf 14027448521) (lf 882783596853755918) (lf 14027448521) (lf 14027448521)) (node (lf 9445854497302006923448) (lf 9224263857341322543172) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9297969747952281223198)) (node (node (lf 12416639143) (lf 141300800765988) (lf 12416639143) (lf 12416639143)) (node (lf 67626341195803) (lf 137447141048340) (lf 67626341195803) (lf 67626341195803)) (lf 3522833) (lf 9372080988917983051816))) (node (node (node (lf 94568470151309) (lf 9372026953419035902006) (lf 94568470151309) (lf 94568470151309)) (node (lf 1515681) (lf 141304022384722) (lf 1515681) (lf 1515681)) (node (lf 65977744687144) (lf 1126010965704917018) (lf 65977744687144) (lf 65977744687144)) (lf 6641539514444890226704)) (node (node (lf 1318945) (lf 9372081013107238862932) (lf 1318945) (lf 1318945)) (node (lf 5436448843) (lf 107756703334408) (lf 5436448843) (lf 5436448843)) (node (lf 68177774944340) (lf 1098969576328544294) (lf 68177774944340) (lf 68177774944340)) (lf 8043591149838238384156)) (node (node (lf 7449468943) (lf 111061479538708) (lf 7449468943) (lf 7449468943)) (node (lf 46734814781461) (lf 1044913185855143950) (lf 46734814781461) (lf 46734814781461)) (lf 2072701) (lf 8043681222930297585694)) (node (node (lf 12416524441) (lf 882796797234806822) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 137447141163028) (lf 8389369947) (lf 8389369947)) (lf 3506485) (lf 7527172396562072010796))) (node (node (node (lf 927837191354318991) (lf 9298140900131284402234) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 116561924391109) (lf 1098955282677071880) (lf 116561924391109) (lf 116561924391109)) (node (lf 8389533741) (lf 1125991174495322148) (lf 8389533741) (lf 8389533741)) (lf 8043618164838932889616)) (node (node (lf 3154452519) (lf 9372081032898448162936) (lf 3154452519) (lf 3154452519)) (node (lf 44535523139655) (lf 127550328815624) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298262528114529304756) (lf 1098969576328806438) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 8043735265026314502172)) (node (node (lf 7583703057) (lf 17247387674) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003847) (lf 1125977980355887118) (lf 65426781003847) (lf 65426781003847)) (lf 69826975227967) (lf 9372080983420424912926)) (node (node (lf 12752224443) (lf 108856349179937) (lf 12752224443) (lf 12752224443)) (node (lf 8523604059) (lf 1126010965704917012) (lf 8523604059) (lf 8523604059)) (lf 3457353) (lf 9298122878036193493036))) (node (node (node (lf 1499289) (lf 9150548940839411433544) (lf 1499289) (lf 1499289)) (node (lf 40136939708425) (lf 134148203380744) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090831) (lf 1126007667169984548) (lf 132507192090831) (lf 132507192090831)) (lf 8043591147639215128600)) (node (node (lf 89464347826477860678582280) (lf 17247649800) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 122609439694991) (lf 76969169682444) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144050661371822294) (lf 1071967769371164722) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 9297933719155262193694)) (node (node (lf 64324987297813) (lf 137449758998554) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 5503139860) (lf 5973286937) (lf 5973286937)) (lf 1056893) (lf 9371846801737359360040)) (node (node (lf 12685058221) (lf 1157552660737228868) (lf 12685058221) (lf 12685058221)) (node (lf 1056857) (lf 882796790993436698) (lf 1056857) (lf 1056857)) (lf 3375473) (lf 7600959373956556062766)))) (node (node (node (node (lf 40133852274697) (lf 9372026952319524274228) (lf 40133852274697) (lf 40133852274697)) (node (lf 466993) (lf 1157552661139882058) (lf 466993) (lf 466993)) (node (lf 16443580645) (lf 107757643005978) (lf 16443580645) (lf 16443580645)) (lf 3408255)) (node (node (lf 85837127663781805736280084) (lf 8855419053356566134862) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5235114059) (lf 130849265975304) (lf 5235114059) (lf 5235114059)) (node (lf 1153054011731804368) (lf 1126027458379579428) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 9371657643955939688476)) (node (node (lf 103365905588364) (lf 141296774299662) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432081) (lf 1098956382188765198) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979451) (lf 9224281871739832057924) (lf 69827377979451) (lf 69827377979451)) (lf 9297978755151535980574)) (node (node (lf 3825655833) (lf 127550328438817) (lf 3825655833) (lf 3825655833)) (node (lf 67626072629275) (lf 909818389160312852) (lf 67626072629275) (lf 67626072629275)) (lf 3490073) (lf 9297942734051098345516))) (node (node (node (lf 918828892453732493) (lf 8043681238323460374586) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 2105505) (lf 1126027460996972648) (lf 2105505) (lf 2105505)) (node (lf 136905372803241) (lf 1099005860212703258) (lf 136905372803241) (lf 136905372803241)) (lf 9150296708473952649232)) (node (node (lf 270353) (lf 9150666042126304673878) (lf 270353) (lf 270353)) (node (lf 5436448837) (lf 130849266089992) (lf 5436448837) (lf 5436448837)) (node (lf 139104664576181) (lf 882796791933206566) (lf 139104664576181) (lf 139104664576181)) (lf 7527109337371195686940)) (node (node (lf 131403384938639) (lf 141302814277652) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 747675606824828942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615677) (lf 9150512888952648220702)) (node (node (lf 4094124083) (lf 1157536166049300518) (lf 4094124083) (lf 4094124083)) (node (lf 6241820701) (lf 1044942872669356052) (lf 6241820701) (lf 6241820701)) (lf 3359035) (lf 7896125292435443646508))) (node (node (node (lf 82209907429036952849072140) (lf 9372026955618059157562) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1630279) (lf 78068681129992) (lf 1630279) (lf 1630279)) (node (lf 8322416684) (lf 5503336484) (lf 8322416684) (lf 8322416684)) (lf 9298275985030361579536)) (node (node (lf 100617059377319) (lf 141300800765985) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435743043599) (lf 1099009158747635720) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511223) (lf 107757643006002) (lf 69827109511223) (lf 69827109511223)) (lf 9298140883638609985564)) (node (node (lf 16174686381) (lf 111061479538714) (lf 16174686381) (lf 16174686381)) (node (lf 16577667287) (lf 9002893891570336563214) (lf 16577667287) (lf 16577667287)) (lf 115457138711704186097745982) (lf 9150368779262130241576)) (node (node (lf 16778756283) (lf 17247649842) (lf 16778756283) (lf 16778756283)) (node (lf 8523604047) (lf 91262015537178) (lf 8523604047) (lf 8523604047)) (lf 3539279) (lf 9371927868729675431980))) (node (node (node (lf 1761463) (lf 9298276015816687157320) (lf 1761463) (lf 1761463)) (node (lf 57729259970569) (lf 3355656200) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507191861423) (lf 1071965570347876388) (lf 132507191861423) (lf 132507191861423)) (lf 9372080980121890029592)) (node (node (lf 127555161366694) (lf 141303753916424) (lf 127555161366694) (lf 127555161366694)) (node (lf 8781650092566125297862) (lf 1098955282677268492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144050111280234678) (lf 127550328815666) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 8043564129339985739806)) (node (node (lf 134153036562613) (lf 141298384551972) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564368585) (lf 135247849275412) (lf 14564368585) (lf 14564368585)) (lf 2105597) (lf 9150512894450206359592)) (node (node (lf 4228341807) (lf 1107993271278157892) (lf 4228341807) (lf 4228341807)) (node (lf 1827033) (lf 1044926379994693658) (lf 1827033) (lf 1827033)) (lf 3506545) (lf 9298077843139431333934)))) (node (node (node (node (lf 24740957921293) (lf 8855337975369133785142) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564849) (lf 1157562556744679498) (lf 1564849) (lf 1564849)) (node (lf 1908841) (lf 1107993268392067098) (lf 1908841) (lf 1908841)) (lf 3539327)) (node (node (lf 990895282853224588) (lf 9298239990318203011150) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 129206509478091) (lf 91262820859912) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577896691) (lf 1126034055449444388) (lf 16577896691) (lf 16577896691)) (lf 6862963500321660567580)) (node (node (lf 12617883788) (lf 1125988427059118094) (lf 12617883788) (lf 12617883788)) (node (lf 49483795300435) (lf 1044913185855062030) (lf 49483795300435) (lf 49483795300435)) (node (lf 69277487677498) (lf 9224281872839343685702) (lf 69277487677498) (lf 69277487677498)) (lf 7600896314765679738910)) (node (node (lf 8120639541) (lf 134151224066084) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967399051466) (lf 107756703334420) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3473693) (lf 9150395803058917769260))) (node (node (node (lf 43432789811215) (lf 9298086856935755857978) (lf 43432789811215) (lf 43432789811215)) (node (lf 5100863557) (lf 1126030759531855982) (lf 5100863557) (lf 5100863557)) (node (lf 1117024664621449384) (lf 91262820859940) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 6641602564839673528336)) (node (node (lf 1319057) (lf 9298239996915272777818) (lf 1319057) (lf 1319057)) (node (lf 114912724082829) (lf 891820483057057800) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905641074869) (lf 891803991187963942) (lf 136905641074869) (lf 136905641074869)) (lf 8043618171436002656284)) (node (node (lf 1071961176731410574) (lf 135250735710228) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1098999269854716100) (lf 747675608972312590) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 139105067245789) (lf 8855419026968287068190)) (node (node (lf 4228341787) (lf 1157552658723962918) (lf 4228341787) (lf 4228341787)) (node (lf 14832853205) (lf 1071965570347876372) (lf 14832853205) (lf 14832853205)) (lf 3408193) (lf 9371864818334892130348))) (node (node (node (lf 936845490254913678) (lf 8855355999663247949896) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 47284235075655) (lf 2416082952) (lf 47284235075655) (lf 47284235075655)) (node (lf 69826572574799) (lf 135247849472036) (lf 69826572574799) (lf 69826572574799)) (lf 8043483061248158040088)) (node (node (lf 12215238823) (lf 141296639508488) (lf 12215238823) (lf 12215238823)) (node (lf 61028197523471) (lf 76967558938636) (lf 61028197523471) (lf 61028197523471)) (node (lf 69277286588470) (lf 1107993268392067122) (lf 69277286588470) (lf 69277286588470)) (lf 6862945487022662680606)) (node (node (lf 3624304691) (lf 127554154201114) (lf 3624304691) (lf 3624304691)) (node (lf 1108007568621101254) (lf 1071934784022396942) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 140204578824415) (lf 9150404808059149271080)) (node (node (lf 4094124061) (lf 141303619682354) (lf 4094124061) (lf 4094124061)) (node (lf 14967070927) (lf 111055640756250) (lf 14967070927) (lf 14967070927)) (lf 3539291) (lf 9298276000423524368428))) (node (node (node (lf 10330573028833030774792) (lf 9298086866831360507980) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 99135754527527676485861384) (lf 5503139848) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1144046262788374734) (lf 111056177938468) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 6641539521041959993372)) (node (node (lf 3892690988) (lf 141296639705100) (lf 3892690988) (lf 3892690988)) (node (lf 5436465229) (lf 76971317280780) (lf 5436465229) (lf 5436465229)) (node (lf 66528440393785) (lf 137447141425202) (lf 66528440393785) (lf 66528440393785)) (lf 9371729702649489375262)) (node (node (lf 1499191) (lf 17247387684) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 107756703219732) (lf 1794139) (lf 1794139)) (lf 3449251) (lf 8855419032465845207080)) (node (node (lf 4228309023) (lf 108862456348742) (lf 4228309023) (lf 4228309023)) (node (lf 2105565) (lf 1125991174495322138) (lf 2105565) (lf 2105565)) (lf 3424633) (lf 9298239972726016966702))))) (node (node (node (node (node (lf 581641) (lf 8043618184630142189620) (lf 581641) (lf 581641)) (node (lf 12819325111) (lf 1157560357452955718) (lf 12819325111) (lf 12819325111)) (node (lf 2105553) (lf 127550328553498) (lf 2105553) (lf 2105553)) (lf 3391869)) (node (node (lf 50031738724379) (lf 8855419052257054507084) (lf 50031738724379) (lf 50031738724379)) (node (lf 128107132035269) (lf 91262015537160) (lf 128107132035269) (lf 128107132035269)) (node (lf 1974385) (lf 1126010965704917028) (lf 1974385) (lf 1974385)) (lf 7600770212876601507868)) (node (node (lf 401453) (lf 88520215789582) (lf 401453) (lf 401453)) (node (lf 5436416017) (lf 78067741655054) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955257345633878072) (lf 7453376426261984362564) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8043591150937750011934)) (node (node (lf 65425170161703) (lf 108856349065249) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905995) (lf 130849265975316) (lf 52232909905995) (lf 52232909905995)) (lf 3440913) (lf 9372026945722454507560))) (node (node (node (lf 112710479126669) (lf 9371900852629469298742) (lf 112710479126669) (lf 112710479126669)) (node (lf 1548449) (lf 141303619682386) (lf 1548449) (lf 1548449)) (node (lf 65978214719560) (lf 1107994367903711258) (lf 65978214719560) (lf 65978214719560)) (lf 6862891436130552741904)) (node (node (lf 10551960982613844549658) (lf 9150666041026793046100) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 128657491853515) (lf 1044926379994693640) (lf 128657491853515) (lf 128657491853515)) (node (lf 68727597867061) (lf 91264968441894) (lf 68727597867061) (lf 68727597867061)) (lf 8043564128240474112028)) (node (node (lf 3154436111) (lf 10804936724) (lf 3154436111) (lf 3154436111)) (node (lf 48933972369477) (lf 891790796242845710) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372081034554964132026) (lf 1126030756914511954) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 9150422816960100646942)) (node (node (lf 16711622839) (lf 141304022384676) (lf 16711622839) (lf 16711622839)) (node (lf 137453853434058) (lf 130849266090004) (lf 137453853434058) (lf 137453853434058)) (lf 3424553) (lf 8855274919476792344620))) (node (node (node (lf 113811198828687) (lf 9371909862027747311674) (lf 113811198828687) (lf 113811198828687)) (node (lf 125908377215173) (lf 1126035157578367094) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846250187) (lf 1044926379994693668) (lf 16846250187) (lf 16846250187)) (lf 9297933711458680799248)) (node (node (lf 3490021413) (lf 9298276037806919712880) (lf 3490021413) (lf 3490021413)) (node (lf 990906280989769868) (lf 909835981346619400) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9298276040563618513076) (lf 8560199068592405823526) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 8043681221830785957916)) (node (node (lf 3288702993) (lf 17247272986) (lf 3288702993) (lf 3288702993)) (node (lf 48934106587207) (lf 909805195020877838) (lf 48934106587207) (lf 48934106587207)) (lf 69827243663455) (lf 9298239963929923944478)) (node (node (lf 67623924949019) (lf 1157562554328760358) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832803997) (lf 1071967769371164692) (lf 14832803997) (lf 14832803997)) (lf 3547567) (lf 9150539918246993887276))) (node (node (node (lf 46182978224149) (lf 9371873840927309676616) (lf 46182978224149) (lf 46182978224149)) (node (lf 14362984647) (lf 5503090696) (lf 14362984647) (lf 14362984647)) (node (lf 69276749652014) (lf 1044942872669356068) (lf 69276749652014) (lf 69276749652014)) (lf 9150296712871999160344)) (node (node (lf 57727649128485) (lf 141300398063624) (lf 57727649128485) (lf 57727649128485)) (node (lf 122609439695047) (lf 76968230076428) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905775308983) (lf 1126008766681628722) (lf 136905775308983) (lf 136905775308983)) (lf 7527046288075924013086)) (node (node (lf 29140480991253) (lf 141303619682330) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 107756703137812) (lf 8120901717) (lf 8120901717)) (lf 9445881518900173848766) (lf 7600959370658021179432)) (node (node (lf 8389107757) (lf 891820487016497220) (lf 8389107757) (lf 8389107757)) (node (lf 778329) (lf 135247849357338) (lf 778329) (lf 778329)) (lf 3490145) (lf 8043618181331607306286)))) (node (node (node (node (lf 1677860873) (lf 8855392017465150701620) (lf 1677860873) (lf 1677860873)) (node (lf 516153) (lf 111061479604298) (lf 516153) (lf 516153)) (node (lf 1990885) (lf 137447141163034) (lf 1990885) (lf 1990885)) (lf 3539325)) (node (node (lf 1286173) (lf 9298276018015710412876) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 111055640756232) (lf 1663051) (lf 1663051)) (node (lf 7584161873) (lf 135247849734180) (lf 7584161873) (lf 7584161873)) (lf 8855148809891132719132)) (node (node (lf 368653) (lf 1157533965415399438) (lf 368653) (lf 368653)) (node (lf 16174948559) (lf 891790796242714638) (lf 16174948559) (lf 16174948559)) (node (lf 9445854496202495295672) (lf 909834882371895364) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 6863008537417445982238)) (node (node (lf 16577388711) (lf 5503221793) (lf 16577388711) (lf 16577388711)) (node (lf 67626072694859) (lf 91262820859924) (lf 67626072694859) (lf 67626072694859)) (lf 3408153) (lf 7600842279266732589100))) (node (node (node (lf 112160656195725) (lf 9298276005921082507318) (lf 112160656195725) (lf 112160656195725)) (node (lf 2105529) (lf 1157555961688080488) (lf 2105529) (lf 2105529)) (node (lf 136904835899561) (lf 127550328815642) (lf 136904835899561) (lf 136904835899561)) (lf 6862900443329807499280)) (node (node (lf 270367) (lf 8855419057754612645974) (lf 270367) (lf 270367)) (node (lf 5167996997) (lf 108856349179912) (lf 5167996997) (lf 5167996997)) (node (lf 65978550091828) (lf 1125991174495420454) (lf 65978550091828) (lf 65978550091828)) (lf 6863008536317934354460)) (node (node (lf 61026049777679) (lf 141300800765972) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158293) (lf 1098956382188896270) (lf 64327135158293) (lf 64327135158293)) (lf 8389615733) (lf 8043699237328807100446)) (node (node (lf 16711622825) (lf 1157532867514368038) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 891820483057057812) (lf 6241869853) (lf 6241869853)) (lf 3359031) (lf 7896107278036934131756))) (node (node (node (lf 113261375897743) (lf 9371927876426256826426) (lf 113261375897743) (lf 113261375897743)) (node (lf 125358017413317) (lf 78067070517256) (lf 125358017413317) (lf 125358017413317)) (node (lf 7583932461) (lf 107756703334436) (lf 7583932461) (lf 7583932461)) (lf 9371783738148436525072)) (node (node (lf 3691323431) (lf 88520216551438) (lf 3691323431) (lf 3691323431)) (node (lf 61028331806795) (lf 134148203888648) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298276040562678857908) (lf 9003056034351061729318) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 8043744272225569259548)) (node (node (lf 11879702697) (lf 107762944606234) (lf 11879702697) (lf 11879702697)) (node (lf 12618104422856315822150) (lf 7305793436785970806798) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 115457138711704186634747998) (lf 8855211866882985787432)) (node (node (lf 137451705696443) (lf 141300532297778) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087583) (lf 1099009158747635732) (lf 6376087583) (lf 6376087583)) (lf 3391821) (lf 8855419034664868462636))) (node (node (node (lf 1761433) (lf 8855419050058031251528) (lf 1761433) (lf 1761433)) (node (lf 57729796874311) (lf 137447140917256) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192090799) (lf 909835981346619428) (lf 132507192090799) (lf 132507192090799)) (lf 9371765728147973521432)) (node (node (lf 89464347826477860678565896) (lf 141302814277640) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405532717199) (lf 882782497342259212) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144050661371822262) (lf 1098989367538040882) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9371720695450234617886)) (node (node (lf 93091568025198314593222676) (lf 141304022384666) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901657) (lf 127550328356884) (lf 8120901657) (lf 8120901657)) (lf 1056889) (lf 8855355982071061905448)) (node (node (lf 16980091061) (lf 1157555959272161348) (lf 16980091061) (lf 16980091061)) (node (lf 729121) (lf 891803990382395418) (lf 729121) (lf 729121)) (lf 3408241) (lf 8855337970971087274030)))) (node (node (node (node (lf 40134926016521) (lf 9372080995515052818484) (lf 40134926016521) (lf 40134926016521)) (node (lf 96718788214909369626001440) (lf 1157555959674814538) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15638241477) (lf 1044942872669356058) (lf 15638241477) (lf 15638241477)) (lf 3441023)) (node (node (lf 85837127663781805736280076) (lf 9298140911126400680014) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6040420427) (lf 134148203511816) (lf 6040420427) (lf 6040420427)) (node (lf 1153054011731607728) (lf 1099009158747635748) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 6862945485923151052828)) (node (node (lf 12617908397) (lf 1157555955648282638) (lf 12617908397) (lf 12617908397)) (node (lf 16174948553) (lf 78067741704206) (lf 16174948553) (lf 16174948553)) (node (lf 68727731871803) (lf 1107993268392181828) (lf 68727731871803) (lf 68727731871803)) (lf 9371765731446508404766)) (node (node (lf 8120639543) (lf 141302814277668) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357895706) (lf 1044926379994693652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522841) (lf 9371729710346070769708))) (node (node (node (lf 1171471) (lf 8043699252721969889338) (lf 1171471) (lf 1171471)) (node (lf 9445588753034933305504) (lf 1157562558757945448) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 132506789159081) (lf 1126027458379579418) (lf 132506789159081) (lf 132506789159081)) (lf 9297870661063897497616)) (node (node (lf 1319071) (lf 9298239994716249522262) (lf 1319071) (lf 1319071)) (node (lf 6241755205) (lf 134148203626504) (lf 6241755205) (lf 6241755205)) (node (lf 139104933028069) (lf 8781532975879558823974) (lf 139104933028069) (lf 139104933028069)) (lf 7600896313666168111132)) (node (node (lf 855780697969049742) (lf 130852689133588) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102762974726248130400518164) (lf 7231871352502177021966) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8389566557) (lf 9298086841542593069086)) (node (node (lf 4094124059) (lf 91264968343585) (lf 4094124059) (lf 4094124059)) (node (lf 8389369933) (lf 1107993268392067092) (lf 8389369933) (lf 8389369933)) (lf 3391803) (lf 8855355984270085161004))) (node (node (node (lf 82209907429036952849072136) (lf 9298276008120105762874) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 47834058006599) (lf 882783596853706760) (lf 47834058006599) (lf 47834058006599)) (node (lf 7516815404) (lf 127550328553508) (lf 7516815404) (lf 7516815404)) (lf 5829873772398985314328)) (node (node (lf 100067236446375) (lf 141302814277665) (lf 100067236446375) (lf 100067236446375)) (node (lf 61029271330891) (lf 639588114242846732) (lf 61029271330891) (lf 61029271330891)) (node (lf 66528440148023) (lf 1044942872669356082) (lf 66528440148023) (lf 66528440148023)) (lf 9371927859933582409756)) (node (node (lf 11879653521) (lf 141300800765978) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068487) (lf 891790797048430606) (lf 135804653068487) (lf 135804653068487)) (lf 115457138711701987074490430) (lf 7822230227550390878248)) (node (node (lf 16778772667) (lf 141302814277682) (lf 16778772667) (lf 16778772667)) (node (lf 6375989279) (lf 3355738138) (lf 6375989279) (lf 6375989279)) (lf 3375445) (lf 9150666019036560490540))) (node (node (node (lf 14429905055) (lf 9372062992111659581512) (lf 14429905055) (lf 14429905055)) (node (lf 99135754527527676485877828) (lf 107756703137800) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203773485263) (lf 1098987168514752548) (lf 140203773485263) (lf 140203773485263)) (lf 6198817663272125448220)) (node (node (lf 127555698237606) (lf 137449758998536) (lf 127555698237606) (lf 127555698237606)) (node (lf 8191291231262545068174) (lf 1107962482066227212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 130849266352178) (lf 2039929) (lf 2039929)) (lf 8855220868584682405918)) (node (node (lf 16376070325) (lf 3355738145) (lf 16376070325) (lf 16376070325)) (node (lf 16711885001) (lf 137447140966420) (lf 16711885001) (lf 16711885001)) (lf 2105593) (lf 8855392010868080934952)) (node (node (lf 4228341791) (lf 1157560357318737988) (lf 4228341791) (lf 4228341791)) (node (lf 2105567) (lf 1071947978161569818) (lf 2105567) (lf 2105567)) (lf 3539313) (lf 9150512897748741242926)))) (node (node (node (node (lf 42333143965709) (lf 9150485880549023481910) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564833) (lf 141302814277714) (lf 1564833) (lf 1564833)) (node (lf 66528037642313) (lf 1126007667169984538) (lf 66528037642313) (lf 66528037642313)) (lf 6346364587667236257808)) (node (node (lf 1302559) (lf 9298276019115222040654) (lf 1302559) (lf 1302559)) (node (lf 129207314784459) (lf 882796790993436680) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846332147) (lf 1126035154961088548) (lf 16846332147) (lf 16846332147)) (lf 8043555121041219354652)) (node (node (lf 103365905588364) (lf 1157562552718147598) (lf 103365905588364) (lf 103365905588364)) (node (lf 5772050515) (lf 1125977980355690510) (lf 5772050515) (lf 5772050515)) (node (lf 140204713140459) (lf 9224444002425929318470) (lf 140204713140459) (lf 140204713140459)) (lf 7822257243650597011486)) (node (node (lf 3825541145) (lf 134149076582436) (lf 3825541145) (lf 3825541145)) (node (lf 122060556427466) (lf 108856349179924) (lf 122060556427466) (lf 122060556427466)) (lf 3490077) (lf 9297969755648862617644))) (node (node (node (lf 43433863553039) (lf 9371873833230728282170) (lf 43433863553039) (lf 43433863553039)) (node (lf 5637734469) (lf 1157562559160598638) (lf 5637734469) (lf 5637734469)) (node (lf 1117020815994978472) (lf 882796790993436708) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 6862963493724590800912)) (node (node (lf 29140078370853) (lf 9372026973210245202010) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793849541) (lf 107757643005960) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104664461525) (lf 8560181054193896308774) (lf 139104664461525) (lf 139104664461525)) (lf 8855274910680699322396)) (node (node (lf 1071961176664227982) (lf 141304022384660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120960776315076) (lf 8560036925811680657422) (lf 120960776315076) (lf 120960776315076)) (lf 1153060609606779068) (lf 9150566932148176764958)) (node (node (lf 8254906427) (lf 1071947978161569825) (lf 8254906427) (lf 8254906427)) (node (lf 14832853197) (lf 1098987168514752532) (lf 14832853197) (lf 14832853197)) (lf 3440961) (lf 8855364991469339918380))) (node (node (node (lf 936845490254913676) (lf 9150503904843137646664) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 118211393167559) (lf 91262015406088) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826572574767) (lf 137447141163044) (lf 69826572574767) (lf 69826572574767)) (lf 6641539518842936737816)) (node (node (lf 1384489) (lf 10804690952) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 76968230027276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 65978684325942) (lf 1126007667169984562) (lf 65978684325942) (lf 65978684325942)) (lf 8043537107742221467678)) (node (node (lf 3892740147) (lf 141302814277658) (lf 3892740147) (lf 3892740147)) (node (lf 5973401685) (lf 1098956382189273102) (lf 5973401685) (lf 5973401685)) (lf 140204310388927) (lf 9371765736944066543656)) (node (node (lf 8389107771) (lf 141303753916466) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 5503221786) (lf 14967038159) (lf 14967038159)) (lf 3375457) (lf 9372062976718496792620))) (node (node (node (lf 84628054252200188107194376) (lf 8855392030659290234956) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 114912455614661) (lf 127550328356872) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144046262788374702) (lf 1044946171204288548) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 6715326497336932417564)) (node (node (lf 376876) (lf 88520081686540) (lf 376876) (lf 376876)) (node (lf 5436465169) (lf 1044912086343630860) (lf 5436465169) (lf 5436465169)) (node (lf 66528440295513) (lf 1108013059601662002) (lf 66528440295513) (lf 66528440295513)) (lf 6862999530218191224862)) (node (node (lf 65424767508531) (lf 107756703219745) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398278219) (lf 108856349065236) (lf 51133398278219) (lf 51133398278219)) (lf 3482023) (lf 9298140890235679752232)) (node (node (lf 8523341879) (lf 141300532396102) (lf 8523341879) (lf 8523341879)) (node (lf 1810593) (lf 107756703334426) (lf 1810593) (lf 1810593)) (lf 3449251) (lf 9298276001523035996206))))) (node (node (node (node (node (lf 319503) (lf 7822320306140008218676) (lf 319503) (lf 319503)) (node (lf 17114325175) (lf 1126008769299300422) (lf 17114325175) (lf 17114325175)) (node (lf 1712289) (lf 130849266090010) (lf 1712289) (lf 1712289)) (lf 3416479)) (node (node (lf 50031738740763) (lf 9150666036628746534988) (lf 50031738740763) (lf 50031738740763)) (node (lf 8560262142083443769540) (lf 3355738120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584211049) (lf 127550328815652) (lf 7584211049) (lf 7584211049)) (lf 7822131141761518780444)) (node (node (lf 3020201997) (lf 141296773922830) (lf 3020201997) (lf 3020201997)) (node (lf 7583965201) (lf 747675606019375118) (lf 7583965201) (lf 7583965201)) (node (lf 136905775554793) (lf 8781541999571487998020) (lf 136905775554793) (lf 136905775554793)) (lf 8855247890182446678046)) (node (node (lf 11437512784544570728498) (lf 108860308766756) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 52232909905947) (lf 134148203511828) (lf 52232909905947) (lf 52232909905947)) (lf 3457297) (lf 9298275998224501112872))) (node (node (node (lf 112711552868493) (lf 9150666024534118629430) (lf 112711552868493) (lf 112711552868493)) (node (lf 2105533) (lf 135250735710290) (lf 2105533) (lf 2105533)) (node (lf 65978214719528) (lf 1126008766681628698) (lf 65978214719528) (lf 65978214719528)) (lf 8043483056850111528976)) (node (node (lf 10551960982613844549646) (lf 9298239993616737894484) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128657491869899) (lf 1098969576328445960) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528305913909) (lf 1044926379994791974) (lf 66528305913909) (lf 66528305913909)) (lf 6862999529118679597084)) (node (node (lf 7449468967) (lf 107762944606228) (lf 7449468967) (lf 7449468967)) (node (lf 64327403610195) (lf 909805195020763150) (lf 64327403610195) (lf 64327403610195)) (lf 9298289549712696230074) (lf 9297996769550045495326)) (node (node (lf 12416622761) (lf 91262820859937) (lf 12416622761) (lf 12416622761)) (node (lf 6241869909) (lf 134148203626516) (lf 6241869909) (lf 6241869909)) (lf 3359023) (lf 9297996777246626889772))) (node (node (node (lf 95668115996815) (lf 8855419042361449857082) (lf 95668115996815) (lf 95668115996815)) (node (lf 125908377247941) (lf 1157562559697469558) (lf 125908377247941) (lf 125908377247941)) (node (lf 137454927306954) (lf 1071947978161569828) (lf 137454927306954) (lf 137454927306954)) (lf 7822230214356251344912)) (node (node (lf 1368103) (lf 9372063014101892137072) (lf 1368103) (lf 1368103)) (node (lf 990906280989720716) (lf 1071965570347876360) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9298276040563618382004) (lf 1044926379995054118) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 8043699236229295472668)) (node (node (lf 3288670225) (lf 91270269943834) (lf 3288670225) (lf 3288670225)) (node (lf 65426915254355) (lf 78070828908558) (lf 65426915254355) (lf 65426915254355)) (lf 69827243663423) (lf 9372026940224896368670)) (node (node (lf 8254873627) (lf 107762944606258) (lf 8254873627) (lf 8254873627)) (node (lf 6376087639) (lf 1098989367538040852) (lf 6376087639) (lf 6376087639)) (lf 3375433) (lf 8855401020266358947884))) (node (node (node (lf 46182978256917) (lf 9298113886230101524552) (lf 46182978256917) (lf 46182978256917)) (node (lf 1646665) (lf 127550328307720) (lf 1646665) (lf 1646665)) (node (lf 61580100878382) (lf 1071964470836232228) (lf 61580100878382) (lf 61580100878382)) (lf 9297870665461944008728)) (node (node (lf 57727112224777) (lf 141300800765960) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717255) (lf 747674506507796492) (lf 131405532717255) (lf 131405532717255)) (node (lf 140204310421719) (lf 111056177938482) (lf 140204310421719) (lf 140204310421719)) (lf 8043555122140730982430)) (node (node (lf 64324987412517) (lf 135250735710234) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 108856348983316) (lf 5973385241) (lf 5973385241)) (lf 2105473) (lf 7896107275837910876200)) (node (node (lf 8389107741) (lf 1157536168062566468) (lf 8389107741) (lf 8389107741)) (node (lf 778321) (lf 137447141048346) (lf 778321) (lf 778321)) (lf 3514795) (lf 9297996778346138517550)))) (node (node (node (node (lf 4899151881) (lf 9150666023434607001652) (lf 4899151881) (lf 4899151881)) (node (lf 516145) (lf 141300800831562) (lf 516145) (lf 516145)) (node (lf 1990891) (lf 891820483057057818) (lf 1990891) (lf 1990891)) (lf 3359103)) (node (node (lf 15944730714125) (lf 9372081008709192351820) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033081294923) (lf 5503221768) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161841) (lf 137447141425188) (lf 7584161841) (lf 7584161841)) (lf 9150296715071022415900)) (node (node (lf 4094009381) (lf 1157536164438687758) (lf 4094009381) (lf 4094009381)) (node (lf 14027448465) (lf 78070828662798) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 8781560013969997512772) (lf 2056315) (lf 2056315)) (lf 8043600158137004769310)) (node (node (lf 1107989974287311014) (lf 8657715236) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 50033349713947) (lf 882796790993436692) (lf 50033349713947) (lf 50033349713947)) (lf 3424537) (lf 8855220876281263800364))) (node (node (node (lf 112161729937549) (lf 9372062982216054931510) (lf 112161729937549) (lf 112161729937549)) (node (lf 1450145) (lf 1157559260223012968) (lf 1450145) (lf 1450145)) (node (lf 128108474212521) (lf 137447141425178) (lf 128108474212521) (lf 128108474212521)) (lf 8043492064049366286352)) (node (node (lf 270365) (lf 9298140915524447191126) (lf 270365) (lf 270365)) (node (lf 6241755211) (lf 111055640870920) (lf 6241755211) (lf 6241755211)) (node (lf 68177573347380) (lf 7305793449980110340134) (lf 68177573347380) (lf 68177573347380)) (lf 9371765730346996776988)) (node (node (lf 91277957943850287122137102) (lf 10805198868) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 1107963581577854990) (lf 64327135043605) (lf 64327135043605)) (lf 68727732084797) (lf 9298077834343338311710)) (node (node (lf 16711622809) (lf 891803994342080550) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 909834881834975252) (lf 6241820749) (lf 6241820749)) (lf 3506487) (lf 8855337969871575646252))) (node (node (node (lf 1187857) (lf 9150666026733141884986) (lf 1187857) (lf 1187857)) (node (lf 125358554284229) (lf 78067741605896) (lf 125358554284229) (lf 125358554284229)) (node (lf 8389238829) (lf 108856349179940) (lf 8389238829) (lf 8389238829)) (lf 9298077826646756917264)) (node (node (lf 3691372583) (lf 10805583892) (lf 3691372583) (lf 3691372583)) (node (lf 44535523139599) (lf 1108013059601661960) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023543) (lf 891820483057057842) (lf 2023543) (lf 2023543)) (lf 8855419025868775440412)) (node (node (lf 11879702673) (lf 108862456250394) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415303) (lf 7453367389375915655182) (lf 135804250415303) (lf 135804250415303)) (lf 115457138711704186634747966) (lf 7379481348182792060968)) (node (node (lf 137451705696443) (lf 141300800766002) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523604055) (lf 1108019656671526932) (lf 8523604055) (lf 8523604055)) (lf 3359055) (lf 9150566939844758159404))) (node (node (node (lf 1499295) (lf 9298239987019668127816) (lf 1499295) (lf 1499295)) (node (lf 57729259986953) (lf 2416132104) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735759) (lf 108857154650148) (lf 140203907735759) (lf 140203907735759)) (lf 8043618169236979400728)) (node (node (lf 101166882300070) (lf 141303216979976) (lf 101166882300070) (lf 101166882300070)) (node (lf 131406606491847) (lf 891789696731217932) (lf 131406606491847) (lf 131406606491847)) (node (lf 1117028513516011702) (lf 1107996566926999602) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 6641611579735509680158)) (node (node (lf 12617973941) (lf 91262015537185) (lf 12617973941) (lf 12617973941)) (node (lf 14564384981) (lf 130849265893396) (lf 14564384981) (lf 14564384981)) (lf 1056881) (lf 9298077839840896450600)) (node (node (lf 12684992669) (lf 1098986072023400516) (lf 12684992669) (lf 12684992669)) (node (lf 106390194915959185433296928) (lf 909818389160312858) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457393) (lf 9150485876150976970798)))) (node (node (node (node (lf 40134926082057) (lf 8043618185729653817398) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564861) (lf 1157559258209747018) (lf 1564861) (lf 1564861)) (node (lf 16443547845) (lf 1071964470836232218) (lf 16443547845) (lf 16443547845)) (lf 3473791)) (node (node (lf 85837127663781805736230924) (lf 9371927887421373104206) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6040436811) (lf 135247849357320) (lf 6040436811) (lf 6040436811)) (node (lf 9445818464106941382832) (lf 1108016358136594468) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 8043537106642709839900)) (node (node (lf 11812577420) (lf 1098966829294845966) (lf 11812577420) (lf 11812577420)) (node (lf 14027399313) (lf 78068681228302) (lf 14027399313) (lf 14027399313)) (node (lf 69827243499579) (lf 1126007667170099268) (lf 69827243499579) (lf 69827243499579)) (lf 7379535385880762466334)) (node (node (lf 3825639465) (lf 141303216980004) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139083) (lf 1098969576328445972) (lf 138003542139083) (lf 138003542139083)) (lf 3375389) (lf 7822230229749414133804))) (node (node (node (lf 2080514063) (lf 8043708259921224646714) (lf 2080514063) (lf 2080514063)) (node (lf 1613893) (lf 1157559260625666158) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 1099009158747635738) (lf 136904835670185) (lf 136904835670185)) (lf 9371657637358869921808)) (node (node (lf 1319069) (lf 9372026971011221946454) (lf 1319069) (lf 1319069)) (node (lf 5167947789) (lf 135247849472008) (lf 5167947789) (lf 5167947789)) (node (lf 139104933028053) (lf 9002893904764476096550) (lf 139104933028053) (lf 139104933028053)) (lf 7822257242551085383708)) (node (node (lf 1071961176731410598) (lf 141303216979988) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134704738771141) (lf 7305658328797149446158) (lf 134704738771141) (lf 134704738771141)) (lf 8389566525) (lf 8043735266125826129950)) (node (node (lf 67624059232283) (lf 91270270304294) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241755165) (lf 909835981346619412) (lf 6241755165) (lf 6241755165)) (lf 3522875) (lf 9150503889449974857772))) (node (node (node (lf 82209907429036952849055752) (lf 9372062984415078187066) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 5839069255) (lf 1098956382188716040) (lf 5839069255) (lf 5839069255)) (node (lf 8322121772) (lf 130849266090020) (lf 8322121772) (lf 8322121772)) (lf 6641530511643681980440)) (node (node (lf 11678318759) (lf 141303619682337) (lf 11678318759) (lf 11678318759)) (node (lf 52232104534031) (lf 6124958620587021942796) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826975031351) (lf 1071964470836232242) (lf 69826975031351) (lf 69826975031351)) (lf 9372026939125384740892)) (node (node (lf 16174686377) (lf 10805198874) (lf 16174686377) (lf 16174686377)) (node (lf 14967038151) (lf 9002920913168100835342) (lf 14967038151) (lf 14967038151)) (lf 140204578889967) (lf 7379517376979811090472)) (node (node (lf 4094124085) (lf 141303216980018) (lf 4094124085) (lf 4094124085)) (node (lf 8523603999) (lf 107756703219738) (lf 8523603999) (lf 8523603999)) (lf 3391829) (lf 9298239971626505338924))) (node (node (node (lf 117659959279768) (lf 9372081006510169096264) (lf 117659959279768) (lf 117659959279768)) (node (lf 99135164195684672269221896) (lf 108856348983304) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203773485231) (lf 1107994367903711268) (lf 140203773485231) (lf 140203773485231)) (lf 6346391615862070296604)) (node (node (lf 127555698294953) (lf 141304022384648) (lf 127555698294953) (lf 127555698294953)) (node (lf 8781650092566125297806) (lf 1125976880844144652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528440393833) (lf 134148203888690) (lf 66528440393833) (lf 66528440393833)) (lf 9150368773764572102686)) (node (node (lf 16376103093) (lf 10804936740) (lf 16376103093) (lf 16376103093)) (node (lf 14564270233) (lf 91262015537172) (lf 14564270233) (lf 14564270233)) (lf 2105585) (lf 8855401018067335692328)) (node (node (lf 8523341883) (lf 1157562556342026308) (lf 8523341883) (lf 8523341883)) (node (lf 1826977) (lf 1098969576328445978) (lf 1826977) (lf 1826977)) (lf 3375481) (lf 9298086850338686091310)))) (node (node (node (node (lf 42334217707533) (lf 9298059833138968330294) (lf 42334217707533) (lf 42334217707533)) (node (lf 2105535) (lf 130849266352161) (lf 2105535) (lf 2105535)) (node (lf 66528037642281) (lf 909835981346619418) (lf 66528037642281) (lf 66528037642281)) (lf 5829873768000938803216)) (node (node (lf 34636696870927) (lf 9372062995410194464846) (lf 34636696870927) (lf 34636696870927)) (node (lf 129207314800843) (lf 891803990382395400) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846348531) (lf 882796790993535014) (lf 16846348531) (lf 16846348531)) (lf 9297933718055750565916)) (node (node (lf 1433647) (lf 10804740116) (lf 1433647) (lf 1433647)) (node (lf 6040485971) (lf 747675606019506190) (lf 6040485971) (lf 6040485971)) (node (lf 9372081034555501134042) (lf 1044946171204354122) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 7896044219945569435678)) (node (node (lf 8120639529) (lf 141303619682340) (lf 8120639529) (lf 8120639529)) (node (lf 137453853442267) (lf 111055640870932) (lf 137453853442267) (lf 137453853442267)) (lf 3522845) (lf 9371765739143089799212))) (node (node (node (lf 5301985295) (lf 8043735281518988918842) (lf 5301985295) (lf 5301985295)) (node (lf 5637767237) (lf 1108019659557224564) (lf 5637767237) (lf 5637767237)) (node (lf 1117024664621220008) (lf 891803990382395428) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 7527046280379342618640)) (node (node (lf 28590255439909) (lf 9298276025712291807322) (lf 28590255439909) (lf 28590255439909)) (node (lf 112713566560397) (lf 1044942872669356040) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664461493) (lf 8781541983078813581350) (lf 139104664461493) (lf 139104664461493)) (lf 9150422815860589019164)) (node (node (lf 3288719401) (lf 2416189466) (lf 3288719401) (lf 3288719401)) (node (lf 134155184308437) (lf 9002758783581515202574) (lf 134155184308437) (lf 134155184308437)) (lf 1153060609204125884) (lf 9298140884738121613342)) (node (node (lf 67624193450011) (lf 1157555957258895398) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853149) (lf 1107994367903711252) (lf 14832853149) (lf 14832853149)) (lf 3473729) (lf 9298086849239174463532))) (node (node (node (lf 29139004497941) (lf 9298077857433082495048) (lf 29139004497941) (lf 29139004497941)) (node (lf 117661570236615) (lf 3355607048) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129856700463) (lf 891820483057057828) (lf 62129856700463) (lf 62129856700463)) (lf 6862900447727854010392)) (node (node (lf 22542605918217) (lf 2416189448) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300615) (lf 76969169551372) (lf 114912858300615) (lf 114912858300615)) (node (lf 69277219209270) (lf 909835981346619442) (lf 69277219209270) (lf 69277219209270)) (lf 6641602572536254922782)) (node (node (lf 3892756531) (lf 130852689133594) (lf 3892756531) (lf 3892756531)) (node (lf 8120901719) (lf 2416132116) (lf 8120901719) (lf 8120901719)) (lf 9445881521099734106334) (lf 8043618178033072422952)) (node (node (lf 4094074909) (lf 141304022384690) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 127550328438810) (lf 17114587351) (lf 17114587351)) (lf 3408225) (lf 9372080991117006307372))) (node (node (node (lf 118759605141657) (lf 9298113888429124780108) (lf 118759605141657) (lf 118759605141657)) (node (lf 119310502125765) (lf 130849265893384) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080995317913600174) (lf 1071967769371164708) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 6862900449926877265948)) (node (node (lf 475180) (lf 1098966829160628236) (lf 475180) (lf 475180)) (node (lf 5436448841) (lf 1098955282677383180) (lf 5436448841) (lf 5436448841)) (node (lf 66528440295481) (lf 1099009158747635762) (lf 66528440295481) (lf 66528440295481)) (lf 7527082316872943042590)) (node (node (lf 65424767508519) (lf 107762944606244) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626206978123) (lf 111055640756244) (lf 67626206978123) (lf 67626206978123)) (lf 3514795) (lf 9371927866530652176424)) (node (node (lf 4228243487) (lf 1157552660871446598) (lf 4228243487) (lf 4228243487)) (node (lf 1777873) (lf 108856349179930) (lf 1777873) (lf 1777873)) (lf 3473785) (lf 9372062977818008420398))))))
set_option maxRecDepth 524288 in
private def p23371 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15dc2b8876b083a20ba3b5c5770ae21dac4384da98b4217722c3c58f0bfa17822bec57d0b0d168630885a09b4f05ec26f4da1838a057a6cfc5750ae2126c2758d9d86860c726cdc5750ae20d64275480184ae08f23ddc5770ae615c43dd88011191208608e87bb10413656191823c9b230e34190488b80ba1942418c6af0fbf15cc2b88831089211342e587de906315dc2b985711192172c3dd482f88461e12415c9f5055a28623b5c41f0ed5209600a88ec90470fbc2828d810bc120862b985710aee23241188227023a200622687de8f7715dc2b88449089e1f623cfc22d044e05ba2c5c5810b151abe2e586ae8ebb06c407f46af8ae215dc4458573111e112c3dd466d844e08c42b88577111615cc447844b02321eea324c5990c0e16322f7c57d0bdd172e1188227022913362f885ca898f133420684c68af715ec336858388020fec19f457b8ae215dc4158573106215d4417858310421074224882308961e7c2508369080208cc1168d950032009c01486490d5e367c2bd466d8ae215dc4158575105e160c410841d0ae620c441284a30cda1c561278d73082e28ba336c571104a0fec20285710ae620c42bb882b0b0620842248823058e00642ba882f083a08b4113844b0f3e009c01486490d5e1c540cd816f1001160e2b88577105615cc4188da90ae215dc415866d0eba160c2b98831080208cc116844b0f3e366c32480111b3919b62b88577105615cc418840508020fec2258db10f3e366c324866d058e0a2c00c802908361abc38a88251b2215ec25083409b2315c42ba8db3105d15ee2b985711062079c1dc857710560c1c0a580b30aea20bc2b382330af51c562b985711062079c1dc857710560c1c0a580b30aea20bc2b3823309460d942bdc5050bf217ec2bc857b0b3216142f0809500a60fbc05080351b221c52336c5710aee20ac2b9883108961e7c6d88575105e159c20083fb046608b411382370482209425183650762369420d85050bf215e42eb833500fe19b40308da09b4b08c411680f68b0715c42ba882f0aee20ac118822d0b06106c20f80f70eb9160e2b88575105e15dc4158573106210141fd844b08921e7c4118db11b5e36ac1638019004e00a432486af0166052c1dc81e71b4a160c2bc8599012a025c6d38db386da36b43364db18ae215d44178401046608b46cf4daf8ae215d4417882506ca15cc41884a30aee20ac224882308961e7c2b38231044e14142fd857b0b0a366c324814b023a369600c80270c9202cc6d24dad880208cc116807e9b5715c42bb882b0ae620c41208da98892208a6d3c5710aea20bc2bb882b0ae620c42b3840508020fec11982270682026425086af0a0a023c2fd844b089215ec3cf88230b0a0b1c01386490296369618380569b470e4c5074da18d5e00a404d4d9f83423672302c6070c09367603f866c9b3710141198231004e01726ccc3330bca17e22cac5810b29365e52181c313b536562b88577105615cc4188231044e112c08c879e8fc3089c10f87e1039d364e50582d114791a7e0b580c48d371a6c0ee81d90d3d1a6e34d81e50d81364610f83f50151363e1f785511af617726c6c49d08210f6e18583db1b1a361c204829906e6094224cc577093136361dd83bd04a116ee2dd82149b17121c2334d878616361c2044d7d9afa08526c4c49b09d9361e13f82f49b0b127c2754d838b0217a26c0c57b0bf535fe1f785990c0e177a198c3a7078e0d7418c83ef0662177c2f2c6070bad15fe2bf85e507dd35f62dc8d7b8c22183a6bcc299073935de647838f190916a630385a89aeb260c4bf82349ae710541274d71886e14326b7c2410675268e4d189a5046935b624f841083d707ac0b84205840a072a6b5c55709e535a630885b28aab15a42aa4d678ad60ee410a80970b76359630385989ac715bc24882150bde17c42df4d618ad615bc2294d5d8c22173a450c5770ae615c4450845d11351e4e2b987930fe534ee1648296921b15dc2ba8d5c8fc31f8422085770ae2243423d4d2f85a60a5a486c21f0fc211042b98571044e34bc3f08d3b05da0b9c4864d5f84de23ca413c5770aea108421188269abb108421188b29a7b1104699c5770ae211ea3f0c5730ae2089c10f8d3d0fc234be0e585248fc7059c06247e18fc60dec69e80c70462087c4e98d2f026e10444eb80c70aea15c4116821f093e27740c781270fc234cc1904d2f9a7a15cc2b8840d1a5e14826adc2bf04a13566194831e9aaf0d0c1904d51891a1092475c4a502b91f8e6a8849d093e1f8c00188ea8fc71f8c4b28a411aa707046a247e39aa6031c10f822d031e1f8a6aac12701f920b6194823e8fc70dec2ba857302b620b418f47e18aea15c409387e30fc213441904d53830625a40e081831482350c4d04d519a7a353e2b98571044e087c6a6c1cb0a41352e0b380e10185352600589f8905b129c254882c9a8f023c033490d800e002c4864d458306057a6a1c16702b935060b4815c9a7f0aa414a4d3389aa135c3ff47938aee15cc69987929a7b15cc2b8840f088a34bc2918d3b87f60fd41ce4d39855a0a5269bc1c102bd34d612082c29a6715dc2b9844d089e1fea698c0fd0212262a3c9c79308921e3a697c1b11a5603fc696c109132d34ae093810082930c0c0a48421092134a606980f09a4f1014200825d050d) (ReplayFast.packedGroup 6 0x291a3a8c51114851d3e3a887730ea610743a74777824a26fa3b3c5750eee1d9a461c10901fd23061a58a2a8ef328041a58a208eef15d43bb890d0ef121ae0b280c48ecf1ddc435841f0ecd22e645c8da312b122e61c8838d12a91dfe2ba857100d2230420f877e91630fec1fa83a0915f150c1c8884c915715dc2b980691176144c423489f86f60c82436c4a30ee9211629685188ce715dc2b88672908715cc2b8886d10e221142888842912f150c28d489588921aba447c26701ba10fa43bc95d142621d61c9829690db15cc2b8888f108121a61c883208ef715dc2ba886d1172108c3bd47518aee15d43a848278eb613c23fac89f0fea117444c47778aee1dda40ec11f0201206e5098dab052d1fbe164811f09011e262bb85750ae621da3bbc777121a21a23b5c5750ae201a43b58789084221d23b9c41f08421fba3a8c7f90ea2108c3f6477188ba04023adc17b02bd1d5e2bb85750eae209c40d841f10391d6600589fe8eaf15dc2ba87590eb610743ab47658ee21dcc20e87648f1315d42b8876b0f111de620e8778911f22bc28988b09117135c28d4877918a1e0c211886e90e3145c28a801690cb20f444b8513112921660e38100907b15cc2b88837107a144441d478f801627123c6c78f08b61e3242bc2a9052520566a489b28fd709a411d47d18f46144c3e847b188c2117c034478b92c2071c51e4785807600f437946d98d5e15dc2b988790daf116c3d8844b10f519ce3f5886508ba2182258c0af00c2067403e43bd896212f4208431186220ef420444918ade1242324c573035212e42844041815a0bec02085fb87de36a405345d78ada0d941f74587815e076c04280928b0706841b683ef0b0e01e2119c49f0a41005e11980170ae615c42ba88cb045a089c49c85831156129c0b98814846715cc2b88233080208b403f86730b0622ac0308db50db1160e00b85828b9b15dc2ba82810af503b60cf80ec8b1315dc2ba822d01de10ea1dbc2bf00590c062f385888573052c1838052802f005c20d84a10ae615c42ba88cb0ace08cc200822d00fe19cc36b82b90ae215cc339823308020fec11380990db2018419e88aa857315cc2b88575119608cc116840100fe19cc1b681a10942005c20d85670a0a02c42eb85fb0bfa17842fc86070b9a08dc3c28241111e192403483010ae615c42b3823307f60fd4113801901321b641db83ef05720a341ce88c3070a0e244ac47858ae615c42b384a1002e106c119822d080201fc339857511961b5c1fd82271156018404c86d88baf15d400b88570aee10e200bc23307f6089c04c85710ae615d44658069046610142008231045a175c03f828b0ce621dc20e801711d9175e2b885730bae21dc03485730ae215d4465841d04661004118822d00fe23b43398017802e1e122ebc2370ae215cc36c80af094215d446580690ace08cc20083fb07ea08b403f86730bae06841b6801910b2223c18083b71b4a1e2c20f8a1d0a0a17e42fd86070bfa17342f082b907de25741468387073a230a42cc8570aea15cc2b883fb07ea090415f88ab0986018424e8931127a24b41cd838d1185215e20984170ae615c42ba88cb00d2101420083fb067a22ac42b841d051621da42bc93313d60cac50e482182122642409c49b0fc3104c20847d9821226523c2c0f70f151d8e24d8d9f0646130a36bc0b103420db403c8db30a0916762f3859c8baf175c113821f03951b5620b84108b33166436a86c3010e1a4a2ccc5990e52020c42645d78bae19b436b45d787f6089c2b98571080a08c424e8521088a175a36bc2270462044c03485730ae2216422587a88ce30904163466d8cda071c0e089de8cdb25b40e1894a8ca301a42ba857110ae107c3b14599810a02043a0458d890e01a22bcc1c701fd026e4dd8a3103062752034c22700d20fec11985710aee15e404d86d68af319442c6857900d215dc2b8840507f60b1c33685990ce222a412088708cdb15c42bb8069044e08c408e87d9080a08cc00d888a8ca301a4324c231044e208435745d782320b143f045998ae215dc2028231046601a402e86510bae16642b988c9077202bc2ba88c707f6128c1b2866d012e0cd400e82370c9119b62bb8571080208cc11680610cd919c62b88577080a08c4119806900ba1944200822d11b6004c336c07f0ce11926163866c8b1b15c42bb80af00d215d44638405046608c42c685f90c92204c6d6867106da068403d805d0ca200443c28567046208b4113817901ee128420d85048f3f106c6d246498ae215d42bb88c70b1a19246d686708c93066c057836d00be01e2034c5730ae215dc4648575118e0064034867101620db40d0879f102636d43244d8981620ee402f809691d715d42b88d888b1f17f42c748b7880a08cc118804300b5192636b83b900be025c324807890a716f410a47e18f761aba2d8c22d044e05c22bdc415087101b6058807d00ae01ae2c785fd0b0901a62bb85710ae623242ba88c70ace01a46da806d00d61d1c36b88b70af613c41af84d5032a07ec4b489dd010223ac42985010fc2160630181890b0216c24dfc12b137d16b630885ac9b6b0fec1198227013135fe6bf80949b6718042c9c5e70b2536c64f681271359209621088249b5f15dc2b8813308f936ae4ff8a1305a228b2417c18d09d9025e0f380968ed7)) (q (ReplayFast.packedGroup 6 0x10226d3c44101fe03f40d8811f01b617140bd854109b613dc5f185e117ad368e2e280db0a82369a6c1c1c11b0617846074d8789b6109c2a08da29b0707043b58c229ae3039c0604d679a762f7c1c785c1052e0d0c1a582c904ca31c22e3c0ff01fa06c408f85c71aa305ec06d45d1855a03562e8823e817f05ec0ac80d501ba02fa69dc1090bd132a606e80c0994f17042eac297068617525fac38f1a76098259fc13301ad26ee133823a935f0bc4130447f81fa0a4c22a811f08fd25e60b2815a92eb0cb418e492382f6242606d88a1823e03f236ac17b0202047c06d461184ce183e16482608c0f03f422a811f137517f6195831c8be30ab414945e9818203f42f3c0dd0bc7047c06b45e1893a1b522efc329063901065f689af071e070414a82970116040415781ff008117762bf86188bb3099c13045d78a56121422845d5859209922e8c319052912ae156823e819713dc2558449084900fe01f850f0195173e13285c985920a4a2e1c25b0526099c2dbc2a9049907e6156823a807f00fc28781090b8603f407f8d6103f216dc2e08ca7134e03140fc819103ae07246b48db301ca03022dbc34b068e0d2465083430b6d170e084803f01fa03fc08f81b10b86171c65445c5888236a4241837b1a75170e1a58ca106920d1c1a1810901fa03fc0f98d610b6f031428781d7134e0994164829705260e3c1be82ab039216dc1f745c1871e0c822c1c4df064215041bd8528807f00fc08480ff02b2031201fc109051a00fc07e40b18162160a057c0af1acd12c61b384b0812f02bc04b45bf8aea35c2282c56d0a09140e2b68502812b02bc04a4093815e024a2a8c5690aa1154e2b485528a9b15a42a6454f8ad2153a028c0b300a114062b6850080af02cc02b40538166014a03ec0b100f901e6058807880f702c403d45398ad614e22dbc5c50b6d167e2e2859e8b7b179c2ec45a38bce168a2dcc5f10ba116d62fe85c88b4f181c2da43ef8bd20fba2d2c5e307dd161e2f083ee8acb177c1f745638bba0fba10ac5c1042915862df8214814b02b4052405581660152053c0ad014d0ae605982b883d70eb42c341a7834e07aa2afc7b11141017605d805c80b702ec02d4099816e026224bc577092d12562bb8494892715dc24941498ade052203fc0b900fd14fe2b9853e8a1b15d4286455b8ae21592285c5750a1514262ba8508815302d4054453d8ae2158a1d7c5710ac106ce2b8855e830315cc29e417d842a16f40b1c5fd0b4904862958526807f057c0d981b90382056c0b1816702ca00fc0af81c117e900fe0d8811f021211042e3834306920d2c1a3817d007e0dec1be8da90ae215042ad84db0ada060409083af09ab1154149847f890a0b2423f43af8556248c19ac21507de360c2e1418188822cfc4848b37093a098c29382650a5614ec6c38457055a2cd201fc297007e0cd20bec96d17d9032e6228c43187605f4065810082fb25bc4b883af030205f42e78105021608542dc85c30c22171430785a70bd204bc26a831d06420e9c1c2855309b2175c16782ab0525173e06580fe89ab25bc4b8834306920d2c1a384d5187e099413182c904ce0a5c6a8837d07dd0ebe0af80cb83822f4a05ec0cb017a33a449e8c50817b060c2ea80bd0baa060c63f8c7b18fa35140d881c101a2002c07180070b9e2c9c1d783208bab1754092811f030631fc63d8b271a8a06c407c83af0b8f137c190854106f636a21d7c343069625b463640cb81960ebc679893d18a50ebe6d683af0b67042407e43af98aa315c4ba897901fa0404082810b0b8e06140bf82150b72170c30885c50b6617a40e4838f06420c7c14a8349068e0ebc15583ee8b8f04040d880fd0016001c00185c7071e173a6d6c5d51b5936d606480c08bab04242ea4dad824a315c5908dad06420e3c5ea4db38b7208526d6c343069625b462740bd81a203f405e815a92c308542e285c28197252c4b080cb1a93000c54740cb8306252c6a281b10382032c00580070006171c5f085cf86f611046a484df09ba150427b8529093a2f8a2e3c321063e0a5414b8349068e0aac15782ad089a0b742e885cf0be218442f185c704ee109446f85d6819735140e081b10306252c5f080fd024a047c22080cb06f636a42a084df0696000c6a44da98882149429584531b47121423e4d498686293c4dfc96d17b1032e0928321052a0a5c1a4834b068e0bec15682c905ba173c30885c7023e000c0658277085226ee242847e92db0bc41324961929625560018a909297042407e85d58196030219ac29506420a5c19a82fb06920d2c16e8d5d0ba90cd614a8321063e0abc1568347066924f6070888b8212030210dc15f11160c8209ec38d052d04e609c821b027917ae2f589338c22169a498c00511dd21962ba857109da05ec43248e3800a238a486c009121d236e1c782969197147c1bd82968b1b150c2c6486582be21c419042338ae615c4119483d907a21c4432483980d215dc2b98838918f14b451748658ae615c443248399072144c44d48c1940228144ff8a0b0ece150c034476b82ce02fa26bc4d70ed5218e202840104860a1a3b3c48714011d9629684aa8eaf15dc3b287570846107c43047578aee15d444c842110c5135e3b384d70ead1de626b815e8ee71de451c474f8aea1d3a3b2c5770aea1d923a9ca0b1182) (q (ReplayFast.packedGroup 6 0x170408081b105ae0a4c14a82c906f60ed42438bdf09070a0413043b588a21194295854106fb1494207852285af049c07e844d1b7e119a12fc343024e169c12f848712a9097e1a1846708ca0b24268825f0006099c2128a9082470924091800b18e5048e09182d70493042407e812704920d8c0058ac686c7037c0604249849209de20a828104c20b242db82928493042407e81271b71048e146850f0686169c05e40e9825603f2020c0d1008203a461f834b0b822f4a074c0d10082311c1248253046e03a446f8c4481d3034462382e312e225bc243812904ee048c0a1810502160a4c14a82cd06fa03a2171c38505aa0a5a13bc4fd084a0d8c18e424984a625c44b7823706860d1c1a485a7188a05f40a1c487024604a4082810b028505f614a838f17a5050e1578142825304a42a584648247121c07f80fd08a611540f98123076a07740a1c2ab01d30cd42d284ff099a109421380e904ed01060848483081605f407f80fd03e6092420d814306960d1c1a48040849300fc12482e305a2170a124c34b05c505f6241840b049217e4124817c8907120c084890501fe03f40f9817d083610540a1c1430b72269e15485eb863a0b2e1918250828732fc19089a70526115400482cb028612442f5812e934f16dc147898184ce096a4bec2d104b52416241817d11bf10542fcc28104c20b242fc45b98526117c22a417d8b8205f2020c0411941120e1a5810904923704171ccbd06322a7a124c3430b4e09941648297071e05f65f980ed863229c2068cdbb04920b8c4e58483134e042c08285b90a1e1704080800701a2002c5ec40d18b82106c482826104ce03440c1818502fe07246b481f9130225f46d940d181a2137c26e80030ad207dc0cf80ed11be05f24e5c5b906960d0c00389cb18be0ab46c1c295071e2f624f0c5a30429120e00585b913c2049408f85c117b21104482848293c304941a1834b139626fa4d3c00b0b7211044d389e09ae717045ec49e18882170423f82ad17ad269e1a183470692269c00389cb84ca241616482f10be22c8a171cdbb04920b8c2dc800b189e060c627815f03822f62241c4830a82137c0c18bd485c716e414085cd0b4e09841ee82e305e2001c4828d72937f000c54549a7930a261c22c80fd08fe049415782ab164a158c6ae82dd052e0e3c4df45b9821203fc07e81b10b72047c2e285410c0f36d426f45b98882042423f82ab055e03f40928d6108b20d0c1a58347069217442dc860713c2158c6ae82dd052e0e3c607460786860994178800314a916e62d3810901fa049407f8d61088211646c18607055e0aac4d3838f03820a5c4e582dd0b7216926c1c10908820b2414b838f134f29dc5ff80df1b05169e1408262849336ec2d38dbd049230fc0028a848493110408482490b82370c3f1c5f117d509263f18109088210542fc82c90c0e0aa41478da904911f8e084844104ce1f8c4d38dc38592181c6dfc28f0641269e12d85f1195d1f8e08484411b7e12743f18005018a2a6c0b38aa68b4f36f46dd85a7134e098416485f1187a269c13082c9082a17e24d3c267050207e461e45a78212170407f80fd1ac206c408f85c50a82137c26c819503e6143c06280c103ae056409f81c9134e169a6b9c4151ae609341b783c1081117e614985ed855217e412445a78b4e16ea0a4c1490a7218142f64dbd9b7611041a58347069236f461f81090ba232bc6e0cdbf093a1f8e65087e3198136f61a1826304ca0a044d4c2c91b7a042414b82930ba203fc07e8d61018a03041be82ab1352075c0f9813f032e0cd26dfc415082136f62f88c3c9b77116401f84591b730a3428780bc9b6f002c6104dad821203126d4c3230635369e15682930592368e1308d6784ce07e22d4c4dd0b5234be0bd80dd01b1250e27b84ac8f770ab441645f986460c722e3c2ad0b070e3c14a43c382d2056a167c5f90c0a14e2136c26d059d0c660848d70859f34ec1678c7306960b5a167cd3b059e0b5e2e08be0859f0d0c13282c9052e09c61c78be084db359c69d84410632170416782d7020a042c1e1811f026604042c1817b03e2036406e85a909ee13f427f8be3162a2f642f08d2f0ada0e141be826d055a171c214826904e2261419a45c7883a08ea136cc5f12fa2c8c19a82d304da096a2d4c4d9084e1504242844d0b9211ea2c1c1b109be13740fb84f706420e142c143c381b6035c0bd84df0a82120c23e830d0b510b5e18c85c6859f359c18c85c11a7611041e1810502161eec08f8133020206c458a893f1286232427b84fd09fe2f8c24e85e117ae0ab4149829505ae0b3c1bd837d0a520cd42a081f109bd232626e817b01b20374215842704ce1134454c5c904c1160e28784df09ba160c2b4855309fe127430d899912c11eee06d80d702f6137c2a0848308fa0b8c2d4c15709310f0e07f80fd0362047c6d143199a760d2c18c83c3023e04045ec81c1189d0f0e69d834b06320f0c0858105130a261c22080db01ae05ec06e8c4f1b0e056c0af84f709fe06e463a85bb0bc216a462f816d09ab0ab4195823e8787110407e811f01b6035c0bd80dd1b0e13dc63a85e118be0ab426a4319868634ec220826304ca099c16482e305de0a5c149838f06320ab46d38103089a113c212842909ee134406e87bb01ae11e423988a911920dcc1e183bd1336) (ReplayFast.packedGroup 6 0x116c3f84985820e03024b8c931140125be0e1815e91db27fc00288ec8e9f25cc4ca8997024e1d3a109c4790ab5082605985a50b0e15f42c78055042601f209cc1390276053406c41ab841202a203fc1ab00fd25562438454927f1504231493d800a2a9a0a7c04d009201760a7805c920b000c55d48df97d623260018a748fc7047c07c85ce8fc30f841794607800a29c223fc00b08fd17e629c86050b7517b616c812b017b02f407e45eb82f603622e8c10d01fd173e3ad80da8b8b2fdc0e08caa846b25644ab82348b8713dc21545b9893a130429345a980062ab22d3c18302b515ee08680fc82a7054c24a44fd800a2a7226fc00315610cc61988a7688ff000c53b44299afa154a198c27303f10abe1c78ca684ef0dec18f4143865e12aa06ac31d04ce0d0c13140bd85261134233403f81aa00fc19880d5007e11fc05e80d5007e094c4c6898f046e0abc13b8c87090e149423382c905aa09840a1826709fa1092157c237017a035401f84291886094c4c6898f023e035c06d80dd02f615ec1a184dd09be11842a4829304ee0abc643457b8b4e098c643852384ce065a23fcda718c510a606a803f1a91035605e810901fa049c07f803f1a7603521dac009149d07a6294851f03d214fa1a4c0d3121104960d28508817b02f401f8d3b1912049463185f10592368c6378a8f04d607e21a3c26903f10496220803f0bc2322c0928c8704ee0cc663782ab800a2a3a092c4f7024a047c09980fd165216a41a182ab001231ba155c26504c60b241338293089a1092136c0051561049606b80db01ba05ec6c340cb800a2b3205ec1250016049405e80cb137d05fe0e08d408293002c63740bd9b4e0494065803f18c60a34287814905260b24130828101790526154817f1b710496065803f1885032e287810901960ab414a845708aa08ec11f80c501820e9c0f084a90291032e01f80cb1296041665d80051545032e065803f024a041413b894b19690416220810901fe03f40d8811f0b8a11fc2a082a909b213d4136836305560984178846f0af60412155c281157909b6659817f882a0a041264125807e0a3428780bd198e0c6455140cb821200fc1a180cb0b4e09940bf812501f905fe65a8363158104961788105996604945a840cb8686173c1a182650196098a06acbf103823292065c2c9052e099c15581091ac200fc06a869f020a348c50f80ca820b099c17881090d3e0aac07e803f020a049449e8b58820b331c4da80cb8662032a06ac10901fa00fc06a803f199224f469140d58212110417880d506c6049452b85e116a1035666585e1196500fe08280d50b8205fc01f85f105920b446d18bd8807f041406a85c102fe00fc136831d06522f845f1832788820612082c17f020a03542e08bd68607001454442af89fa050a091c16102b50356157834b020a05fc09180d518bd048e09182af82fe04141a582ad18be0d0c13282c911b62f5a082c2af06060414171c2d10525041617185c102fe04140858bd885c70abc0bf810502160d2c6c142af855e041415484150bd50abe154817f020a042c20a834b04a22f64191813e82170a042d382610592042c14941c9861a1252085c415068617b2082c17f046e0c0c082810b0392170401f8bdf05261494230811f1aa2137a0e4c17f046e0c0c082810b007e072422685c117be0aa418e832106460a3c233811f01ae03740cb812984ce092a085c34b068e0d246388985130e050c6c141058a4604142e0803f060605fc14982c904c2099c5ef84870a4a179c21441058a4600fc181823702fe0724082810b089a0b8c09482af076a105c4d342af85c6113415582af063a0c84193828f08c6119c2b4811f01b605ec26e84fb09ee264c19a43b584a60ed464884fd1191072607e80ff023e06c406d817b09be1504230845d03920a5a291c34304ca0b24149803f0686098c133826505920c0c0bf8523089a0a5c231838f09a210945ef45238686098c1338265059203f414b811f071e035c5ef845381ba065a1dacc91133226740a14303807e05fc13682770a460ed401f817f04da09dc6b984530605148e1388c7288a70c74002832d14b50ed601f817f04da09dc20a834b17b203461c78295071e0aa406843038882178416bc005152909c60028a9284bf11042f041c986f60df42958452832f121c2144185893a1f820bfcd3b007d04fe1c7831e81a30944020c323063d00fe12f8041007e04fc28780d1032e049c13885c1052a0a4c07e810106f6041408581b1076a15bc22d84df030606140bf81c91ad224fc6d942718686173c2e1425f807e010409f82ad0493000c544419798ce0ab4138829482fb099c11c413f807e042407e80ff036204fc14a845706f614ac1be85410c0e00fc09f829302120b2407e8127008203441a1834b0ba20994683413f821200fc07e812706c6010406882ad158100fe020803f187a0ab40be403f80820344084803f01fa16e4156813f195e0b441a585c10fc504fe156813f0b822faa09fc2e306860d1c4d48264807f042401f89bd196a106c15688c301fa07cc06280c1047611540eb8197027e0c0c6b141238686173a020c0d100820924091825f0a460b5c2e1c29305a2360a291c25f0a4514962438465052a0404228854106f606c4295837c8a470d2c4df44ff84fa098212fc25f024e)))) (q (q (ReplayFast.packedGroup 6 0x15c414982c905a228dc6b0847b0882290a12dc26f03a210141fd82c30802106c143825b0a9a17c62b985710f9e0dec07f81b110e20df43b0454d8aee15cc2a6425b8462089c12d81150f551536226844f10dd096e2bb857310b6112c42f41e58aea15cc0e8826f03ca096c26183230a9a23ac0c68d9f13fa002c4dc454d83a209bc0f2825b0aea15cc2618323021226244d0899108a70d2c18e444785a226221d0c44d1155096e2bb85730ae210041fa8227043e103c24d849d06b6073412d847b08fa0b2408f8293052e0404226844f10e21d4c45a425b87f60fd41cd841b080a0bcc460825b090e0b444be88390ea5096e1fa840106b6096a0f2c1d10aee15c4202840107f60fd4113821f03ca103c24d849d06b60e6c0e680fd023e11f417983a104b71dcc4218a3c83cb15d42b984c3064609bc0e885770ae2079450f80fd01fe354408f81b106f612041be82c91416096c3bf875283cb074420283f505e60e8451080ff036215d42b984c3064615c4208844703ca0c7a1d0c41b080a100407e811f0ce509be0e889f90742286413782c908a6153450a85770ae2120400589b3001204cc487454d83a215d42b9848700d2109426984f7142e13140b0815b139d114e2bb8571081e11ec50a8487084a01a427b8543142e127450d43a184de0b244fc81d10aee15c41fd83f5044e087c1d0840f093e11ec50d81cd073628542298650874315d42b884ed001606344d9426f93f2074420d85770aea15cc2b8840508020fd413782f3142a121c03488611132226c143854d0742103c2f88a1909d60d0c12d4639823e049c3cf45f189a2096a1d0c4110bc20e822a6ca151436111c2a1852d0822286424d8a1684df27e4486826f1436002c4d9813301b605ec3ff426f888236bc4c941d18aee15c420283f501920744137844108fa11ec08f82c905ea36bc2a6881484df0324020840507ea0bcc2f881d104de1fd408f85770aea15cc24388c50a4a113c07e45f1819223bc500426f93f209bc47341d18f2a032613381d1019217c44548a1a8be30aa4126876089bb098c1a1835909ba291a064c267019215dc2b8844108fa098c1a18d330592047c2a68205141d032606487dd0082099c13082c90c72099c3a682610592035c2f88a5713d91d36118821f026e1d3430782930be20aa41268db08193010413380c8826b04243ea40c9890e183c0648d8b084e047c06e80d7024e04d44e047dd84ce010450a860f090e362c213811f024e03743cfc0d713650326243860f04c6362c2138343023e037426e80d7019200fc4d9474f888210423a6c5770aea15cc3fe87f9089222a231cc11f0a9b15cc2b88101131a0a5a102c5730ae204044c6832083cb0dec1be4135893e366a020c20504ce09840e8841d0082106c118822d01e2108c2bb8227022a1d34059820504ce087c09a813702121d3a09ac5770ae208c410f82f1088204d423e40b3846208b4113821f0212268a020c205083a01a402083cb06d2108c0e88267083615dc2b3840507ea08c4116822704c203dc08a8cc701ae1d341d581e5116e09cc31c801901660c140a2856507de15fc302858b0c3214e402984f7006a153422c82f68743127c1d042738212043447d42058f2a15c4139849f0aea0814276479583a2282c13788f684e7107403481d104ce106c1398795148e093c2688323063a28aa139c2730f3e00fc4fc479f84e609bc01f88e684e7357c50242058ae615c41fd83f5044e0e74102837c808310743cf826700820aa4227824d04e61f3e15680fd052e35443d889ec8ec3286c15689f680830a54133840507f61d8402082c28ec3108c20e841b0aee36943b643a18ec228620e8c7dd0f9e01a4288850f07f60fd4113821f0742074445547dd8f9e1e7e133879f0f111f3e691841d08961f74288850f0aea0fec1fa8231044e04541cd87ce8fbb15d42b88231044e04543ee4d618aee15c41498295059221c440e8480943f287c6a8c5770ae203f43f782969a47106c6d28cc68083283c020824e84e7279c13988e69a0f070c0804cc98ae615c44654cc784ce15d42b98789084210743c348ef84de23ba65fc16b018522fe083869e8eff367c515477d81ce239a3b0c4f7142d19463b0865110e21dfa3b0c5770aea15cc3be88710a22214442a841f0ec11df62b988ab117e107c3be85130ebd22fe2ba8573117e144c4244cbd844e087c0e64cbb8462087c06c8136994f0bb4004891298e715dc2b88231043e04dc09a82ed08f508ce113821f039608ca26cc4f709b131c66b888f6988b15dc2b882e708f52fde25480c4958f10041fd833a957704043d8829680eb01d40264a9f90e20402549c6050ac929d62f7859a94af17346d247ff92de273a3fac7ff0aee15d42b887f48ff7116c3fd4a1f90e203fa4e2c9c5148e060c4ef496593b607044b249ff86b209924e5c35904c526d620089b4937b28a42a18a2a936b0a2c13049a9946a150c51849a786b213c24cec07500951e362bb85710f19266620284010511264e00589b28bd3041c2f4498f851209324c6c37b03620df2339c2890ce51ffe3d885770aea15c43fc845b0ffd261e50989f904d2279a3caca0b13ee09a451a478d8fda1e343ca47f1846208b4113821f132a35d413489888fdb1ec42bb85710f7a11743e046738aee15c433987b10fda) (q (ReplayFast.packedGroup 6 0x221c211823a8bb316dc4f3898b04b615d42b980c502c2131c19185d90479096e2db85cb081a102c2b9857104b614840d887530f62111c08480fa888f111c4c54753844e08c408a85b7080a0fd417985cb0aee15cc1fd87530f7e226c243844d10f60b0c20a87d88ea7089c11881150b6e10141fa82f30b960fec3a9844f0db20b0c12184150eae1f623a9c5710ae6102c206825b0a3e0dec1138231022a16dc20283f505e6172c2bb83fb0f7a121c22486d90586105440d425b844e08c408a85b7080a0fd417985730ae2087c12d898b143604243a987bf0f82144c0e687a08ea716dc12d898b0212286c1138231022a172c2bb840508021d4c2968a17082e104c1438dab130e121c3d747538aee15cc3ae425b8b961d4c3d882d104b51d7600b845b0fad1d4e1138231022a16dc20283f505e6172c1fd87530fda157c059844f0a5a1b641618243048e1d5c38a4753817a172a339c5710ae61034205851f06f6116c14845fd8aee15d444384a310f9172e4cb81090b96265c2fe8a3d145a16dc1fd83f50eba0e6c32845fd8ae2103420585730a4206c446145cb882a27b42bb8575087e099c2db81f9142916de2e585b68843108406045b78ea61ddc2db840b188a15dc2ba85730ee61f6c3ea84490f6e17f420b8247132e28dc5fb87c48bfb16dc2058753188a19cc3b489ed0bfa24da3b9c67308161d4c62285b70ed21e3c516841508261dca3c7c67308161d4c62285b70ed21ddc3c78417146e0c742b9822d044e128c25381710f391e3e339840b0ea631142db89ed0f1e0cac49b478f88161d4c62285b70eee265c3c7842301811e3e2058753188a16dc11e89ec8eef16dc2058c451a591dce4f685df146d1da62db840b0ea63114696840b0ea631142db8343081a15c42ba84eb147209942b9876909a21f7c35782990a3e1f4c07f887114791da62058753188a08c410f83430b6e15d413282e90276245413182670f221ddc06b80dd085e10ac51647538b6e102c2bb85710ea6280423e811f04b51d4e33985b7081a102c2bb85750ae21da423e875309d608cc1a189d710ca28f23a9c5b7081615dc2b8876908fa1d4c339840107ea0d6c3b98d2d0f8e11243d9878f082a104c4f6882d146d1e3e2ba87c90aee1f1c5168863083a1eb23b4c673081a102c639878f11421da41a587948ed31d4c450844b0aee0fd4200840d081631cc3c7835b089e220403481090ae615c43b4847b05da0a6428f88ad0012144448e47698b6e265a3a9c5b7081615dc2b887530f3e1da423e479f8ae6089c10f879f0466275c0e68a3d03861e9a3cfc57308020fd41ad87730f951da645087538ea616dc20585770ae21f6420a84130ed21e7a3c7c5750ae220ba3b4c40b023e0fec200833b0ce616dc20685770ae615c4118822d044e087c0848997133e35d423d8329114e113443f82990a3e228c54f80b28ea7103420585770ae20fec113878f0f5611f463982730ea60afc04c80308ea7106c2028401050e1d4c08487f08ea7005c2ba85730ae221cc20f876901a613b43a9881e8f5716dc696478f8b6e102c2bb85710f1e1e7e23e8d2c8f1f106c206840b18e61e3c06989990f111e3e2b985750aee231400b857109da20a43a9c4d30f2919ce20585b7144231144fe85710aee329c23d45b78b6e208433945b788161e3c3a9848708a20aa42db82a506f61dfa2dbc753090e16dc03485430f2a19ca3c7c5b70ea6121c03485430ce61e3c3cac10913411e3e24380690a221dfa3a9c5b70ce61d4c209878f0a5a04244cf478f8b6e005c2a183fb0ea6104c2008415067619cc2bb85730f1e29044fa8329114e113411f478f8b6e19cc20685750ae213ac1a18865021225ea3b3c0170aee15cc3fd87f68ea71f64339c5b70ece1f7c33985b70ece01a424380170a5a1e3c20685710aea1d4c2758343082a104c4f885fd12711e3e50e841314491d9e2db87670a1e102c1fd83f50f2a2874243878f08a91e562db87670a1e102c1fd83f50826289429684570f1f0aa41cf82a48ecf1d4c3b385b70efe144422b477f881a15c42ba8d5709d51d9e20685710aea1d4c275834308160aa444f82a48ea716dc205875305520a9428783fb07ea0e7a3a9c5770aea17242a180170a5a19cc20a841313e2267c060888f047519ce03484870aea15cc339841713d62654062823f0e9b058419184c68ce701a400b8487118d17264aa8a3108ae104c2968a408b6f10342b885730816153428f82a5055202cc2db84150b9116de2b88573081a102c2a6851f054a0aa405985b7082617264aa8a348b6f27dc515882d14851536206840b0ae615c41fd83f5044e087c6a6839e8a4b02cc0e3810912890a2e15f82a284df0a2c131402b822a00aa12dc5b31311079629b833483a3106c202840104de096c0e885250b6e15342b8857708f61104240811f0b9200240f2891c8b9315c42bb847b0882120408f813303ca1e3a2dbc25b04de106c1648857080a10044c7452584b6106c20284010a4a1536154898e8a4b074413785770ae2149423d84411ac2282a292c5c904dd079654f829483a310141fa82f303ca096c13781d1083615dc2008289049a0aa42928673126114962bb85730ece280443788610a5a1ec42928d9283cb106c20284010512079412d826f0b6e15345014673890e0b44430454d8aee) (ReplayFast.packedGroup 6 0x15dc00a847b059221d44a28109143d03960cf8886802b039400a842f1b4903962db80e513160424654801481cb16dc20283fb01ca105420982c3021e089c11881150aea15cc51b899713da0ab408487b904ea1eda087c0e5044e08c408a84050b6e0fec20a82c30826005406e8279055a0a3c130810f1116267a087c2ad044e08c408a84050b6e0fec20a82c304b610142db83f505ee0fec20a82c30d5e089c118811504e6043c22e844b0f26010c017428f8d5e15dc2b9840507ea0bcc36c86d70566111a13cc0e5044e08c408a84050b6e0fec20a82c3045a087c6ba810904b608b41138231043e35d408485b70be1043e20285b707f610541618413045a089c0bc810e84eb128c11f425b8d5e15dc3da81f988b60a4a0cfc5750ae6223422587b6821f15dc2ba85731112221c252880a81cb369400ac28f0b9607e400b845d01ca02f41478015089a172c24385b71316284c2098a170d3e24b200ac5cb051e121c2db85770aea00545098415087e26ec4f340158b9607e400b828f08ba121c24580e504b616dc20685750ae615c42b3840507ea005413a887b0fe61dbc44682f704ba01140cf84eb11061cbc268835f079e02b410189a10a0617dc3018d7b12c2154408785c884eb16dc20283fb04860b0a00ac1f9002e172c147845d01ca16dc2bb85750ae610141fa843f002a22743c387fd10e60bdc02188250ca500562bb8575087e07e42e5828f090e16dc2b9840507f6005442f82c3048e105c38a88670b62129c40440158b960a3c24388d503f2005c22e848901ca096c12985b70ace0da400a84cd0ce628d4148854506fe169200ac573080a0fec1fa827504f208dc161887b0fe61dbc17b8043002a193a147c1f901ca096c12985b7081a15dc2ba85730ae210141fd88c511361e0c0cf82d5099e13ac12e843f10de1e241b48a130a0617fc26682ff11120b0c20b828e85ff0bfc156827485ab10142db85730aee07e4072889b0aea231400b825b0b960fec16a841708260b0c444882b09a222d42fe8d27055a1e244f542d58aee15cc147888905aa15cc2ba8577118a005c2db8419105610fc268825d11690b562b985770f0615d44628017082a0d94122825d114e22d416a84d11342039c4794365882a005c206840b0ae615c43c489a90a9a147a147c5b70aee15cc20283fb0586090c12384150f120b5445341f981ca096c2e585b7081a15dc2ba840507f60a3c16185210846106421f81f900d218e42a5888710f2097444084d1148214b41b28a468a9716dc41585430a961d8231cc5770aea15c420083fb09d6097419d889910f2224415684a313e107e613384050b6e0fec161840d0aea15c41188227089207e4275825d022a1b620fcc44b089210142db83fb05861abc3a881f9148627dc3a989a483f3103420585730ae207e2211c42301ca148422482928847108c29080e50a95108e03484130a4210142db83fb051e0b0c072825b0b9615dc2ba86391352108c3a8c5b70a86144441582908c7301a420984050b6e0fec161857707ea0e6c31c89eb146a0ab428888848c730fec2db83f5073610342b8857509d601a420282c30aee18e4288842393ee1d8421146398aee224c12e877a8a4314842fec4130b9616dc50980e50c72362a290c5b713160a3c4f385770aea1d5a147c5b70aee15d420a8417051e14844c58a13142e14b450d85fd143213dc3b487808bfb15c42b9840b081a147c1bd85b70aea13ac1a18321141d14861478069082e03942e585210bfa152c52145fd8a861444520877f144914862e580e5082a105c290852d0a9626940598c708a9715c42b9840d0816232a290ca2f0a5a28d41b2c5710ae6102c20685210362147c1bd8aba851f105c20a80e50b6e172c206840b0ae615c42438449142628bc2968a3503f3147c1bd829081cb096c2e582c903f20d94072875d04860982072c36503f2105c07282c904b6098412182450a9a103420585770ae615c411882270a3e152c147844f022a1f322a5c0690aee17f43a8888486cb07e42e580e50592096c2bb8573002e116c130824311120a3c2a688ba85ab15cc2ba8577118a28bc25385b1102107e60fc8405059226d412d42b382121ed20fcc4050b6e0fec16180e50b9615dc2ba841b082610fc13382b30eba0b3416a8231045a089c10f836503f235d21b2c4050b6e0fec1618577158e0d943b68775055a152a1b2c5770462089c1b2887d089e04543e143658aee15d42b383b10a960ab444385fd033e0d9446b88228bb336042c3454b93e217f425482b5889e0312159c5770ae6005c22d878311120ab44c188e501be34ec4d640e58b960b2412d85b70aee15cc469898b0bb2005c22d83d30f060984133876913ce03945098413142e0acc4538329141d0ace2db8d9513cd03962bb8573080a16dc1fd82c311120acc15a8575118a067c20d80e50832365425085730aea15dc46280170ace229c263836502c215fc1f786010a02152c062810f12c11da62db84150efa284a2ecc5b713160b2412d85cb0aee15d42ec8415082e284c50b848704c2091447380e710da1e022ecc5cb0b6e10141fd82c30bb21d7622d88948bb316dc4c589e70aee15d42ec8757942e106421f82670476113c3a9c0c5095208f22ecc5b713ce10141fd82c3059215dc2ba84131426176422784238eda))) (q (ReplayFast.packedGroup 6 0x9c014839102560064326831b0d850a6e3d8818981f6005c034844b01f903ee16a817d01f6126c06481890a5a276c28885130aea15c41908343104d062633680c90536151c2a28227043e03ec0e685770ae608c4428845d08b61f9c41d81370276031c01a80450e4e06342b9857510aa133c40c81950312029c2d185ae8537089c10f817d01f6073424d82d5019215d42b98a3713ae14b40e188550aea15c40af817b09e205741a184a7063903ee07d8a390536134c1a480c902be0bfa14dc3490aea15cc113821f039a0a6c42a434981f61e2a14dc0fb05aa0324288829a81f703242a182ff038603ec08f81270b9e270207dc0c90a861e5406482ff038603ea17fc34913ad0b561cd80c902fa01042bb85730462089c10f8a2105aa126c51281cd13a614b40e1884510a20dec22e845b059620f43f38a1d02760ba417f89fc8737005c03480c90ae208c4113821f089607344e98365838604543d443498a86277216ac9bd14410a76087873e853728e410d89d684eb020c360425b8fce1fa428887e483a315c443885130fa505f600a841102fa010422180c903a214b451b89d70aea00542b984c502c20a7406441d182fa010422180c913ae070c113821f039a07442b98231022a1e9a0e8c1d1002a10420bec015082203240be887104b61444034844b008220c414d8231044e04543f680fa84b703240be887108b20104118821f04ea0b5409b825b05361e4c08180fa85ab09d4064817d10e215d42b8882f0192005c2a1879501f509d6064801702fa21c42bb8573044e087c22e81cd10a1096e2af876682fb03240be866d108905f606480150aea15cc2b8817d09d609d4262816104b6277414ec1c302b9096e2a18069002e20c42258041002a15c4118822708220a7408a87d282fb00542ba857304b609d426184c506460584064817d0692070c16a434988020fd44ee89c90b1a0d244ea417d819200542bb857505aa070c4ee858d0a8627543ef817d08710d262e6835a85ab032444b815d13b909d60648a411b2e225a12dc5750ae201cc27641d18082110c69640ef8082110c62240c986ca00542bb85750ae608c41168227043e032451a843b0872173406e826713ee08f419180ef1486131c0b080c3134503be2e689f7065228aa064c0c9008203bc2218a3d090e01a420780150aea15cc4ef81d1148e13dc2698a4302461312064c04101de110c51e848701910746077840f1b3503be118822d044e087c4ef80ef14560b5452181d113be056c0bd827483a3059c4d140ef93be01046228a3d090e01a452380ef03a213442698a2b0aea15cc18e874d02b507460208c45147a121c118821f084a099c13084dd05d205ec4e2813b01b503be5238227043e07340208c45147a121c2bb8575148613dc336884e8193109413382610c1e0ba46c5812b123902ce153826506f6355a020c34901de074420283fb00820b0c2e68a350552096c2bb8571016611ea020c1d1069203bc02087610b9a28d447b8231045a269407b839b1ae215dc2b9844680830d2407780c90082113424040c98692032422680ef0692099c240c23b13ed11ee22a8487147a03f43f78292889b0d2407781d10b9a15dc2b98231045a269407b839b0eda1dbc22580c080830d2407780150aee15d41338041087228d2072c5770aea0392223c44f089a1e0a21fc32d063d0d262b9857107f60fd4113821f0691108e1eb82031b1d0e861018552819303bc0e880150aee15d421c885d019228d21cdca3511ee039c4d2437f868625d21b4c6c70e5a020441a435f8cee1b9c04286e08693072c1ce837c8637025415c857d0b350b2e2438a2081df15d42bb8015059610ec11881d1045a03bc2e6831b1a76260a18dc2cb04b600542bb85751ace10e2148c34905210b5600a85750ae61d8a165c231045a03dc16a82cb06f6143c65e86508597143c1fd83f50736096c14a82cb0636096a1a4c2c91aae099218dc2f50f9e06c41d042cb8692005415482cb06360bd40e189d28637096c0e885d506350bd607f844f0a310b560e8801510ee0b24132834305aa0bd41af82a904a20c8c18d8a1c86bf0b541a4c29504b50bd616a825b1a7227aa16ac25b071a28720e8c2d5002a07443ac823105aa031c00a858885ab0d2420283f505aa0bd41798daf08820d7c1b2ca0b000a23da1afc40507ea0b5417982f51b5e11041138231022a0d7c65e88b1117219b43d1435f85aa0d2420283f505e60bd46d78441197a02cc09980db116215d42b88073031a22e429288430f2a2134268884885ab0b5400a81d111d90b5616a834991c626c216ac0150aee15d421d857105aa120469984410266034c48480b30212096c1a4813d13210d264c482d3120d0b561138231022a00542bb857508760b544b8844702120d243c642d5802a15dc2ba843b01ba0b54445899685ab0b5412d42ff802a15dc2ba843b01ba001444588e085ab089c11881150ae615c4149829706f60b540d8887106fa02cc3f680fc85ab040407f844f0abd09e621d80dd1115096e13c825b01ae0374445898a8567127c3a7428f8212242213cc9b30006239a13ac5750ae2269a087c84b01021b4a00ac5b7021e00542b8840b0aee11f412dc11f1a61067e40e847c821f102c2b88577002a11ec164840d08fa047c664810f016603f2087c5710816) (q (ReplayFast.packedGroup 6 0x87402883af099e14f41fe8225030202d405b841b014e07140db81bf0866061c36880810e79061e12d84cf017602ac05b856d03420db428185f70bfe180c2d685ef12c2113c104846701020f541e886270d921b340c3814108f213a4350446788b202ec05a862f0622050439d84710de5113e22c80bb016a111c040862f06220bf439d846f0e61111e22c80bb016e189c18882fd0d9e11bc364443387fa08942878181016a02dc14e85310da50a7604083b90e7d096e05a80b701721984040865a841315b40d0836d0bb2140a053c459017602d405580b701721c84325884b0d7619bc424856b077206841b685030bfe18042f78311108e11bc41b83d505fa15fa028c3fd044a143c0c080bb016a02ac05b8407045e02e42cc8569053a111c390864b10961aec33783d70772029c22781450296051c0a087d1108e1d7c12d8153093210cc21a8473109220cc41b836d00260c1401d85a5041215f40478050889f02dc35d83fd044a143c0c0884b0772079c05a872107ae080c05c866f0176192c2b480ab080e08bc22789610c36180c2aa84cf08ce211c24c841b08da21242188833060a0dac19a446d87fa08942878181109602e4337836d0a5a1412233c0ab12c217d405c866f0176192c201822b060e0c4419a841b06da142c424444f816a1c841eb8203017219bc05d864b0ad2100c11580ab033a064c0d081990ebe205c424880501a6211c183844f0a1606a426784e5107e1554420835d0bb9113e20d8437092220cc2f9836b0afd034e203822f08661262053c3fd044a143c0c080b5016e166414e84470d76212c0f3872107ae080c05d864b0ad2101c1178459092a211c22e814b060e096c05c866f0176192c05a8721015608bc10e8137027600d4053881701a61d7c008819d00ab01542be8560814f064c4f080a6889b0d640c68076853b02d405b85170a260a72223c0b5016e144413ac2750e4d0ac64a982b111f101a615f828b054a0a6c034824c885f0d2c4ba402b845e089405b80bb0055109e6ce8264881310245c3832b18d11026194832d16f509be1f6826e880b04ac2334401875e0c9c2ad41a9835212ec28643fb866e0ce402043f5831a089a1f6c263061609921edc32b04790e6e15f82a083d311140f4437986560c7a1b2c443054d0d2605d80b500910cee05d80b505d2012218ac16502b9029605285a10b2d046e2c7885280cb079c29c400f80ca003c11e4117822e088c08d431182960c1c248406b83420db403d806b00a90c3601c81ff014d068e0d1814d1a510bfe0d0850085ab0e4418f42cb86e60dbc131429b85d20a8a14cc44305da0a8a13cc30d092509ce1be8529093a14fa12ac26104ca00561ec801484672a4c29c4231871a0c7a116c315092d089e09980da84430f04020421f87c214f210bc26b0475084e1f08212840b10dc07b41ed84d208f200ac3710029075615e827f0081074e12e84ea83a300140058aa0839b0c54249419f8aae13aa0cdc445054906261f483eb07da144c0fb85f882fb06b42df417783361294280417587be081c27483ae82e310bc208415188da125209ac499092a03ee0c080ef888203960c2853e817f0de428640b3896607b420884410301026e018802d02a2016a00ac015062101a600a83da80830054204402783a6085c0ea401782ee08840ba40158aea15dc00a8017004e127404d899f021201040598a2e8083005c013849d01f6026c51b8041088a255415482a501de010400b84450466009c24e80fb013628dc243806913b629041bd832112ca1de204dc0fb002e009c24e80410aee15d42b9840107f608c41168227022a05c40c4809b09ee02fc4cb84870faa203c4628273089e12a407288a5057e0cea05fc0bf0312026c27b822d002e009c24e822702e208c408a85750212059c3cd40bf8312026c27b82270462045407d85770aea275c4bd84870269026e00a85770aea026c4bd827913a902ce654843a813700542bb8575013610ec06e80c90166057c0e08944816715d42bb801508760374064818902f6060c4b980b311c200144c4409b8082005c222823301f626540be87d91a8603240bd809b01ba32ec05f4189845a005c013849d044e05c411881150082111411980fb002a15dc2ba8a3913ba1e544d0876b02ce03743cc843b090e28c20bec9d502be07044ae40b381f603bc0208017088a08c410f80db02760ba405940fb802e34f402082ed02fa03ec485417d8082005c2228c4501f600244e640fb8082005c2b884450aee11f408f80ef0466040462281c1040a25a41a5895081df005c02084450aee15c44e980ef08fa047c08081c112b103be0208017088a03bc4fe83f5080208cc1ad8027093a289451480fb143a13dc2bb8575045a087c51082cb084e109445980dd04ce095426b8d8b0bc6063a077c041002e1114013849d144a08cc51480fb143a13dc0778a210596109413382610c1e0ba46c5812b122503ee2ba8577002a10ec06e8017004e127451289d313220326084876a804f010400b84451a9d005e336817d081e15dc2b8819f019215c41188227043e03ec0348017039a009c4eb844b06c9009e07d801700d2032402085710462089c14d88310896009c08a87c105320742013c0c905aa03ec00b8069031214c4299844b1062089c10f81cd0ae208c43d4851b0232) (ReplayFast.packedGroup 6 0x5e20a9c0b5016e08941178019003604741af411b833a051c008821502360c040ec4055817602d431780ab080e08bc24a846f02a21cc402586f305fa1e140f988cd00a9049612d819d017602d4040862f028e00440ed80ab080e08bc2b481f70236258410a808f0c360c0402b83e7060e154c39d8459092901f605a80a7010202ec317825b00a202ac05b822507fa054c03e820d032606840cc870f0e7a1c14069873b060e06ec2cc8125099e139439c83cf0aa218642bf829d06d312e429f4125816a02dc04081bb0b3202ec317830703b6100c11580ab0c92142c092829d0e7e0df420d84a1148a14e4304860b0bde15fc2a483108377100c1fb822b043a138c2858401024901f60dd807c831f08ac10e818e82a3101c1178471092901f6053808102a602ec05a862f00a202ac05b8225080e0ff4117807d0282052c379873b02a21254109845908e611c439587310b3209cc18283d30302154c14e85dc828b14e439f407d814e020405a807d0e0a096c05d862f0156054c0ed88530b1e085418082110e56084c39d822507fa0da429f84c107061cda03ec0ab014e02040a981db10a6163c12d805f028a01f21c1c061001a01f21b4c0a7010202d405b8225045e1cfc1b2c44b022a0d7a109c407045e10d424c421180260c14102c07d03b3023c02b4153816a15bc2b6873b01a61cf20a2c0a7016a020412d80bb001a18ba053c25b045602ec05a80ab016e08941fe822f0d16189c0fa80a70da614fc0a284b9096e1aac36581d70332018c1b388cf02361a5c06986cf0296214c2c7807d00260814362411b8022051c08d807c828b0ff411280b7014e1b4c0c0853f093a02d434581f504b6101c11786d103420db40a284990d9e054c28e81d903ae1aac25f841083b302dc05d862702960db40d0856d094202ac4b08db3042a180c2d083010a0a0bfc20e86c503b202dc05a868b0806101c1ea83d10d921b3412e828883b3087426780b70176189c05a868b061a1a9407e8213021a1b2401d82b882a702dc05d8627045e101c05386d304b61b440d0836d028a1264367814b0ada0ff4112853f094202d434581f500a202ac2cc83d7036a258430d86030aa6121c2824145816e1b442b683fd044a060429f84a1016a1a2c0fa80bb0c4e02ac203822f08360c9c28284950c061b3c0a5896103b2045434e412f87ee087428e88130801029e05a80b70d1607d405d862704b6101c29581dd014e1b440d0836d04220df41b2841b025e05140a0814b0d3a1a94367847102a504be295837d06da06842b580b70176189c05a868b07ee02ac10e89611b66180c2e985f51266140c267855b08b2111c6b186cf08de11c436486a507aa00ec16e800b025d0d9629581a106da08441be856b016e02ec31383f70156101c117821d09321b3c0a5830712c2085430183010b260d942818d63099e11642ad43658a560df405b822f080e1264367841d0d8a183430180bb0c4e0c1c1b681a10ad602d43458051015611241b483650a720fbc25184a501420ae46a3807886cb0db420183f7016e101c1fe821d0a6a0ec417f86cb099e09042ad82c3050e0b9c1b242118ad602dc05d8627016a1a2c02883f70156101c117821d04220ebc2cc83d70706106c24c86cf0296121c2144383816a02dc34583d70ad602ec31380ab07061b3c0a5830712c20cd430185350a090e0e05a80b70d160f5c2b580bb0c4e02ac203822f092a11642a986150c32186c6c089610a0a050429a86a50afe11cc17e86c8842315ac05b80bb0c4e014405a80ab080e133c108841b0a0617dc3018d7b12c205140a0814b0d3a1a94367815308e211642a785988423133c028856b016e02ec31380ab080e08bc24c8a330d9e052c20f844b12c21a5c34e86030a0205dc25081a70d55029e0ee856b0a5602d405b868b03ea02ec313825b00a2100c11580ab080e08bc053837d0b32084424c850b0a1a28cc36784cf0942121c0a5854f0c26186c30289610a7206641d886ab09761b2a108c051016e02ec31388f50026004436284370d2d061e00888f4814f14ac20183f704560874053855b075e1424220849d0a4d029e05a80b9030d01461fb80b5043a02e42878051075e029c0c3c4e309c201da053c05107fa08942878181016a02dc0538187010e021428a8690830f143c1fb821d075e133c29e80bb016e113c0c383830422020c312830705fa1af423786b4870706dc1b681a107fa0894287818104ea15ac1c58383017602ac05b8407045e08242bf841b0c021264280852f066a10cc041862502961af2219c0bb016a18b40a58722830f0ff4112850f030209d40db83f7043a14f41d784cf0866061a227c0b5016e1c9404186be84eb02d405b8274886702ec05b8211010607fc31286a3060e11c435e4211817602d4316830705fa1c8c237871a836f02d405b80b90cb2020c32f4187841a08441c5838301560db42bf8601030d029e28783f7043a01441d784cf07fa08940c080bb016a02ac203822f0172029c24c8467036e1c84325884b0cde2124423856b03ce06841b6814b0866162c2ca8961013e06fe15c808f00f106de05d80b5015606dc0df825b01021cf439f862f089e1cea233c0bb015602dc05c86bb0da61b44313865b0d9e06dc0df844f8ad606841b6814b12c210ce30181878a5a1402053c50f07ee))))) (q (q (q (ReplayFast.packedGroup 6 0x194391849901a610c436d8717028e0674108406580aa02d405b803b0cfe0eb405d862d036e0144112840707fa052c03284a10a7e09d4224844b0e320d7c035871d00da1bf40cc8d8904220064338871680db08ac112817880d702d405b867f044a08bc030811d012d019605a80bb0c5a02dc33f822507fa0194393853f096e12e438e86fd03320e0a01dc055036e02ec05a80ab016e08941fe8083079a189401d85990ad201b435e830700d6060429f82730942111403c844f096e12e435b86a7074e0d9c0318565125617941c7833280f30ff4112806b030200ec1398445081614fc25080bb016e0154041862500da1af418380b50b3215a41e681b7080e06841b680a7016210743588079016e0154041806d0d7a0f3405a803b0b3215a405d8625060e06dc1b68051015615fc30c8771014502c60558a110a0a0e042ec40a789ea02ec05b86250d7a0c1c055840707fa106c21c85050c0215fc03cc3a9074e1acc69a86b680d701e405d80b700aa020c312806d0d7a0c1c0a580b5007616642b4806b079a06dc02880ab04ea0df41d58a3b090e28cc053844f03420db419a857f0a6e180428240a7817602dc31288f50026004435884370d2901e605d80b700aa020c312806d0d7a0c1c0a580b5007616642b4806b079a06dc0288403045602ac11283fd08b2154c30b86190bde124420d809f030209d41d5857f06da113c03c850c813f08941fe844104e501e625086130c0a186405580b7075614e42bf81e106ce1a9c25d86b680db02d405b803b0b3215a403580bb00aa020c31283cd036e0144203822f092a126422c841b0122154c13a837d0c2a186430d83ab1b0201b422780d3030e1a52036c0bb016e189405581a106da14142bf853705fa258435a814108e61a8a01dc06b017602dc02a80830c4a0f340288403045602d40558407045e00ec35e849509320544237846901221a8c35a804b00f209d40a0803905fa246c2b58557064e24642848917089e13e427d81e48077015405a80b90076027c036844e813f02ec05b80830c4a1a8c183856f079a06dc055836d013e158c2d0830c813f02dc11283fd07561b040588180807701ac02a808307ee02dc10e803b0ab614f4267809f089e029c1d586c10163147403c40a780aa06dc1b681a1017602dc0418625060e052c2b7806b079a02ac11283fd045e0cd42bf86010a02128429f81150d35027e05a80b900db06ec03e8076807702ec05b80830c4a0c1c2b783cd036e02ac22c847708f21ad401d807900da113c03e86b906c217ea036c36d00d901e605b822507fa0eac1d386c10d6e0ef429f406d817602dc3128307029615bc20180ab080e15fc2b185f31aba124416e841b083a094c14486b080d702ec05b8055010618940db80b5041e080c04f81ff03f6166435186ad02a206ec35e844f060e00340354055816a02dc02a872100f2211c036820303fe16640a887e480db02dc02a86bb016a1c84203822f00f2211c24a84990122043c0f383b908b202e4337806d10920db40d080a70176192c02880ab016216641eb85530c32186c2bf896105fa050441b84730fc902c6203822f092a02ec32580b50e4202ac0a8846f0fca20dc0a083d505fa0cd2051c3d7074102861678504812308941fe80fa80f302e402a866f00da21241b681a1014e02dc35d80bb0c9602d439080ab044a0ff4117814b060e028c08781810a7e024403c81e3022a1e8a048c0b90cde02ec32580b50e4202dc101809f03fe07ec2cc806b0fca205c097801103461d7a03cc0a1060e052c19a82150122164c03c40a182960282051c14b06da06840f380b10143028c05082150602164c0df40b183ce0ee4183814b06da068419a83ef013e162c15c808f016101b60538055017219bc05b86bb0176192c05a872100a2100c11580ab044a0ff40a2806d033a064c0cc875f102e201406981bb108e166418383d701ca14fc284817d021e133c41983b906d6108a072c0b90cde02dc35d80b50e4202ac25084bb097220fc08783b306ce08ca053c055016a1c8402880b7044a101c1fe822f0ade15a42b588d9108e1664087851d01ca1262036c05502a6051403680b90cde02dc35d80bb0c9602d43908051080608ac055822507fa08bc10a85bb0602164c08d8605106604943af8011096220fc053853f0a1a043c2188847060e112c02b87a3023b006408e412580aa054c0a2806d00a204920a9c0b50e4202dc10181fb0b3206ec40b4145816e015435d80b50e4208941fe81df03ce20141b4810e824b02e433780b70d7602ec32580b50e42100c05582150b76164c302811b106605f4053883f06ce018403c411b8b260c041b58210814f128425b810f077214e2036c0bb0c96051c0a5875f01a6211a02ac051017602d405580b704b6029c04081db0c5e01541f283eb07d20d9c1b0836b06da1cdc39c872b0e7a01b403e8599023604944b0814702961b74109873a824b100c05a819d03321b7438284bb02f9046e201822b016a186c3068551099e142425084b7028901f620183f704560874270850b08021422036c0b5016e07c40fb870f0376166202ac0b5014e020405d862f03b6096c028822b015602dc112807d0dba00440a3819d024a166402a873b0ade0c1c08d81f10e1e06ec39e841f02a601b402b805f0b0a1c146c085050942) (q (ReplayFast.packedGroup 6 0x158c29c849106da128420d850d0d1d015e00f8459007602dc02a8011010e02ec05a80850c3e004c34683070ade02ac11283fd00ca015c18885f30afe0eac1d386910d0e060429f851d0779015e02a8011010e0214032801f007602dc05d80b50c3e004c34683070ade0144201822b015608941fe841b00ae133c2ab81810d220eac0ee844b0aca161c1af86051b0214e4250850d0d1e107c0bb8675034e19ea02bc41b00ca02dc05d80b50c3e0c1c0a5856f01721954201822b0a161a3c0d0841d0d02015c05b80bb016a187c05c800d0ca9015e05b80bb016a187c05c86550156101c1fe807b0b22163c2be858700ae0ea41d380190d0619c4343401f803e02dc02a8011010e02d404283fd044a14fc34880130d1a08bc1b24065816e02d405c865506c20db4344807d0d1d007e01d80b700aa004404380bb016a021430f80130d1a0c1c0a5856f0172195402880ab0942007c34883ab03ba14e4305857f06ce0d841b686870d121a3c25d807d0cf616640cc8188803f00ec05b80550022021c05d80b5010a187c009868d060e052c2b780b90caa02ac11283fd0302127400f84b9098212fc3478687082206841b683a70a3a15fc2cc81f7036a085200fc3fd044a060401d80b700aa004404380bb016a021430f80130d1a052c2b780b90caa01440558407045e087433d81d7033201942cc827303ee111410a89610602186c2a9845d0cf204ec01a82b900320b1408c8683003e0d7a032c0b7016a19ec1fe82250302127405d861f060e02e432a83f7015608742ad851d099e10441de84b50d0e1a3c1d380630412121c49a403b80aa004404380b7016a021405c865507ee08941fe821d078e0f2c1c483870d12166401d855b0a7a13a42738a0d0cfa111420885270a7e12f425f86870cf6018c0ac8924807702dc02a8011010a021c05a822507fa00ec0ee81d70d2219ec29f8053897e02ca01dc01100aa021c04280b5016e0f2c2cc83c90d0a11e433c81f308b202e432a83c70d1201f434781a10176187c009868d060e052c02880ab1ac61074340825d016205d450380db0016270a009c0550022021404380b5016e101c117849500260f2c1e4859908de1a12009c0550022021c0428053007602d405b8407045e125424c80910d2207741d5856b083602ec30f80b90caa0144201822b015615fc2c3860b0b6a14e425080650d02004c13d823700d61a3c28488f50aae0df2035c4a1016a02dc20183fd09460d043434065894202d405b8407045e125424c80910d2208ac112806b0d1e12940bc867a80a702d405c80b70caa0dac1b6868100d61a3a01dc011016a01540438085016e101c11784950932024434881dd0ad6116405d861f0172195402880ab07ce0bf418286850d0201e4239806b0b3219e434781f702820684214401180aa014405d80b5015602dc112840707fa08bc0db803b0cfe18b40538065089e068400883e7060e0bf4391871b092a01e4239813508b216643788275040205040f38428802301540db8065089e0db40d080a7016a02dc01d867f075a02ec31680510156101c11780530b320f2c2bf83ef0c32162c2ca8097092a11642a9820f042202bc38b801104261b6a04bc055036e0194227836d015602d405b803b0cfe0eb405380530b320f2c075405380aa06dc032844f06da068405380b5016e00ec33f83ad017618b40558407045e02841f78053092a034a029c0a700aa06dc032844f06da02d405b803b0cfe0eb405580a107de16542c5857f0c02068405d862d080e08bc072871b01f612640a8841b01221bc42828275028200f4251821100a61c7404b871681f702d401d80a700aa06dc032844f06da02dc33f83ad01560284075c3ef034202ec069862c81cb029c02a81b700ca113c1b680b5016e00ec33f83ad015602841f781a1017618b403c80d388660034057c5950b160812050c05500ca113c05a80b7007619fc1d681b7044a0ff411783c707120e1c1e4871f0e3601e439180a1015e034c058818106ca09d2058c5570161034e05a825d05ce1c5c20e8a108163100c1fb835a815f0db405a80b70cfe0fdc11283fd043a156c29e84cf09ce28342228527082214fc25f84a1097a1bf417f871d00be3662050c03b016a01541e4871b00f210cc1e3871f036e0194227836d034202ec31680b70cfe0fdc112840707fa087420d80a10ab614f426784e70a06180408d871704ba1f8422280a3902614fc29340a1883600ec05a8055036e0194227836d034202dc33f83ad00a2024413a81e701421284252806d0df901e6203822f08de1252032c0a7016a00ec02a80b700f2028c03283c707961c7c03e8598814f02d401d8051016e089420383fd045e15bc2b4856b11b21c8c2cc8727093204bc29f40a3816a00ec05b867f00aa06dc201822b06ce0d841b5871d0e3e1c5c03e859900d610cc04b80a30a1614340d484e5096e1bf4386827503c2017c0cc81fd015d028e0358433016a1c8c03c80bb0c5a08bc10e841b086e1b6c008819d00ae161418081630be603ac24880c708b2117409b86f0812f02d405d862d016e19fc20383fd00320074338871880d7101c117806a80f302d405d862d080e08bc18383050e461c5c035c4310931019602a80b5016e00ec33f83ad017618b40db80ab080e08bc2bf856507de182c6b2858b0b2a) (ReplayFast.packedGroup 6 0x167c049805f00c218ec32085b902e500de05d822507fa06044b585150c89007e008804b003d00ce01b8902803f004400f890301fa02ec05a8046803f004c01c80fc803b104c28384388037104c283843a8027004400f803b007a006c009803300a214741fe82250a7e024402584030aae08ac285895b017602d4112822f022a18a4374841d0dc6015c47c801d0bc208ec4a6405187fa089429f895f090e04bc4ad4033802200f400d8013009600cc158806480670894117811507fa089429f851d017602dc20380530065012e08489408027007c00981db003600f401d801107ee0874025895f0ab6127c293844512a6014402a844900c5019605a8225080e0ff411782c502321b9202ac3f7017602d41128407045e1cfc31a86eb075a046400c831b006a0b6417b873480a3076c05d80b5045e087422580f9021a1cfc31a86f9075a0c6c01a813a8097007c00981db0036150401e803b016a00444688403045602ac05c84590aae11044b38527081a127428489630096256c27b848f091a1cf433283ad09b613640f88193078e0d8419a404b92c6076c24280bb016a02e420d843900da012c39e86650e1218cc1d6805f062229d4049404b817602d405c804b0e7e18d4333870b0622017c2f9859d03d5012e20180b507fa112425284a30dfe35bc3814013803600f401d8485016a0044201822b0096155c220896700a21c9c293844b081a1274370850912c61c9425284f700261bf2028c051007a012c220801b0aae02d405d862d0076007c0088403045608941fe853f0122256c2858725083a1c5c02b88f9003a015438c4057880602ec05b8407076e0a9c173828680ab101c1fe80190bc20b1a028c03d009602d4008822507fa254c028853f00ae015438c405788820ab42f0894c80ab110420383fd00a717841614051802202d44a9803d0096110400d8557007602ec3168307003e1c841d680b90cbe2344201822b0156089420383fd045e0874393852703ce112424e8719046a142416283850e4a00641b68d7e8097007c05a8721075a02ec316801b007a00ec00883f7080e0ff410e895f0ab6121c4ad804b088a14744a9872703ce112438c8293058a0b6400c831a8097127c11283fd0145006e01e803b002202d411283fd013e09cc1be895f088a006c394845d00a61bc200dc0b5002200ec01e809f044a0ff41398445003e02ec117821d03b601441d6804b0c6e015409d80350636006400d81190dd9015605a8225045e1bec07c81150dd9012e4a9804b12bd014e117821d02760d24117895f090e256c1fe82250a7e102c24283f7016a101c1798053050210e425c891f128204544a4816502121b7a029c953129a0ab40fc405192be254c05a87410097117422d80bc807b02d4008896b007a00ec2258225045e012c28a81150dcd012e05a803d0076112c112822f022a1b8201ec0b5002225ac1fe8225030200ec00f88d10e7e1c9c1d6851703b61d2c01e81bd016a02ec31a814b015608542ce80950036007422b403d817202d4333819303421c4c0dd87488077004405a80bb044a101c1fe822f007606044b5803d092a012c39f87270c6a145c3a5815108de015c02886f8809708bc20380b507fa089401d8181002225ac01e8499092a0fdc10e852d12c6014c390851100961ca2029c3f7016a087428a85130e82012e1d78469102500f6391873b0a2a1d1201dc03d0076007c00880b5044a0ff405c804b00aa015c331874500a614fa02bc0b5080e08bc24c846f01221cd202ac4410aae02d4201822b044a14ac293849d0a12258c02a846f0e6612940b98700809700f401d8011127e257a01ec03b002208941fe8273088a254c05d80b705260aa401682b08077007c00880b5080e08bc10e82c9007600f404f849512be1d1c23086f5069204ea01ec2c9017602d4203822f00ae125424c81510096240c0328635007a1be2032c22507fa03ba02bc2c9017602d431880570dea0146025805080af0ff411280b50e8a14fc05c86630a82047c232895f00a7014c383805f123d00ee164801107ee0874295837d0076257c2ad849f0a4e111402b8952807714ac1be82c9002202d4201822b0176155c22089670a4e12744a485090076240c02581510266251c0c781830e2100ee0088963045602d4112803b00aa054437b84a502e61bba02ac22b016a08943a184a502e61c1a01dc22b017602d4112803d0c6612940b9862a803f004405a80b70176101c117867f0d16187c00f868d092a126404886910a2a25ac1be815108de015200fc0b5016e1a2c33f801107ee087400f895f00761a4428a844912d60df42ad849f0a4e11144a9806385260b2402bc2d90692240a023c11f008d00ee05a80b70022007c4af848712b608941fe81810a7e04bc349827308ba116c22280bd12a5007e05b80b50022007c01d869080ab19e4025868500a300f4481403b87fa08940c084410a7e02dc05a80b90caa014c1de867b0d0e018c48f401f890a02d405b868b0cfe0044201822b0a561454225896b0cee0df42ab84410a4e259c206849d0a12258c34784a509ee19ec009c95b034e10ea008c403045602ec05a80ab016e08941fe80b900a201540088087010a195430f80130d1a15bc0a583070076007c22c80570b32027c0fb81810aa61a4430986171af60eac0ee86050bde))) (q (ReplayFast.packedGroup 6 0x104c06040cb804a00c456f812915f9030601280cb15be2bac0508afe8063030401880c502a2052c00b8159082a05520accc69081205a46a38bd682ab009408b841902a605a4014c32d081600a20a9c14517c500a60868029087d054620b810d01562f5a0a5cb5f028b07042e840c180620314060841b028a0adc11f40c1818a00c406081ed17062f7c047810d056e008a060c0c1028b08dc195840908262e0a018c0c5004a0514576841715e62b7400b832d02d200c20a2c02515ba04de195810390020c72049c3910125032e195832915c10316065800b020e03144c280ff01fa059406e81c1023e035c5b040cb804a03bc0168ada81830adc3f5403188160c7c18e837b054a091c1218257100d00a63cb837b048e0a92012c025082e10540184025818200a40128cd28063002401840c18052009460981c1001603fc08087e3196500c61298103006100a60148253001200c41548025019608fc10b832f14c900a6014802518c6104c0128c8704a6002409b803080530304012802919a6016e0168bb08053009402d8029026f0aa43f5410f82ca030a060c413004a30b40778cf2814f03bc5b2404389ea10aa012c253014e03040a28043081a102c08780250812313463482d502d2350421f8c6b024306c4031c37b024212ba012c10f018200940a2804301de102c66b8cd9065a05ac21f82d506f612bc66e82a700c61a7c22582c9127d043e0608043183204dc5fe40c188260094021825301822f5c6338c4d18ca002401882a912aa070408087e31a5630f2060c413004a010c129814b19ae33540048031005f0aa4017402580860c0c021825302960424004800b018200940878c9e829700b40a24147821215e20a2c253014e010c5bd8b6501de2e6a02dc00900b5050660e81c119b9029e15f8009014d04ee1cc82f8826f2f5c08ec1671b5904560aa81148087094c00480428157070407f4059831a0a3a021c0310086104c154823b04d609a408e4043808600c4154800500b201fc11f832b14d501fe194807e80b320b455a404380620aa40218413047609ac1348a908087001454a83290156296a018c025014e00c4014c413000a102c151800b154600a40218059022b035c06d818b01ed00c605380250062001420582a30052010c5668a8f022a2ac40b3815b02f6036c5658a651546038465f4115882a2af2018c2ab000a2b340188a64814f009420582a305da0b24152837b014e104c20b8115060604dc0028abf1582065c6c580dd01c2047c06b8a9c826f095c1904115814e00942058413054a0454002811d04d208f4195840b05460bb40148a690086065c06e80e101ae297208ec05f0656299a08ac37b000a0c7c059c32b14b5029e012840b05460bb408a82e1000a102c15182c9054a0dec20680b3063e0c8c19083430696047420a824b04ce0a241ba800b014e362c2438197023e118c06e854101ae13ac55440a7881a2b3c0538aa4823b0474530411588160a941bd8d5900be0cac0028a6a81672b4c0598a68804b016c5aa805b004a105c5a680571619026608a823a80af102c029c32b00a60de2012c05b0816015c5a682bf0049016e02d84170816009404c8b5100b6102c01282a90132104c3f58b5880b7015c2058025057e001452a4025854600a4187805b0136088c0124135831a036204cc2a9082e026409a8b228133104c3f58099047d04d65a0802d161500be0848954805b04244354029805e00b40f7802882530cac0f64125855204a208ec32b065a2b0a08dc16b1b59046607080e7154504562108454821f037459f4103857e1062059c32d016503ee194832b177903e6196813e81330cac5884029813200a407c40258132009407cc3bf054902960528b1e80f301e402082df054503d61728078810f0e3c2e08259052d015e02b808681e70704084875b121103be0e088c280f30aec03c40eb8382039636a815e81a707046a140b1855a0b8a053c18d09dd028e105853c80ff059c03f409782ce02c2043c0970146029c02f8086814f025c02f80a6817f07040ae40b18162030a059c277054902c606e85eb02b5025e5948097164e135458240af881a06342ab803d01b213b41a9842d035a1432055c40b00a610fa02bc0ab00ae2d72055c329065e2c3a053c4ab00fe059c5a240a58006293a051cb5d161e02860b5807e813f0a0c1a88262812f017c594409587760f0415240938a5a071428c4091800a2942046c255054d021e2558b56810b0b244ff407f847e0ad4257407d8386230a03dc4ad068605ec27a84ee80c710342058063054901e6160804080db0e7c008406b838a0572033c2e700cb098413282a3002a0a9a031c2c103d1017e205805480af0ca41958b1280ab0c7c029c23f06f60aa41524031865e05ac11f82a900ce1a7c04681030061014613e81d4803f0c2400f404b81ea08a4079403d893e35aa01dc49f033d00e60d780be806f0ddc03f401f87f20ffc185824d0496105c19f4019874a0fc41d14013831a036a008c011009608941178115006e006400f8011016e004c05d863d0c8618840fa83cd075a076c0528094806f007c00880bb044a101c1fe822f11f204640868037058a0ac431f4037816e004400f822f044a046447c810d017618f432180370a1e18840ed83ad00260f3405c861d04560a3422283950bb6) (q (ReplayFast.packedGroup 6 0x3642036c21d07fa08940e7806c819705a403540a783860392022c0450322032c0d081a901ea029c652800702a906a603382e7031227420d3c001156106866d380cb008a035467340f59a7603d20c8c0a71806032e07a802d0089029e06a804583422e840c885c7008a06845c68b9f01ea06840d38237014e032a0d3c4430197008c5d24045801e01142088191034208dc6d381a7014e2e8402a8ba50196126c24e8ba917560e440e38896808b06845d081910b8e069c222844303422e945d58391038e225c0228ba8834f06845cf41a385d209920d0c1a1032303d40d18da703222da20d1c0f51a762d820c8c1091aaa06420d0c0ef01e9028605084ea833f141c00e843d02ae0722027c391009d026e1e2809a833311046c6419196de247c03341898656109a0c0c4451ad905b6409846b08ea126c00e850703a503d60cc819f02da03d45af416d851a060207ac19916f206240cf825301ea2e2c1c88093038a0b540358da110d2086c28d8519064a06442a2853302da0d342de85aa81eb003c2228411093a2e1c194831d01ea0c7a0cfc19903122dfc1568291071e2d7a0ccc0d5031306645ee818918a506660cc819d800629ea0ccc0cf09bd062e26484c50a760cf20c0c92116fe019c5c2417d859210120b0cc8f032e34bc4b740c5800e2d6a022c045018905564e88cf5168e0ba4093826104ca21642bd837119f62bec03cc44500f103160be89fe806f00dc009804513fe0f8c0d540678886019a02fc52b02c2132a027c1c5112d003e0278021001e2df45ce80ef16cd013e010800f009e017c0168bfe80bf00840078bd9009f0084027800f19c20cac09f805f19bd015e0b48c74809f013c0778057018904ae0758c3e818b00840078c6e809f03bc007802118de1354636400f809e003c5b1804f001e2e840958ba308262e9c06580c500be2e7a095c04f001e2e8420589250b8e05545cf8067174a0664032404593fe00dc0228012823b0d644b6400f81aa003a011c1091aa9003e0c0804f023a008c197816b001e2ac208ec04f13a2102c095811d00c904ae027812a8303013c5bc80d5009e314a095cda719cd0476164814305ce2d1c0ba8cf4813304ac42c404f831606045af8099023a013a04cc18b03022d7c205823701320aa41568b690286029c1518b0316de06661648174831700b406a818a832710341ac84ee831f082c23c821e83172f740c0cda70302062c0a1840b046e029c0778b85038203ac0808d2b02562c7a0c5c0d5019e03bc0c4c0eb188505f60be8012819f07040af80cf020106060c08187838204040af811f02f6033c06d8b92830303540778c7a806f06341ac8037139505f60c6835913960b940d5803781b200dc03b412d825a362a0bccbd901d6313a0bbc10d15e905d60958d8a82c718440cb41559612050c5cf415186aa0bbc1324143881600a207ac34306f6098c1528267055208e203cc0f507320e5c03c411592da0bc40998227167e04544ce4129838234aa07ac2a701ea0a92091c17b024500a619d802881ab0cac06a83da80eb25b4099822705e201d2053c2e700ce0a8c1fe840700560b1a050c4ef040e087a04cc109013102361a7826280530a6c174808c80430284014802118a22f545bc8c53071e10fc62c841709aa3132050c0a1014e00a420b8ba1023633da053c0a1082e029c04380210052001455740a78052302408d8b62814300a401080a119a22ff40438cd28143029c0508129018a00a40a18ba0825300a43dd8c0281430084053802919ce2e7c19480a0814f029c15680290252171c3f5802282530ab40148c0908261fac60240a780520084676841319ce2e7c0948ce880530544053802900622e040bf8bdc82a3029c0108155082e05440438b7f02b305fc640415182aa029c010815117b505560aa80a7005200846304151814e05645af843f02a20e345f34159882e2f8a0aac087014e00a45eb415182d20cb4090c40d081610fc0908d40814f047401680a681fb0424060c92312f1029e053841701de2dc2053c029014d011e164804c805300a4134804701820f6c15540c18052011c010834716fd00a607e81c10182350401440c1808e03f4014802116fe03145c0402981fa011c01080c10b8e00a207ec047004203f40a8832f09562f6a0a8c0fd008e054413483db17b90546023815081fb011c0108b6b16d20d1c07e415182a22f7a07ec7bb01f905462098be281fb2e0c2098b86808f00b402380ef16d5011e016804680ff09642e04047804203f403f804681fb0d1c0778b68808f008402382ad052a0e3c02740c5865204fa060cc81082631f2027cb6d08262dc2023cbc708262f0a012c41717ad0086002802500422a3a018cc8b082e318a014cc8b0826321a012c021018a09b2011ccf7082633ca010c021006200942058aeb0052105c5bc8bd500463162014c031018200846264023821a10fc047837b054a0aa40114021818200c40128021082e045c023804f002e03f40b5802881fb041c005898501fa179c5c6404f82121a7c56f404782a2041c005898501fa03fc2f385c480432ff457c8b9b011e041c004800b1682327c484802101fa01bc027804682a32be420b8afe829703844c240c180620304209805f01970cac1948ba68183017c060803106562e8c5bc8107056e0262060c0310196) (ReplayFast.packedGroup 6 0x2e3c0c780eb16c906de007818f1a8a07045b241b5800e2c2a0c7c00f173505be00d8b8e81a7104c00780211a12034c607414f801e053c66a81c11829053e0078bb319aa05740b28c64826f334c6a08bb0802b09842058265054e0054151401d855a12ac11d832304ce0072073c16700bb039c0614049809a012409b816f00b904de09b814e831704441b1418182d2059464a417382122bc2051c109014505be189824c80af015c0b281671779015e02b8b7c816316a4650401d8162175c00e400d801a098a057c48708a100ce019825081030a0404040a9815e0aca03bc0a900ed05b60058a8482d7312455380e71999040e222828b019e356c185810282bf0b7c27f41578bce362a09bc30b062e0122040c41504c609840408415001904be15f82a480d3099427f8068801b0f740064123888a1782089c01f09fd041e0b485a682071114028824107320a9207ac4451b1903c60e182f4811f111404740bb82ae10d411640b98386342a05ac109016902de084810d15dd01a66ad8069073502d60868ae48147043456e408f872e0a92041cbc702ca33b200dc18d06b2099413180db01b2020c13784370036063c278408387e60dd400d84f108f2028a040c309050a093203ccc2f0386300a036c44500510036006810280d3003409b4065801a0192033c00d00f10186006806680a300341fd4041801a01a200ac00d002900ce006805080570034020401b893e13ba006c02b001a006c4e3800d009e274200dc00d11fa04340068977001a23f4112822f022600344a4822b016e0894492816f011e1a640b581bd13b10046083886a801b004400680210065004600d800d04a6100c1fb80b507fa02e41ad807702f6008419f8061059201b40278011147e27bc1a58981049d00461fe8403067e0fdc0af83c30362249c0088d7904a101b6112822b02e60ff4201833f144607244974061801a02d405d804901020034036801b01ea1114153837b00c10206004891080c30c8418f834b147e0cb449d4033830201b200dc1bd00da006c02980f48037100c0068021093a094c1fb822b016a02e400d835b0a1601dc091818a803700840c0400d880608ac1fe822f001a01b40198061036a27fc1ac81bb067a006c07880b10a0e04bc6c2401b8806101c117826f02da125400d4061836e00340de804f00c227cc4a68d531355018603681bb129a03cc4bf4033836e013c00681bd13c50036006892911ba0004480833b01e90036112822b02e60ff4201833f036e02ec05a800d129e258c0b4832d0c8e1c0c07a833b006500360db800d02d205944cd400d844a08ac0b983fd08060cfc05d80b701720204195832d13de23c40308657001a188a030c3f7017602d405b83fd01720184047865d11fe020c1db839d0cd5020605a80b70d521c0c040815c836f100c115822507fa27ec0db81b5144e0114036892f13d206fc511833f02e607260b48957016e089410e80b903960704334880300c21a9a0dfc5e1088a00fc50641bd80da06ee2f0844501e901b61fb806c836f23a400189b68303060407a41b5816a02e422640f587ee08941fe821d039603d20d5c5810a05053606c814d01b506960e381c317a9067e1c7838d184d061e0c3819f071e0e44689419f9a2e0e4c6864187983a304c1c68c10830b06145f38bdd071a2f6a0c2cd7707260e4463d413f97ca150c5f0403b80760acc01e81a5082a143209bc3bb06de0f640204103849e09341b78220819f0afc1264025804a2f8a058c413036902860018ac480ab05ec69b4053888a0612027c0a100a60154067804f065613542298c28809f003c02782b300a60154067813716d202c45b740cf808a014c5b3805509aa307a02ac0550143014c02281ab16cd014e02980a1008a033c195813f0206337a029c04f088a014c067c0cf014234ec5bc40cf8142067c0db80cf065604fc0c341b7809e111402980cf819e067e0508045173a0cac09f819f19bd06865a180011559067e02280a100aa2e720c3c00b1945033e0d080a181420cac08180cf01de02841958045027e31b2067c0a100ab0cac027844500a90286050804f019e11140438186819f02840cf80ef009e003c0678d8d170d067e077804f001e35b45c440cf8696177a050c045019e03ac5c8404f809e02840228c2701f7001454140a1808a013c0db8bff01f60cac00784d51802014c2078443063a0c7c1a1834b06f608fc11e8c0b0552099c13482a1180a02840cf84f50eca30220dbc1b7026e03ea0dbc04f008a01f45ec41af81b613b427783df014503ee07d804f0357001452c40fb808a013c5b3405f800a2a62027c05f009e03ec09b8baa81f703ac077805f009e002c625405f809e011467280ef18f1013e027805f07220de45bc8d3b07220de40d0405f81d603ec02f81c5072206ac007821b035e2e6207dc00b009d017e02783911ab20e440058379172d013e02281ab173a03ac0278045038e06ac07d8b9100be0114007849b0822110c2e38bb681f7011407d82d4835f126c0d7831e836b126c28384c280bf35145df404f835601145ce804503560e4400781c51776013c6ac831f177e2ef4191849b00bd06be191805f82ba017c28c41ab86560b520d4c391071e346a0d0c00b171906461ef81b2817f059405f41559662000454c40f5873a0042072c38d0baa)))) (q (q (ReplayFast.packedGroup 6 0x2bc0078415082e006c00a8c9118aa05a4643832d002e00945ef805700b6160c5fa84af08920914406401580ae006c03b8bd518a601ec00a803a80f7009400d8c56802b015c00a82c90286006c007807718a602bc20b8c59025e2c8203bc00f00ae02bc00d841700ee2f7403d8c8b022604a4621407b804a006c644407780ae0094057801b001e105c03b818102d2121c5f182af1902050c00a817d165901de057801b00f6015c012801b001e105c64a8be3055e01dc6408c49028600540478b2c80f705740d8832d128601ec25780630a5a327202bc0af0036003c20b802117b231d46378c4f01260cb402b812118f100960108025001e006c6378bd9015e105c63a8c4f019631e409581070786034c63b402580c2006c0128bd518a600ee1578c50804b02bc00d800f082e04b401d802517c62f745e9832d020e08c41e18be501a62f9a012c08d025a02bc00d800f082e10546458c43078605ec0c1802519190236157803b825a0184057801b001e105c5ed8c81188231ec0498107190a320c0468359007504b603080af0036003c20b812d02b22f6a096c01b025a2f740728be7007e00dc5f2412d855e0704057801b001e105c6a08c8a815f006c0108b8116be2df40578b8500c20abc5bf40af801e006c5c08b79082e2e1c0108b7d16be10545c180af055e2ddc5bf8143002a0b240968b04825f04dc0968c3a824b0004590407b881a05a419683c300f625d2069c17b01a5044e0b48076815f003c03b848702ae129c2548323084a0494057401b8226006c0108b9d0226003c010801b0212105c34f8ce2823b0afc14c4113823a044c00d8a72823b044c00d800f082a0c6460241138036003c20a8113023a050c5a4831914a5047600d800f082e047455a811b14bd047600d800f082a047418c8ba2823b042400d800f082e046c67685791a0600fc0018d01006e32aa089c11d0226006c00784170212046c2bc80071a0632ac01f80371a01044e08e828d0036044a08ec01b023a04240748ba500c22e7a08ec11b0036003c20b8ced00c204240748cfe82272e845b182af173d03e60008a9a811b09fc0464083810633ec1c98ce681070e3c1c88cf080ef056c0bd803181b6036408f80dd02c6362a00dc031003500e6070810e804b10341ac81510326047427980390aba01da00dc01b004a352c00d8083001e10540018a668107003c20a808300062b2a041c02512ea0d0c0418025001e1054010840b087e03e408788bf06f6037c0898d19025e2c02089c00f082a102c1318243054a2b22041c02502ce003c20b8415004230845b68c2d065a005c4ba834304c60914025875501be29f2012c00f082e105401280ef1865009600d80e10106043c01240838106003c20b80031599023e164812c810703840078417004205bc070808304c6099c0cb810f001e105c5e682af02e1020e00784170042053c0c18da1021e2f445de811306ae0d44015815b055e020c15e808e82e301845e3414f801e105c010814f02df043c5de414f801e105c1ac810f179d018e206840b00c60c7a02ec21901ed016e0e6827904c1006e00d803181fa03bc04b8025801e105c5b8401b801e105c0168b9702ce10545ca805d14b9003e00d818f02e200c40df800f000e2faa00dc031037e001c00d800f17d6003c00d8021195e016c65a806119620abc01240d386fe00f2012c01b006206fc00780d2803706ec0e58025029e03ac0078c1300b6003c00d8c1718360b9c608813d007e30720a7c2c9004b003c0a781d517fa09841328267003601cc0b78c1b01b2037408785c30049034e0038cb280b700c40df805b02e205d40c780d3006206fc00782c905b20054608418f80b6053e07581ba80b706ec0b7800f00b600b461e40d3801e00840dd80d3195e04a40ea40d3837603ac0ea405b8062001c0df40318062003c010805b18bd00c6018805b001e05bc0b881b701a603ac6098025026f0cb40ab40d3806201d402d800f18cd00c6018800f196600c40078beb0062003c0e78021055e32ba02dc1bb0062003c0e48beb017e05ba018c0d3001e334c01880d3001e016a018c14f01a6003c018800f1826070409b414f836a034e0e9818f03ae06ec069814e83af074c07081d6831f073c15781d3031e05bc00780e1021e2ff20ebc16f021e06da0c7c1d303ae063c0a78413001e30620ebc2af039d074e0e9800f17ad07560078021181d074e0e7800f00420abc62f41cf839e072c0a1800f1822074c68781d5025232c20eac1cb0286003c0758c1083a7072c0a1800f1822073c03a8cb11aa6047468841cf801e072c0a18cd08397003c0108c5f001e008460780ef037506fe010800f169a072c5a781bf1645072e010800f169a2c641578b50837f06ec0df81c981fa05ba0dfc00f02862cd40dd81bf01c2043c0b741bf801e053c2098b531a86070458c41bd821203a20ddc00f036e2d040008aaa82af0c741a1826304ca099c1648157032d06de0da800f0042333c0a18cd1001e0abc5fe41b5801e334a0b8c14f082605bc007817102f606d463483c3189906d60a7841302de003c0c780fd19b1063e08d816e82e31034205814f01b205c4147814f0826003c0108c5f18c6098c2048d9c82df003c0108bad031e2ed40b7800f16ca003c5d8800f00422eb41578baf028606d20c7c00f036e) (q (ReplayFast.packedGroup 6 0x21a2051c117016a2f7c0d284870f49008662e8c8f17ce024c00a81c1055e321401080250ba22bda049c01518de2f6463c8b7d0722024c1bc8c5e812700546278b7d18de2f64049801518f231b41188323019631d420b82510552160a049c01518f22f640468015189e2df463c8c6f17b2032c63a84170251023605b857880b30164042c00100062c7a02cc0591509018e0018c3e80bf08c402f800301662a2202fcb77065630f2025c125150d00f60008a8a80772a1c0018c3a804331e46478c6b1716007e174818880372a340018c40802b005402782aa802f03ac58a4015860609c400a801a8027126c01e8013031a04d4098804a802b005c00a801f007e02f408f800500262a5a00fc0051519005e00a82ab00be00140b68a8c802b09c400d8085002e00540298005014e2a6200ac017082e021400d8021011a02bc6ad80cf06460ce4133803b063e0dec1cd8015014e007a01dc161190d0086091805f0386174408a4017810a006c1298021088a005c04980a3036206e40e08bdd16be11140638169078625d4196842f00c60d142568d6d007605dc08c409382a62bca010c085024e00840498b8b02fe2f9a049c1c31a822e040498b5e8043326c645802117c604a66ad832305a9049e16b81270147350405180fe803f324c5988487003d049e0e1805e807b063401e4121800a0ed200fc2db0809005e15f801705160a9400f813a823310fc4aa837b0552066a08ac0051491044e061828d0191041e1c688968207059c56140c38206030c6a48c4281870a340614103851a03ee075801c808f040414b811f008d03660c8810704c901ae0b2806a80bb053406c805d027101260078048815b02b42fd40f780b62c7a078c5e915b101e6005807881db000c54640e7801e0142068c00f01a10146028831e81c7003c0cc40d380062aba066cce906322aba064c2af003902865dc80451761027e00580a0812b025404f40c381de0072060c34b0b8102a60058904813f000c531409582ca043c066815a801b003c0064085800a2a1a014c00b0051019e0018a868053019c222802900f3252c4df40679296000c02cc007149d005e145801f002d015e04f806680a30c8c076404b835e06b407b403d893600f2021c005149900f628381ae803b00f4021801d022a004c08f80370096014402b8059000a2a0c09e82d105a629fc1fa8a4c80b3341c613405780f20402028c04b006e300c6068bff027a05b41698c0707ea2c5a025c0370026047c02585b317b202f45f0404b84be02a201ec03d0206014401e801d022a012c02c816301fa2d9c0a88b748097044c01ec05900a2007408a803d01ca2dd407e8c0c807b010c0288019003a009c08a8be7030a29bc0d2804b00ae00f202cc051003a30bc0538c0280a300740958be5181604240608b728087010c5eb805100b20072021c04f008501460218051022a021404a8c39022a0e3414b82591b2102560a880fa810b045401f80d280a3010c08a8051181e02140cf8d38810b04ac6124051808604540948c1b007e039460e404b97ce04fc14b884d05920644132404397ba34ec00e403d80022c5200ec01d17a6008e5f4802d16c1007608c801d004604bc0894023833a008c0618115000602145414023803a008c01e811301c2002c5ff80c9184500f608c81408047030c011800f0565008e0618119003a008c09680e1024200f453f80e7186d00f629189ca80472f7c6198c0502ce056c0bd8359007a008a00ec19d022a007408c8043024e006402880e301c2009c0258143071a02543af40e3822a2f545f3818501e20a52028cbdf186a01f46024043803a030c0ce81190096105c24d8411022a014400c814f01c6038409b89ff06b2272c23a8267008613aa071c027003229bc5f3818501c606943af414f804e2f7c53e8c35180a037c1c681c30ebd014612f8023025a03841ac89cb07da099c021849b082e10446c285590a3a0144261412784be252c5ec8be1024e02f616880bc80472f7c0118c3082330074061811908fd0216042813c826f000c0ab8a828227044c5ec401d9192045400e81291b6e0d1c198401d8186067408a8129003a04da076cd3f04a1030e0ac80c317e603b45e940c382b22fe40a7811517e205bc5fd80c302a22fb20b7c03f17f105660ac812d000629cc52c81650b4d05b6168813c82c72ffc0028a72829f053c46f415980062a020abca7f14e6049c6834151869636420a7c14f022a0ab40948bed042e29c20a7c1151b4e11fa0a1c00b184d05060018a7c826f002c3dd8c22825f002c6108c231a962ffa096c00314dd04ae01f81148253369c08a4121800629ca08acbdb1a76045208cc281139504565f7800314f1044e0028a6e821b2c540008a6e820f0f840d94103984a034e0028a80812b002c04a40c389060b2409e40af882e0cdc6ad401585c2005204dc5431a21025604a81c1038e339204acbff0386309a047c10d02e5023620b810280f733742a18cd680ef05040e381c317f901a608c80c280b700045424057822a0a044d7402b812a0dcc0154041869621a201dc1950355009600782bf1ab6033c01282a1059609f417482e5013600aa012c00f00820a7c034401b800a05b200bc00f1ab6033c145809506e60056175802a801f003c20a801b00ae005400b8c7d02862cac0008a90802f) (ReplayFast.packedGroup 6 0x2a401480ef0012007c63c811d011900de00280b117da00740148bd900fa309a01ac0c3194900ce652804f193d00c649e8cc10062332c040804f196d00c6624816b111500ae0438021998600840158cb08043008406a8b92805700ac04080208057310466283191541006600c802b1672044c599402b805600c400c402b80562cd2018ca510012009456b8111010235c459e402b960e2cec04880d5166d009e0018c468027020402080270056043c009402b808229b4012818b15c5009e07080df15a100860e88cb88033024459b401789fa32ba000c0011545004e4a58066801b030c26f400580260012004c009000a0292004c00700b6001600281210019001600b800d001200145294017801a0024077804280130024006c0170096029c0068155002f005c01081a0802f008400c800d002e2d2c5a280e5168d005e0788025002d006601081a70042009c00c800101ca2aba00cc0610002042400c4027801a00840008ab88043029c010800d01d62c72010c00d00fa03f40008a6c801b34ec006804a803303a4559400d801a0064592802d16190066006803d001a03cc0008a76801b003400c808f019203ac5ed4019801a044c07e80eb16d10036022800d003203ac58c4019801a01840228035001e0034022802101ea018402b801902f6056c0008102804300040108053012e17a4525402180c200640bd8d37037a29fa00cc05d01b5005e5a3804f16810036007844502be0194172800d005600ca009c017006e008400c8013002e01b40228d15007e3432010cd3b0026005c03680750032008401f8003192d00860278c608033005c01b80170102004c010806d0032044c01f8cfd06322ada00cc0cd01d60062010c017002601b403180130042005e00b80470169005e0078013009e009c0268047002e333c0188cde802f003c159804d002e00ec0438b3f01ba038c0268ced197e2e7a00bc01718a1011e013804d01f500ee026801c806301441c78bfe804f34ec00f401981fa2da401f8b72802f00fc62d40138026006400b8027008a00c2013c04518c5006600980170036032c0478075003a006401d803701b2011c0518ce6802f004c05a80fb00260134059805900fa017a009c017002601d4037804f030e006403b8027006e013c06c884d00aa01cc089809b1a1d01ce03d8cda80df004c0d18343002e013c03b88c3009e02ea02acd130226337201ac00318cd005e009801b0192005c01a8013003601d401b80d9003200740138391013201ac04e4017802600dc01a8013003601d400b838d0032009c05e401798a2005c63f40358026006c01a40418006326201ac03502260abc606403599e203ac615401b834601c400d401380de013c01a80130082015468589e5199e02e4682838d003a34dc16a808b01120a5414b85c107a207ec1d982fb01590156027805500e6089c0bd807f19a2013c0c680c119b501fe0438da11a2501ce0278073015e335a039c04f010e01f46894055809e2ff4027805503860c545b24055809e3072009c06f00260104007801d0352014404940138026089c037801d0032009c02a808300fe071c073818d00e633bc1a5884080ff020c0738cf080ab01541134013802602140378041001e02dc0d4807d00a2337a009c085016e029c03f81c7072201bc5cf80c7087e004c67640b780de0072042c06f006a021468e8ce51412346c61381a9038234dc045808911b60c8418f83d103f60ecc16680ad86ba02b2042c06f0082021400e4041803e089c0bd80cf016e01bc00f801d00de089c0c680870081033e62e8d3717cd01be69d801f009b04cc11382ed00de0132051c0a319f1032e69080c319f502f600e81a50179031e677889719d502f605e80d9109a0abc641854318fd02f61578c8481772f5c4348c6a816f25bc6274041808231b2047c08f18a502d61368ce08167005463740af99ba05b466840a38726071c2a1887502020b2422f811f04c222f405d80d680bf017c617403b8076322204ec11317922f145e581c1115d02666758cef19e2150c0e3884c8127346c03e8cde80ff01fc43a4085810e33c407e8bca808332140208c8280bf03bc67d40599806051c67d404781fa03cc5b5403b99ea01f469240319a2e01f4669400388b2000a00dc2e9004a0122001c03b0096000c00b803b0186006c0008a5b09aa2a2200dcb0509aa2c8a001c03b00b2000c00f803b002e006c2f68a4e8037006c0008b2b007e00c40c68b2e8037042c06140178076000c00d801701d629ba00bc001002d006e00d802901ed00ee02f803b00be007c001806d003a023c00d838f0382022c04e838f008d017e00f800300be01b4031cc51007e028a02fc01f0006008603680fa803f00545458063002a05e2001c0030096000c0aa810d003e029c042401f8132293a001c0930042007c6298a8700be31440d280031876041c051c03718b5017e6298bd507220ba40d2889713fe316a00fc01f00be023e0618c7a80bf008400f808f0126028c02f801a8147061400c80270165007e010801f034a34ac0538c42803f024c0478021003e02bc0d1401f97ae007c5af408f8126028c0618c7b17ba009404780aa8147009c0108093014600640c280b301ca006a059c01d038a00dc06c884d0a860abc64140a385d2057c01284830926028c13280af8686))) (q (ReplayFast.packedGroup 4 0x204000800319e6030c0038d1f00362d62001c0090002000c007800d011d003e004800100c2006c062400d80120014034800d0022339a001c00100060384007819704ce00bc126401182ca2f02000c009000a0044010801b00020062008c009000a00d2004c013002a005c00280090022008400d80f9003100460048013000a005c0688be88013004c0028015002e0024012802101a2005400b8009004a0072004c0110026005c00a80050012009c4b682f100e20122008c013000a007c08480ab15ce00445b0401f8026005c00a8005004a044c01040138046005400f80170052006c0048061002600940408007005601ac588814b15a900ae0048b0300722c6a011c015003e005c00d80250102001c0048b4902962b6200fc0150192034c00f809501d9007e00e82af0029005e00b804f1296092200bc005009e30f40028033009e2e3c05f8bea802b007c002800b002a008c00f800b000a00ac00a801f0016013c0028017000a002c08480ef171a046c01880ff038e048c6564015803e002c0278005006e2f4c61d8009002a30f408e814515d100de00f800b000a0084002800b010e181a00fc04f007602a401d801f006e034404f403b800a02c401b81c1172205740b28c3e803f001405880370382007c4618c3e803f00dc00280b1009e) (q (ReplayFast.packedGroup 1 0x1c00580a0800f000c0048007008a0522003c02d0012137c00140059296318a001c005001200046598045020900060008009000a041403c80018012) (ReplayFast.packedGroup 0 0x480010006001400180010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23371 : (runProg 6 (evenMask 217) (s23371,get4 s23371 0) p23371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h82 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have u89 := (R u75 (R u73 (R u65 Z446 65) 73) 75)
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s23371 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5597,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1581 32),Z6588,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2482 112),(R (R Z7436 u77 77) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3863⟩,⟨⟨Z621,Z5803,Z621,Z621⟩,⟨Z1847,(R (R Z6791 u68 68) u77 77),Z1847,Z1847⟩,⟨(R Z2838 u115 115),(R Z7543 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5063⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z6102 u74 74),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u48 Z2044 48),Z7003,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3075,(R Z7730 u89 89),Z3075,Z3075⟩,Z5239⟩,⟨⟨Z1373,(R Z6363 u82 82),Z1373,Z1373⟩,⟨Z2304,(R (R (R Z7208 u74 74) u82 82) u105 105),Z2304,Z2304⟩,Z3339,Z5412⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5671,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1648 96),(R Z6640 u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2647,(R Z7455 u77 77),Z2647,Z2647⟩,Z4753⟩,⟨⟨Z739,Z5837,Z739,Z739⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6810 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2946,(R Z7579 u89 89),Z2946,Z2946⟩,Z5103⟩,⟨⟨(R u21 Z1151 21),(R (R Z6178 u74 74) u82 82),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7084 u82 82) u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3153,(R Z7802 u105 105),Z3153,Z3153⟩,Z5263⟩,⟨⟨(R u32 Z1432 32),(R Z6396 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2345 u77 77),(R (R (R Z7241 u74 74) u89 89) u105 105),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3460,Z5456⟩⟩,⟨⟨⟨Z320,Z5738,Z320,Z320⟩,⟨Z1749,Z6704,Z1749,Z1749⟩,⟨(R u113 Z2718 113),(R Z7493 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4806⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5867,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1959,(R Z6844 u68 68),Z1959,Z1959⟩,⟨Z2991,Z7602,Z2991,Z2991⟩,Z5146⟩,⟨⟨(R u32 Z1209 32),(R (R Z6294 u77 77) u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2188 u74 74),(R Z7118 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3211,Z5306⟩,⟨⟨(R u21 Z1483 21),Z6444,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2385 112),(R (R Z7265 u74 74) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3618,Z5487⟩⟩,⟨⟨⟨Z472,Z5764,Z472,Z472⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6754 u68 68) u74 74),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2807,(R Z7523 u82 82),Z2807,Z2807⟩,Z4932⟩,⟨⟨Z993,(R (R Z5976 u68 68) u82 82),Z993,Z993⟩,⟨Z2007,(R Z6914 u74 74),Z2007,Z2007⟩,⟨Z3031,(R (R Z7698 u89 89) u105 105),Z3031,Z3031⟩,Z5211⟩,⟨⟨Z1307,(R Z6336 u77 77),Z1307,Z1307⟩,⟨(R u48 Z2249 48),(R (R Z7189 u74 74) u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3260,Z5371⟩,⟨⟨(R u32 Z1532 32),Z6533,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2435 112),(R (R Z7407 u77 77) u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3760,Z5529⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5615,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1606 96),Z6599,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2487 112),(R (R Z7441 u77 77) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3877⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5812,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R Z1869 u68 68),(R (R Z6796 u68 68) u82 82),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u54 Z2843 54),(R (R Z7548 u82 82) u105 105),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z5067⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z6118,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u112 Z2058 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3101,Z7738,Z3101,Z3101⟩,Z5244⟩,⟨⟨(R Z1385 u11 11),(R Z6368 u82 82),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2310,(R (R Z7213 u74 74) u82 82),Z2310,Z2310⟩,Z3397,Z5416⟩⟩,⟨⟨⟨Z293,Z5703,Z293,Z293⟩,⟨(R u96 Z1652 96),(R Z6648 u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7466 u77 77),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4769⟩,⟨⟨(R Z774 u77 77),Z5849,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1924,(R Z6816 u68 68),Z1924,Z1924⟩,⟨Z2965,(R Z7584 u89 89),Z2965,Z2965⟩,Z5120⟩,⟨⟨(R u21 Z1163 21),(R Z6198 u74 74),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2144,(R (R Z7088 u82 82) u105 105),Z2144,Z2144⟩,Z3157,Z5267⟩,⟨⟨(R u96 Z1452 96),Z6409,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2350 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3564,Z5463⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5744,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1759 u97 97),(R (R Z6717 u68 68) u82 82),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u54 Z2748 54),(R Z7498 u82 82),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4848⟩,⟨⟨Z941,Z5871,Z941,Z941⟩,⟨Z1977,(R Z6857 u68 68),Z1977,Z1977⟩,⟨Z2996,(R Z7614 u105 105),Z2996,Z2996⟩,Z5167⟩,⟨⟨(R u32 Z1219 32),(R (R Z6306 u77 77) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2201,(R Z7122 u89 89),Z2201,Z2201⟩,Z3228,Z5310⟩,⟨⟨Z1489,(R Z6496 u89 89),Z1489,Z1489⟩,⟨(R u48 Z2403 48),(R Z7270 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3654,Z5496⟩⟩,⟨⟨⟨(R u75 (R u73 Z539 73) 75),Z5775,(R u75 (R u73 Z539 73) 75),(R u75 (R u73 Z539 73) 75)⟩,⟨Z1821,(R (R Z6760 u68 68) u74 74),Z1821,Z1821⟩,⟨Z2815,(R Z7528 u82 82),Z2815,Z2815⟩,Z4980⟩,⟨⟨Z1009,(R (R Z6002 u68 68) u105 105),Z1009,Z1009⟩,⟨Z2016,(R Z6946 u82 82),Z2016,Z2016⟩,⟨Z3044,(R Z7706 u89 89),Z3044,Z3044⟩,Z5219⟩,⟨⟨Z1317,(R Z6344 u77 77),Z1317,Z1317⟩,⟨(R u48 Z2259 48),(R (R Z7194 u74 74) u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5380⟩,⟨⟨(R u96 Z1549 96),(R Z6542 u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2461 48),(R (R Z7412 u77 77) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3764,Z5541⟩⟩⟩,⟨⟨⟨⟨Z158,Z5648,Z158,Z158⟩,⟨(R u32 Z1631 32),Z6606,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7445 u77 77),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3881⟩,⟨⟨Z678,Z5819,Z678,Z678⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z6800 u68 68) u82 82),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2865,(R Z7554 u82 82),Z2865,Z2865⟩,Z5071⟩,⟨⟨(R u54 Z1114 54),(R Z6142 u105 105),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u112 Z2067 112),(R Z7047 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,Z7746,Z3108,Z3108⟩,Z5254⟩,⟨⟨(R u32 Z1414 32),(R (R Z6376 u82 82) u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2314,(R Z7218 u74 74),Z2314,Z2314⟩,Z3436,Z5428⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5707,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1656 96),Z6668,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2671,(R Z7475 u77 77),Z2671,Z2671⟩,Z4780⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5856,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u54 Z1934 54),(R (R (R Z6832 u68 68) u89 89) u105 105),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2978,Z7589,Z2978,Z2978⟩,Z5138⟩,⟨⟨Z1180,(R (R Z6208 u74 74) u105 105),Z1180,Z1180⟩,⟨Z2158,(R Z7094 u82 82),Z2158,Z2158⟩,(R u54 Z3166 54),Z5287⟩,⟨⟨Z1466,Z6416,Z1466,Z1466⟩,⟨(R u48 Z2360 48),(R (R Z7250 u74 74) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3579,Z5473⟩⟩,⟨⟨⟨Z375,Z5748,Z375,Z375⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6735 u68 68),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R Z7514 u82 82) u89 89),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4900⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z5895 u77 77),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1989,(R Z6873 u68 68),Z1989,Z1989⟩,⟨Z3005,(R Z7689 u89 89),Z3005,Z3005⟩,Z5184⟩,⟨⟨(R u96 Z1241 96),(R Z6316 u77 77),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u75 Z2224 75),(R Z7130 u105 105),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3234,Z5336⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R Z6506 u89 89) u105 105),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2408 48),(R Z7291 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3684,Z5501⟩⟩,⟨⟨⟨(R u75 (R u73 Z551 73) 75),Z5785,(R u75 (R u73 Z551 73) 75),(R u75 (R u73 Z551 73) 75)⟩,⟨Z1830,(R (R Z6780 u68 68) u77 77),Z1830,Z1830⟩,⟨Z2822,(R Z7533 u82 82),Z2822,Z2822⟩,Z5053⟩,⟨⟨(R Z1037 u82 82),(R Z6018 u68 68),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2022,(R (R Z6952 u82 82) u105 105),Z2022,Z2022⟩,⟨(R Z3050 u115 115),(R Z7711 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5224⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z6351 u82 82),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z7199 u74 74) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5393⟩,⟨⟨(R u32 Z1573 32),Z6560,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2472 112),(R (R Z7416 u77 77) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3830,Z5550⟩⟩⟩,⟨⟨⟨⟨Z247,Z5661,Z247,Z247⟩,⟨(R u96 Z1644 96),Z6624,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7450 u77 77),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3885⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5832,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1899,(R (R Z6805 u68 68) u82 82),Z1899,Z1899⟩,⟨(R Z2892 u118 118),(R Z7563 u82 82),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5089⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6162,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2084,(R Z7072 u77 77),Z2084,Z2084⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7770,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5259⟩,⟨⟨(R u32 Z1425 32),(R Z6389 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2335,(R Z7225 u74 74),Z2335,Z2335⟩,Z3452,Z5439⟩⟩,⟨⟨⟨Z308,Z5728,Z308,Z308⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6696,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R Z2675 u115 115),(R Z7488 u77 77),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z4795⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5863,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1946,(R (R Z6838 u68 68) u89 89),Z1946,Z1946⟩,⟨Z2985,Z7597,Z2985,Z2985⟩,Z5142⟩,⟨⟨(R Z1197 u85 85),(R Z6224 u74 74),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2179,Z7099,Z2179,Z2179⟩,Z3181,Z5298⟩,⟨⟨(R u21 Z1477 21),(R Z6424 u105 105),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2364 48),(R (R Z7258 u74 74) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3614,Z5479⟩⟩,⟨⟨⟨Z382,Z5752,Z382,Z382⟩,⟨(R u3 Z1783 3),(R (R (R Z6749 u68 68) u74 74) u77 77),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2787,(R (R Z7519 u82 82) u89 89),Z2787,Z2787⟩,Z4910⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5951,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1993,(R Z6890 u89 89),Z1993,Z1993⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7694 u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5192⟩,⟨⟨Z1255,(R (R Z6324 u77 77) u105 105),Z1255,Z1255⟩,⟨(R u75 Z2235 75),(R Z7152 u105 105),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3249,Z5359⟩,⟨⟨(R u32 Z1521 32),(R Z6522 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2428 112),(R (R Z7402 u77 77) u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3722,Z5505⟩⟩,⟨⟨⟨(R Z588 u11 11),Z5792,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1843,(R (R Z6785 u68 68) u77 77),Z1843,Z1843⟩,⟨Z2833,(R Z7538 u82 82),Z2833,Z2833⟩,Z5059⟩,⟨⟨(R u21 Z1044 21),(R Z6042 u77 77),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2028,(R Z6982 u89 89),Z2028,Z2028⟩,⟨Z3055,(R (R Z7716 u89 89) u105 105),Z3055,Z3055⟩,Z5233⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R Z6359 u82 82) u89 89),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2287 112),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3331,Z5405⟩,⟨⟨(R u32 Z1577 32),Z6572,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2478 112),(R Z7421 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3859,Z5581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5601,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1582 32),Z6592,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2483 112),(R (R (R Z7437 u77 77) u89 89) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3864⟩,⟨⟨Z622,Z5805,Z622,Z622⟩,⟨Z1852,(R (R Z6792 u68 68) u77 77),Z1852,Z1852⟩,⟨(R Z2839 u115 115),(R Z7544 u82 82),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z5064⟩,⟨⟨Z1095,(R Z6110 u77 77),Z1095,Z1095⟩,⟨(R u48 Z2047 48),(R (R Z7038 u74 74) u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3077,(R Z7731 u89 89),Z3077,Z3077⟩,Z5240⟩,⟨⟨Z1375,(R Z6364 u82 82),Z1375,Z1375⟩,⟨Z2305,(R (R Z7209 u74 74) u82 82),Z2305,Z2305⟩,Z3393,Z5413⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5679,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1649 96),(R Z6642 u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2648,(R Z7458 u77 77),Z2648,Z2648⟩,Z4755⟩,⟨⟨Z740,Z5845,Z740,Z740⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6811 u68 68) u105 105),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2958,(R Z7580 u89 89),Z2958,Z2958⟩,Z5104⟩,⟨⟨(R u21 Z1152 21),(R Z6181 u74 74),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2136,(R Z7085 u82 82),Z2136,Z2136⟩,⟨Z3154,(R Z7819 u105 105),Z3154,Z3154⟩,Z5264⟩,⟨⟨(R u96 Z1444 96),(R Z6398 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7242 u74 74) u89 89),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3465,Z5459⟩⟩,⟨⟨⟨Z336,Z5741,Z336,Z336⟩,⟨Z1750,Z6708,Z1750,Z1750⟩,⟨(R u113 Z2719 113),(R (R Z7494 u82 82) u105 105),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4808⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5868,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1971 u118 118),(R Z6845 u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2993,(R Z7605 u105 105),Z2993,Z2993⟩,Z5147⟩,⟨⟨(R u32 Z1210 32),(R (R Z6295 u77 77) u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2189,(R Z7119 u89 89),Z2189,Z2189⟩,Z3222,Z5307⟩,⟨⟨(R u21 Z1484 21),Z6446,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2386 112),(R Z7266 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3619,Z5490⟩⟩,⟨⟨⟨Z475,Z5765,Z475,Z475⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6756 u68 68) u74 74),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7524 u82 82) u105 105),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4933⟩,⟨⟨Z999,(R Z5980 u68 68),Z999,Z999⟩,⟨Z2009,(R Z6916 u74 74),Z2009,Z2009⟩,⟨Z3032,(R Z7702 u89 89),Z3032,Z3032⟩,Z5212⟩,⟨⟨Z1309,(R Z6338 u77 77),Z1309,Z1309⟩,⟨(R u48 Z2253 48),(R (R (R Z7191 u74 74) u77 77) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3261,Z5372⟩,⟨⟨(R u32 Z1533 32),Z6534,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2436 112),(R (R Z7408 u77 77) u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3761,Z5531⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5621,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1607 96),Z6600,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2507 113),(R (R Z7442 u77 77) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3878⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5813,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R Z1870 u68 68),(R (R Z6797 u68 68) u82 82),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u54 Z2844 54),(R (R Z7549 u82 82) u105 105),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z5068⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R Z6128 u89 89),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u112 Z2061 112),(R Z7043 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3103,Z7740,Z3103,Z3103⟩,Z5245⟩,⟨⟨(R u75 Z1394 75),(R Z6372 u82 82),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2311,(R (R Z7214 u74 74) u82 82),Z2311,Z2311⟩,Z3399,Z5417⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5704,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1653 96),(R Z6652 u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7467 u77 77),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4771⟩,⟨⟨Z777,Z5852,Z777,Z777⟩,⟨(R u54 Z1927 54),(R (R Z6829 u68 68) u89 89),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7585 u89 89),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5122⟩,⟨⟨(R u21 Z1164 21),(R Z6202 u74 74),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2145,(R Z7089 u82 82),Z2145,Z2145⟩,Z3158,Z5272⟩,⟨⟨(R u96 Z1456 96),Z6410,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3569,Z5464⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5745,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6728 u68 68),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u54 Z2749 54),(R Z7500 u82 82),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4854⟩,⟨⟨(R u3 Z942 3),Z5872,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1978,(R (R Z6863 u68 68) u105 105),Z1978,Z1978⟩,⟨Z2997,(R Z7615 u105 105),Z2997,Z2997⟩,Z5173⟩,⟨⟨(R u32 Z1221 32),(R (R Z6308 u77 77) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2203,(R Z7127 u89 89),Z2203,Z2203⟩,Z3229,Z5312⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6497 u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2404 48),(R Z7271 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3656,Z5497⟩⟩,⟨⟨⟨(R u75 (R u73 Z541 73) 75),Z5776,(R u75 (R u73 Z541 73) 75),(R u75 (R u73 Z541 73) 75)⟩,⟨Z1822,(R (R Z6761 u68 68) u74 74),Z1822,Z1822⟩,⟨Z2816,(R Z7530 u82 82),Z2816,Z2816⟩,Z4986⟩,⟨⟨Z1014,(R (R Z6004 u68 68) u105 105),Z1014,Z1014⟩,⟨Z2018,(R (R Z6948 u82 82) u89 89),Z2018,Z2018⟩,⟨(R Z3046 u115 115),(R Z7708 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5220⟩,⟨⟨Z1327,(R Z6346 u77 77),Z1327,Z1327⟩,⟨(R u48 Z2260 48),(R (R (R Z7195 u74 74) u77 77) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5381⟩,⟨⟨(R u96 Z1556 96),Z6548,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2466 48),(R Z7413 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3826,Z5543⟩⟩⟩,⟨⟨⟨⟨Z159,Z5649,Z159,Z159⟩,⟨(R u32 Z1636 32),Z6608,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2550 113),(R (R Z7446 u77 77) u105 105),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3882⟩,⟨⟨Z694,Z5828,Z694,Z694⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6802 u68 68) u82 82),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2887 u118 118),(R Z7556 u82 82),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z5072⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6144 u105 105),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 Z2071 112),(R Z7050 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3109,Z7747,Z3109,Z3109⟩,Z5256⟩,⟨⟨(R u32 Z1419 32),(R Z6377 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2315,(R Z7219 u74 74),Z2315,Z2315⟩,Z3437,Z5429⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5712,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1657 96),Z6670,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2672,(R Z7476 u77 77),Z2672,Z2672⟩,Z4781⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5857,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u54 Z1936 54),(R (R Z6835 u68 68) u89 89),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2979,(R Z7590 u105 105),Z2979,Z2979⟩,Z5139⟩,⟨⟨Z1193,(R Z6212 u74 74),Z1193,Z1193⟩,⟨Z2159,(R Z7096 u89 89),Z2159,Z2159⟩,(R u54 Z3167 54),Z5289⟩,⟨⟨(R u21 Z1471 21),Z6420,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2361 48),(R Z7251 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3589,Z5475⟩⟩,⟨⟨⟨Z377,Z5749,Z377,Z377⟩,⟨Z1765,(R (R Z6737 u68 68) u89 89),Z1765,Z1765⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R (R Z7515 u82 82) u89 89) u105 105),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4901⟩,⟨⟨Z967,Z5922,Z967,Z967⟩,⟨Z1990,(R Z6878 u68 68),Z1990,Z1990⟩,⟨Z3006,(R (R Z7690 u89 89) u105 105),Z3006,Z3006⟩,Z5185⟩,⟨⟨(R u96 Z1242 96),(R Z6318 u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u75 Z2225 75),Z7134,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3235,Z5337⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z6508 u89 89) u105 105),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2409 48),(R (R Z7398 u77 77) u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3688,Z5502⟩⟩,⟨⟨⟨(R u75 (R u73 Z554 73) 75),Z5786,(R u75 (R u73 Z554 73) 75),(R u75 (R u73 Z554 73) 75)⟩,⟨Z1834,(R (R (R Z6782 u68 68) u77 77) u89 89),Z1834,Z1834⟩,⟨Z2823,(R Z7535 u82 82),Z2823,Z2823⟩,Z5056⟩,⟨⟨(R (R Z1038 u68 68) u82 82),(R Z6024 u68 68),(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨Z2024,(R Z6956 u82 82),Z2024,Z2024⟩,⟨(R Z3051 u115 115),(R (R Z7712 u89 89) u105 105),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5230⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z6352 u82 82),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z7200 u74 74) u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5394⟩,⟨⟨(R u32 Z1574 32),Z6562,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2473 112),(R Z7417 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3831,Z5557⟩⟩⟩,⟨⟨⟨⟨Z261,Z5668,Z261,Z261⟩,⟨(R u96 Z1645 96),Z6628,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2628,(R Z7451 u77 77),Z2628,Z2628⟩,Z3886⟩,⟨⟨(R Z723 u74 74),Z5833,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1900,(R (R Z6807 u68 68) u89 89),Z1900,Z1900⟩,⟨(R u113 Z2921 113),(R Z7565 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5091⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z6166,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7076 u77 77),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7775,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5260⟩,⟨⟨(R u32 Z1426 32),(R Z6390 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2342 u105 105),(R (R Z7238 u74 74) u89 89),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3455,Z5440⟩⟩,⟨⟨⟨Z309,Z5730,Z309,Z309⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6698,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2676 u115 115),(R (R Z7490 u82 82) u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z4800⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5864,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1954,(R Z6839 u68 68),Z1954,Z1954⟩,⟨Z2988,(R Z7598 u105 105),Z2988,Z2988⟩,Z5143⟩,⟨⟨(R Z1198 u85 85),(R Z6226 u74 74),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2183 u105 105),(R Z7100 u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3190,Z5303⟩,⟨⟨(R u21 Z1480 21),Z6428,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2375 112),(R Z7261 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3615,Z5480⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5757,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z6750 u68 68) u74 74) u82 82),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2795,(R (R Z7520 u82 82) u89 89),Z2795,Z2795⟩,Z4916⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z5956 u68 68),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1996,(R (R Z6902 u74 74) u77 77),Z1996,Z1996⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7695 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5197⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6326 u77 77),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2236 u105 105),(R Z7154 u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3251,Z5360⟩,⟨⟨(R u32 Z1522 32),(R Z6524 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2429 112),(R (R Z7403 u77 77) u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3741,Z5506⟩⟩,⟨⟨⟨(R Z590 u11 11),Z5794,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1844,(R (R (R Z6786 u68 68) u77 77) u105 105),Z1844,Z1844⟩,⟨(R Z2834 u115 115),(R (R Z7539 u82 82) u105 105),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z5060⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R Z6048 u82 82),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u48 Z2032 48),(R (R Z6985 u89 89) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3056,(R (R Z7717 u89 89) u105 105),Z3056,Z3056⟩,Z5234⟩,⟨⟨Z1360,(R (R Z6360 u82 82) u89 89),Z1360,Z1360⟩,⟨Z2295,(R (R Z7205 u74 74) u82 82),Z2295,Z2295⟩,Z3333,Z5408⟩,⟨⟨(R u32 Z1578 32),(R Z6574 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2479 112),(R Z7422 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3860,Z5582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5603,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1599 96),Z6596,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2484 112),(R (R Z7438 u77 77) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3874⟩,⟨⟨Z628,Z5807,Z628,Z628⟩,⟨Z1856,(R (R Z6793 u68 68) u82 82),Z1856,Z1856⟩,⟨Z2840,(R Z7545 u82 82),Z2840,Z2840⟩,Z5065⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R Z6114 u82 82),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u48 Z2048 48),(R (R Z7039 u74 74) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3078,Z7733,Z3078,Z3078⟩,Z5242⟩,⟨⟨Z1378,(R Z6365 u82 82),Z1378,Z1378⟩,⟨Z2306,(R (R Z7211 u74 74) u82 82),Z2306,Z2306⟩,Z3394,Z5414⟩⟩,⟨⟨⟨Z288,Z5692,Z288,Z288⟩,⟨(R u96 Z1650 96),(R Z6644 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7459 u77 77),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4757⟩,⟨⟨(R Z747 u11 11),Z5847,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6812 u68 68),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2959,(R (R Z7581 u89 89) u105 105),Z2959,Z2959⟩,Z5110⟩,⟨⟨(R u21 Z1160 21),(R (R Z6190 u74 74) u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2138,(R Z7086 u82 82),Z2138,Z2138⟩,⟨Z3155,(R Z7829 u105 105),Z3155,Z3155⟩,Z5265⟩,⟨⟨(R u96 Z1446 96),(R Z6400 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R Z7244 u74 74) u89 89),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3510,Z5460⟩⟩,⟨⟨⟨Z346,Z5742,Z346,Z346⟩,⟨Z1752,Z6710,Z1752,Z1752⟩,⟨(R u113 Z2724 113),(R Z7495 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4811⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5869,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1974 u118 118),(R Z6848 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2994,Z7606,Z2994,Z2994⟩,Z5152⟩,⟨⟨(R u32 Z1215 32),(R (R Z6296 u77 77) u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2191,(R Z7120 u89 89),Z2191,Z2191⟩,Z3225,Z5308⟩,⟨⟨Z1485,Z6448,Z1485,Z1485⟩,⟨(R u112 Z2387 112),(R Z7268 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3620,Z5491⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5767,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z6757 u68 68) u74 74) u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7525 u82 82),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4934⟩,⟨⟨Z1002,(R Z5992 u68 68),Z1002,Z1002⟩,⟨Z2014,(R (R Z6932 u77 77) u82 82),Z2014,Z2014⟩,⟨Z3035,(R Z7704 u89 89),Z3035,Z3035⟩,Z5213⟩,⟨⟨Z1315,(R Z6340 u77 77),Z1315,Z1315⟩,⟨(R u48 Z2254 48),(R (R Z7192 u74 74) u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3262,Z5374⟩,⟨⟨(R u32 Z1534 32),Z6535,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2457 48),(R (R Z7409 u77 77) u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3762,Z5537⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5634,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u32 Z1628 32),(R Z6602 u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2508 113),(R (R Z7443 u77 77) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3879⟩,⟨⟨Z671,Z5814,Z671,Z671⟩,⟨Z1871,(R (R Z6798 u68 68) u82 82),Z1871,Z1871⟩,⟨(R u54 Z2852 54),(R (R Z7550 u82 82) u105 105),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z5069⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z6136,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u112 Z2064 112),(R Z7044 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3104,(R Z7741 u105 105),Z3104,Z3104⟩,Z5247⟩,⟨⟨(R u75 Z1406 75),(R (R Z6373 u82 82) u105 105),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2312,(R (R Z7216 u74 74) u89 89),Z2312,Z2312⟩,Z3433,Z5423⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5705,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1654 96),Z6660,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2669,(R (R Z7468 u77 77) u105 105),Z2669,Z2669⟩,Z4773⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5853,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u54 Z1930 54),(R (R Z6830 u68 68) u89 89),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7587 u89 89),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5127⟩,⟨⟨Z1167,(R Z6204 u74 74),Z1167,Z1167⟩,⟨Z2146,(R Z7092 u82 82),Z2146,Z2146⟩,(R u54 Z3163 54),Z5280⟩,⟨⟨(R u96 Z1457 96),Z6412,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2352 48),(R Z7248 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3572,Z5467⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5746,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6733 u68 68) u77 77),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u54 Z2750 54),(R (R Z7512 u82 82) u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4858⟩,⟨⟨(R u3 Z944 3),Z5883,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1980,(R (R Z6866 u68 68) u105 105),Z1980,Z1980⟩,⟨Z2998,Z7620,Z2998,Z2998⟩,Z5178⟩,⟨⟨(R u96 Z1232 96),(R Z6310 u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2214 u11 11),Z7128,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3232,Z5323⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z6500 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2405 48),(R Z7287 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3672,Z5499⟩⟩,⟨⟨⟨(R u75 (R u73 Z542 73) 75),Z5779,(R u75 (R u73 Z542 73) 75),(R u75 (R u73 Z542 73) 75)⟩,⟨Z1824,(R (R Z6763 u68 68) u74 74),Z1824,Z1824⟩,⟨Z2817,(R Z7531 u82 82),Z2817,Z2817⟩,Z5001⟩,⟨⟨Z1015,(R Z6008 u68 68),Z1015,Z1015⟩,⟨Z2019,(R Z6949 u82 82),Z2019,Z2019⟩,⟨(R Z3047 u115 115),(R Z7709 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5221⟩,⟨⟨Z1333,(R Z6348 u77 77),Z1333,Z1333⟩,⟨(R u48 Z2261 48),(R (R Z7196 u74 74) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5386⟩,⟨⟨(R u96 Z1558 96),Z6556,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2467 48),(R Z7414 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3827,Z5547⟩⟩⟩,⟨⟨⟨⟨Z160,Z5652,Z160,Z160⟩,⟨(R u32 Z1642 32),Z6616,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2551 113),(R Z7447 u77 77),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3883⟩,⟨⟨Z695,Z5830,Z695,Z695⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6803 u68 68) u82 82),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2890 u118 118),(R Z7561 u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5077⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z6156,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2073 112),(R (R Z7068 u77 77) u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3115,(R Z7752 u105 105),Z3115,Z3115⟩,Z5257⟩,⟨⟨(R u32 Z1420 32),(R Z6380 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2319,(R Z7221 u74 74),Z2319,Z2319⟩,Z3439,Z5430⟩⟩,⟨⟨⟨Z300,Z5720,Z300,Z300⟩,⟨(R u96 Z1658 96),Z6672,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2673,(R Z7478 u77 77),Z2673,Z2673⟩,Z4782⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5858,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u54 Z1941 54),(R (R Z6836 u68 68) u89 89),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2983,Z7593,Z2983,Z2983⟩,Z5140⟩,⟨⟨(R Z1195 u85 85),(R Z6218 u74 74),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2162,Z7097,Z2162,Z2162⟩,(R u54 Z3175 54),Z5290⟩,⟨⟨(R u21 Z1474 21),(R Z6421 u105 105),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2362 48),(R Z7255 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3591,Z5477⟩⟩,⟨⟨⟨Z378,Z5750,Z378,Z378⟩,⟨Z1770,(R Z6738 u68 68),Z1770,Z1770⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R Z7516 u82 82) u89 89),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4904⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5930,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1991,(R Z6884 u74 74),Z1991,Z1991⟩,⟨Z3009,(R Z7691 u89 89),Z3009,Z3009⟩,Z5186⟩,⟨⟨(R u96 Z1244 96),(R Z6320 u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2232,(R Z7138 u105 105),Z2232,Z2232⟩,Z3236,Z5345⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6512 u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2410 48),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3707,Z5503⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5787,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1839,(R (R Z6783 u68 68) u77 77),Z1839,Z1839⟩,⟨Z2827,(R Z7536 u82 82),Z2827,Z2827⟩,Z5057⟩,⟨⟨(R (R Z1039 u68 68) u82 82),(R Z6026 u68 68),(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨Z2025,(R Z6957 u82 82),Z2025,Z2025⟩,⟨Z3052,(R (R Z7714 u89 89) u105 105),Z3052,Z3052⟩,Z5231⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6357 u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2285 112),(R (R Z7201 u74 74) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5399⟩,⟨⟨(R u32 Z1575 32),Z6564,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2475 112),(R Z7419 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3832,Z5563⟩⟩⟩,⟨⟨⟨⟨Z262,Z5669,Z262,Z262⟩,⟨(R u96 Z1646 96),(R Z6632 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2645,(R Z7452 u77 77),Z2645,Z2645⟩,Z4736⟩,⟨⟨Z724,Z5835,Z724,Z724⟩,⟨Z1905,(R Z6808 u68 68),Z1905,Z1905⟩,⟨(R u113 Z2924 113),(R Z7566 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5097⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z6168,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7081 u77 77),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3133,Z7793,Z3133,Z3133⟩,Z5261⟩,⟨⟨(R u32 Z1430 32),(R Z6391 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R Z7239 u74 74) u89 89),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3456,Z5441⟩⟩,⟨⟨⟨Z310,Z5731,Z310,Z310⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6700,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2678 u115 115),(R Z7491 u82 82),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z4802⟩,⟨⟨Z894,Z5865,Z894,Z894⟩,⟨Z1955,(R (R Z6841 u68 68) u105 105),Z1955,Z1955⟩,⟨Z2989,Z7599,Z2989,Z2989⟩,Z5144⟩,⟨⟨(R Z1200 u85 85),(R Z6232 u74 74),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2184 u74 74) u105 105),Z7101,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,(R Z3208 u118 118),Z5304⟩,⟨⟨(R u21 Z1481 21),Z6433,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2376 112),(R Z7262 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3616,Z5484⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5758,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1796,(R (R Z6751 u68 68) u74 74),Z1796,Z1796⟩,⟨Z2796,(R (R Z7521 u82 82) u89 89),Z2796,Z2796⟩,Z4924⟩,⟨⟨Z989,(R (R Z5962 u68 68) u74 74),Z989,Z989⟩,⟨Z2002,(R (R Z6903 u74 74) u82 82),Z2002,Z2002⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7696 u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5203⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6328 u77 77),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2243 48),(R Z7155 u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3255,Z5362⟩,⟨⟨(R u32 Z1523 32),(R Z6528 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z7404 u77 77) u82 82) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3758,Z5507⟩⟩,⟨⟨⟨Z591,Z5798,Z591,Z591⟩,⟨Z1845,(R (R Z6787 u68 68) u77 77),Z1845,Z1845⟩,⟨(R Z2835 u115 115),(R Z7540 u82 82),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z5061⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z6058 u89 89),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u48 Z2039 48),(R Z6986 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3060,(R Z7721 u89 89),Z3060,Z3060⟩,Z5236⟩,⟨⟨Z1364,(R Z6361 u82 82),Z1364,Z1364⟩,⟨Z2300,(R (R Z7206 u74 74) u82 82),Z2300,Z2300⟩,Z3335,Z5410⟩,⟨⟨(R u32 Z1579 32),(R Z6576 u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2480 112),(R (R Z7434 u77 77) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3861,Z5584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5610,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1605 96),Z6598,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2485 112),(R (R Z7440 u77 77) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3875⟩,⟨⟨Z634,Z5811,Z634,Z634⟩,⟨Z1865,(R (R (R Z6795 u68 68) u82 82) u89 89),Z1865,Z1865⟩,⟨(R u54 Z2841 54),(R (R Z7546 u82 82) u105 105),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z5066⟩,⟨⟨(R u21 Z1101 21),(R Z6116 u82 82),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2050 48),(R Z7040 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3080,Z7737,Z3080,Z3080⟩,Z5243⟩,⟨⟨(R Z1383 u11 11),(R Z6367 u82 82),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2308,(R (R Z7212 u74 74) u82 82),Z2308,Z2308⟩,Z3395,Z5415⟩⟩,⟨⟨⟨Z289,Z5702,Z289,Z289⟩,⟨(R u96 Z1651 96),(R Z6646 u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7460 u77 77),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4763⟩,⟨⟨(R Z749 u11 11),Z5848,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6815 u68 68),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2962,(R Z7582 u89 89),Z2962,Z2962⟩,Z5116⟩,⟨⟨(R u21 Z1161 21),(R Z6194 u74 74),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2139,(R Z7087 u82 82),Z2139,Z2139⟩,Z3156,Z5266⟩,⟨⟨(R u96 Z1450 96),(R Z6405 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2349 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3536,Z5462⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5743,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1755,Z6712,Z1755,Z1755⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7497 u82 82),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z4831⟩,⟨⟨Z936,Z5870,Z936,Z936⟩,⟨(R Z1976 u118 118),(R Z6852 u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2995,(R Z7612 u105 105),Z2995,Z2995⟩,Z5160⟩,⟨⟨(R u32 Z1218 32),(R Z6298 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2192,(R (R Z7121 u89 89) u105 105),Z2192,Z2192⟩,Z3226,Z5309⟩,⟨⟨(R u21 Z1486 21),(R Z6494 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2402 48),(R Z7269 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3652,Z5495⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5772,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1818,(R (R Z6758 u68 68) u74 74),Z1818,Z1818⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7527 u82 82),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4935⟩,⟨⟨Z1005,(R Z6000 u68 68),Z1005,Z1005⟩,⟨Z2015,(R Z6933 u77 77),Z2015,Z2015⟩,⟨Z3037,(R (R Z7705 u89 89) u105 105),Z3037,Z3037⟩,Z5217⟩,⟨⟨Z1316,(R Z6342 u77 77),Z1316,Z1316⟩,⟨(R u48 Z2255 48),(R (R Z7193 u74 74) u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3264,Z5376⟩,⟨⟨(R u32 Z1535 32),Z6540,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2458 48),(R (R Z7410 u77 77) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3763,Z5540⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5647,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u32 Z1629 32),(R Z6604 u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2515 113),(R Z7444 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3880⟩,⟨⟨Z676,Z5816,Z676,Z676⟩,⟨Z1873,(R (R (R Z6799 u68 68) u82 82) u105 105),Z1873,Z1873⟩,⟨(R u54 Z2853 54),(R (R Z7551 u82 82) u105 105),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z5070⟩,⟨⟨(R u54 Z1113 54),Z6140,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u112 Z2065 112),(R (R Z7046 u74 74) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,Z7744,Z3105,Z3105⟩,Z5253⟩,⟨⟨(R Z1408 u89 89),(R (R Z6375 u82 82) u105 105),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2313,(R Z7217 u74 74),Z2313,Z2313⟩,Z3434,Z5427⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5706,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1655 96),Z6664,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2670,(R (R Z7473 u77 77) u105 105),Z2670,Z2670⟩,Z4779⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5855,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u54 Z1932 54),(R (R Z6831 u68 68) u89 89),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7588,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5137⟩,⟨⟨Z1173,(R (R Z6206 u74 74) u105 105),Z1173,Z1173⟩,⟨Z2156,(R Z7093 u82 82),Z2156,Z2156⟩,Z3165,Z5283⟩,⟨⟨(R u96 Z1458 96),Z6415,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2359 48),(R Z7249 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3578,Z5469⟩⟩,⟨⟨⟨Z353,Z5747,Z353,Z353⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6734 u68 68) u82 82),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u54 Z2754 54),(R (R Z7513 u82 82) u89 89),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4874⟩,⟨⟨(R u3 Z953 3),(R Z5887 u74 74),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1981,(R Z6872 u68 68),Z1981,Z1981⟩,⟨Z2999,(R Z7688 u89 89),Z2999,Z2999⟩,Z5183⟩,⟨⟨(R u96 Z1235 96),(R Z6314 u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2223,Z7129,Z2223,Z2223⟩,Z3233,Z5330⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R Z6504 u89 89),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2407 48),(R Z7290 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3680,Z5500⟩⟩,⟨⟨⟨(R u75 (R u73 Z550 73) 75),Z5784,(R u75 (R u73 Z550 73) 75),(R u75 (R u73 Z550 73) 75)⟩,⟨Z1828,(R (R (R Z6779 u68 68) u77 77) u82 82),Z1828,Z1828⟩,⟨Z2821,(R (R Z7532 u82 82) u105 105),Z2821,Z2821⟩,Z5007⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6016 u68 68),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2020,(R Z6950 u82 82),Z2020,Z2020⟩,⟨(R Z3049 u115 115),(R Z7710 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5222⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z6349 u82 82),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7198 u74 74) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5388⟩,⟨⟨(R u96 Z1559 96),Z6558,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2471 48),(R Z7415 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3829,Z5548⟩⟩⟩,⟨⟨⟨⟨Z161,Z5658,Z161,Z161⟩,⟨(R u96 Z1643 96),Z6620,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2556 113),(R Z7449 u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3884⟩,⟨⟨Z697,Z5831,Z697,Z697⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6804 u68 68) u82 82),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2891,(R Z7562 u82 82),Z2891,Z2891⟩,Z5083⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z6158,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2074 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3121,(R Z7753 u105 105),Z3121,Z3121⟩,Z5258⟩,⟨⟨(R u32 Z1424 32),(R Z6388 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2329,(R Z7224 u74 74),Z2329,Z2329⟩,Z3451,Z5436⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5727,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1712,Z6692,Z1712,Z1712⟩,⟨Z2674,(R Z7483 u77 77),Z2674,Z2674⟩,Z4783⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5859,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u54 Z1943 54),(R (R Z6837 u68 68) u89 89),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2984,Z7594,Z2984,Z2984⟩,Z5141⟩,⟨⟨(R Z1196 u85 85),(R Z6220 u74 74),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2176,Z7098,Z2176,Z2176⟩,(R u54 Z3176 54),Z5293⟩,⟨⟨Z1476,(R Z6422 u105 105),Z1476,Z1476⟩,⟨(R u48 Z2363 48),(R Z7257 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3596,Z5478⟩⟩,⟨⟨⟨Z379,Z5751,Z379,Z379⟩,⟨(R u3 Z1774 3),(R Z6745 u68 68),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R Z7518 u82 82) u89 89),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4908⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5942,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1992,Z6888,Z1992,Z1992⟩,⟨Z3018,(R Z7693 u89 89),Z3018,Z3018⟩,Z5189⟩,⟨⟨(R u96 Z1245 96),(R (R Z6322 u77 77) u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u75 Z2233 75),Z7149,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3248,Z5353⟩,⟨⟨(R u32 Z1520 32),(R Z6520 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2411 48),(R (R Z7401 u77 77) u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3708,Z5504⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),Z5788,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1840,(R (R Z6784 u68 68) u77 77),Z1840,Z1840⟩,⟨Z2828,(R Z7537 u82 82),Z2828,Z2828⟩,Z5058⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R Z6028 u68 68),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z2027,(R Z6958 u82 82),Z2027,Z2027⟩,⟨Z3054,(R (R Z7715 u89 89) u105 105),Z3054,Z3054⟩,Z5232⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z6358 u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z7202 u74 74) u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5404⟩,⟨⟨(R u32 Z1576 32),Z6568,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2476 112),(R Z7420 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3858,Z5564⟩⟩⟩,⟨⟨⟨⟨Z263,Z5670,Z263,Z263⟩,⟨(R u96 Z1647 96),(R Z6637 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2646,(R Z7453 u77 77),Z2646,Z2646⟩,Z4751⟩,⟨⟨Z738,Z5836,Z738,Z738⟩,⟨Z1911,(R Z6809 u68 68),Z1911,Z1911⟩,⟨(R u113 Z2930 113),(R Z7578 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5100⟩,⟨⟨Z1148,(R (R Z6174 u74 74) u77 77),Z1148,Z1148⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7082 u82 82),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3152,(R Z7797 u105 105),Z3152,Z3152⟩,Z5262⟩,⟨⟨(R u32 Z1431 32),(R Z6392 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z7240 u74 74) u89 89),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3458,Z5453⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5733,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6702,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2679 u115 115),(R Z7492 u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4804⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5866,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1957,(R Z6842 u68 68),Z1957,Z1957⟩,⟨Z2990,Z7601,Z2990,Z2990⟩,Z5145⟩,⟨⟨(R u32 Z1206 32),(R (R Z6293 u77 77) u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2185 u74 74) u105 105),Z7104,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,(R Z3210 u118 118),Z5305⟩,⟨⟨Z1482,Z6436,Z1482,Z1482⟩,⟨(R u112 Z2378 112),(R Z7263 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3617,Z5486⟩⟩,⟨⟨⟨Z471,Z5759,Z471,Z471⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z6753 u68 68) u74 74) u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2797,(R Z7522 u82 82),Z2797,Z2797⟩,Z4926⟩,⟨⟨Z992,(R (R Z5973 u68 68) u82 82),Z992,Z992⟩,⟨Z2004,(R (R Z6906 u74 74) u89 89),Z2004,Z2004⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7697 u89 89),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5209⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6334 u77 77),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2248 48),(R (R (R Z7188 u74 74) u77 77) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3258,Z5368⟩,⟨⟨(R u32 Z1531 32),(R Z6532 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2433 112),(R (R Z7405 u77 77) u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3759,Z5508⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),Z5800,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1846,(R (R Z6789 u68 68) u77 77),Z1846,Z1846⟩,⟨(R Z2836 u115 115),(R Z7542 u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z5062⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z6090,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u48 Z2041 48),(R Z6989 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3061,(R Z7727 u89 89),Z3061,Z3061⟩,Z5238⟩,⟨⟨Z1369,(R Z6362 u82 82),Z1369,Z1369⟩,⟨Z2303,(R (R Z7207 u74 74) u82 82),Z2303,Z2303⟩,Z3337,Z5411⟩,⟨⟨(R u32 Z1580 32),Z6580,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2481 112),(R (R Z7435 u77 77) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3862,Z5585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23371 ok23371)
