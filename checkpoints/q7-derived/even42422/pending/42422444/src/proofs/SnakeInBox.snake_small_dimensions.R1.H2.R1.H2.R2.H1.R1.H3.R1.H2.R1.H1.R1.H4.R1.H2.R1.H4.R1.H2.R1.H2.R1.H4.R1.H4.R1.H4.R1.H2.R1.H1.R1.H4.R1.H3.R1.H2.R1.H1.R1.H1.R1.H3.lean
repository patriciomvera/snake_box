import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34232 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 8043564134837543878696) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 1044923633766301710) (lf 40136939708425) (lf 40136939708425)) (node (lf 729169) (lf 7748515294555805351950) (lf 729169) (lf 729169))) (node (node (lf 11611119755) (lf 7379382255796850196496) (lf 11611119755) (lf 11611119755)) (node (lf 131403519221903) (lf 9298086849239174463532) (lf 131403519221903) (lf 131403519221903)) (node (lf 61029271330891) (lf 747687708901818404) (lf 61029271330891) (lf 61029271330891)) (node (lf 9150666052578913616040) (lf 1125981278891245588) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46182978256917) (lf 7379535382582227583000) (lf 46182978256917) (lf 46182978256917)) (node (lf 3825655833) (lf 9298077849736501100602) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 1157562557281550418) (lf 14295916741) (lf 14295916741)) (node (lf 15369674933) (lf 891797395863027738) (lf 15369674933) (lf 15369674933))) (node (node (lf 120407194820747) (lf 8043537107742221467678) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819226783) (lf 9372026971011221946454) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439131) (lf 8560172030501967134728) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093889002892771967038) (lf 8781559997477323096102) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360903) (lf 9371783751342576058408) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502109321) (lf 909815645347594260) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105553) (lf 8781596013080202592270) (lf 2105553) (lf 2105553))) (node (node (lf 918828892453683332) (lf 8855148803294062952464) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 3288670225) (lf 9297996778346138517550) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 909818394999078950) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856700463) (lf 7231871356900223533078) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832447000599) (lf 7379409283991684235292) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124059) (lf 9372062984415078187066) (lf 4094124059) (lf 4094124059)) (node (lf 14564384979) (lf 7748272096877392019464) (lf 14564384979) (lf 14564384979)) (node (lf 139654621610198) (lf 9224443978236673507354) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 14832345243) (lf 8855220868584682405918) (lf 14832345243) (lf 14832345243)) (node (lf 1515697) (lf 88521021857818) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675162) (lf 9224317867551502254088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 8560199085085080240196) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 9298122875837170237480) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314784459) (lf 1157532866440626198) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040927463) (lf 8781343814799604269076) (lf 16040927463) (lf 16040927463))) (node (node (lf 113811198713999) (lf 9371783738148436525072) (lf 113811198713999) (lf 113811198713999)) (node (lf 1523892) (lf 8855401021365870575662) (lf 1523892) (lf 1523892)) (node (lf 7583965257) (lf 1157540566109143108) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452463) (lf 8781559988681230073878) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386419859607) (lf 8043564128240474112028) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 9150666034429723279432) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 7231799291609604079624) (lf 5973385289) (lf 5973385289)) (node (lf 8389615707) (lf 7748524313849688014884) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614550798358) (lf 8855274911780210950174) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5637767237) (lf 1157532865501102088) (lf 5637767237) (lf 5637767237)) (node (lf 16980353243) (lf 7748308128972945932302) (lf 16980353243) (lf 16980353243)) (node (lf 3473693) (lf 945864780647383110) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110512261177481) (lf 1080971123556745246) (lf 110512261177481) (lf 110512261177481)) (node (lf 475180) (lf 7379535393577343860780) (lf 475180) (lf 475180)) (node (lf 12249052440094493458500) (lf 882794047985975322) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 61579698176040) (lf 7748515297854340235284) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 82209907429036952849072136) (lf 9372062961325334003728) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638307581975) (lf 9150485880549023481910) (lf 34638307581975) (lf 34638307581975)) (node (lf 49483795300435) (lf 1071965573770756166) (lf 49483795300435) (lf 49483795300435)) (node (lf 111225898279994892218925104) (lf 7305658335394219212826) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7969822190145161576596) (lf 9371783744745506291740) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341815) (lf 9298276018015710412876) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 7231862342004387381256) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447738) (lf 1071946878650515492) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 270361) (lf 8855419026968287068190) (lf 270361) (lf 270361)) (node (lf 47284235075655) (lf 725162012908371982) (lf 47284235075655) (lf 47284235075655)) (node (lf 6375989279) (lf 7453223274187839537166) (lf 6375989279) (lf 6375989279)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 1026919682362613892) (lf 9371729708147047514152) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485877768) (lf 1157555955648282638) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827037) (lf 9224254820455253835790) (lf 1827037) (lf 1827037))) (node (node (lf 11611021445) (lf 6641530507245635469328) (lf 11611021445) (lf 11611021445)) (node (lf 131404458745999) (lf 9150666019036560490540) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 1157533966891794468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 137454927306954) (lf 7453178242589612261398) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 117108257235077) (lf 8043681219631762702360) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825541145) (lf 9298086856935755857978) (lf 3825541145) (lf 3825541145)) (node (lf 119311307415701) (lf 1157562558757945448) (lf 119311307415701) (lf 119311307415701)) (node (lf 136354744402100) (lf 8560199061995336056858) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 981886983952629915) (lf 7600833264370896437278) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 9298239996915272777818) (lf 516153) (lf 516153)) (node (lf 122610245066955) (lf 7453376393276635529224) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105473) (lf 8781596026274342125606) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981128999046) (lf 8043681228427855724584) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769540) (lf 1157552657516003348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925349) (lf 9224416950041839468558) (lf 1925349) (lf 1925349))) (node (node (lf 43432789811215) (lf 8855193839290336739344) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702697) (lf 8855337970971087274030) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 1157552658723962918) (lf 131405532684431) (lf 131405532684431)) (node (lf 61580100878382) (lf 8781397859094644441110) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 47282624069655) (lf 7895918118056491204636) (lf 47282624069655) (lf 47282624069655)) (node (lf 11585104751533025091610) (lf 9371864833728054919240) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384919) (lf 5534689829625983565832) (lf 14564384919) (lf 14564384919)) (node (lf 139653413519542) (lf 7748380198661611896868) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 1302559) (lf 6862999530218191224862) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 141303216980001) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 1071931485487726600) (lf 6241869909) (lf 6241869909)) (node (lf 3408145) (lf 945863681135755332) (lf 3408145) (lf 3408145)))) (node (node (node (lf 39585103151113) (lf 3441023) (lf 39585103151113) (lf 39585103151113)) (node (lf 128104447402121) (lf 9371927866530652176424) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043708269824413548682) (lf 1044923634303172630) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958119) (lf 7305649324896429572116) (lf 1958119) (lf 1958119))) (node (node (lf 113811198697607) (lf 8043681215233716191248) (lf 113811198697607) (lf 113811198697607)) (node (lf 11363464596172608667668) (lf 9150666020136072118318) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448521) (lf 107762944933956) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017710) (lf 8781695096670051434518) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13745439023113) (lf 6863008536317934354460) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 9372062992111659581512) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 9224047651573859532808) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 9224263839749136498724) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218076311) (lf 7600959365160463040542) (lf 122606218076311) (lf 122606218076311)) (node (lf 117111478853765) (lf 909801900177178632) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832803997) (lf 6125012664882062114830) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 1071965570348187718) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7379454313395251101828) (lf 981891933633462330) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094009381) (lf 9371783753541599313964) (lf 4094009381) (lf 4094009381)) (node (lf 14027432139) (lf 909815645750247450) (lf 14027432139) (lf 14027432139)) (node (lf 132506789388489) (lf 7453376399873705295892) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 97316511015049) (lf 7379400274593406222360) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639143) (lf 9371900852629469298742) (lf 12416639143) (lf 12416639143)) (node (lf 119860996235458) (lf 945866983227408458) (lf 119860996235458) (lf 119860996235458)) (node (lf 1153054011731607728) (lf 8781397861293667696666) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 32437673631771) (lf 8043699236229295472668) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 8855419053356566134862) (lf 4228309023) (lf 4228309023)) (node (lf 52232909905995) (lf 8560027915313891016712) (lf 52232909905995) (lf 52232909905995)) (node (lf 2072701) (lf 7453367402570055188518) (lf 2072701) (lf 2072701))) (node (node (lf 1319065) (lf 9298239963929923944478) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 738678859104550926) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 8781388847497343172622) (lf 17114587355) (lf 17114587355)) (lf 3473729)))) (node (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 29689901285415) (lf 8855256902879259574312) (lf 29689901285415) (lf 29689901285415)) (node (lf 128106595147973) (lf 725164212334313492) (lf 128106595147973) (lf 128106595147973)) (node (lf 1826977) (lf 891790798793261070) (lf 1826977) (lf 1826977))) (node (node (lf 13758734481) (lf 7526974222785304559632) (lf 13758734481) (lf 13758734481)) (node (lf 1071961176731410574) (lf 9372080991117006307372) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300559) (lf 1157552658589745188) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 9224065673668950442006) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810733705035423876) (lf 9372026936926361485336) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416639145) (lf 8855401027962940342330) (lf 12416639145) (lf 12416639145)) (node (lf 8117540287063797563540) (lf 1126030759531855982) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114800311) (lf 8560235090792355086362) (lf 17114800311) (lf 17114800311))) (node (node (lf 33537051025429) (lf 9371720695450234617886) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 9372081016405773746266) (lf 1564857) (lf 1564857)) (node (lf 122610245001371) (lf 7748542312855034740744) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056881) (lf 1071947978162143270) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 8855355982071061905448) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1157555956050935828) (lf 1663051) (lf 1663051)) (node (lf 1925315) (lf 7305586274501646270484) (lf 1925315) (lf 1925315))) (node (node (lf 42882966880271) (lf 7379481334988652527632) (lf 42882966880271) (lf 42882966880271)) (node (lf 11879686289) (lf 8855355985369596788782) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 1157555957258895398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 8560172038198548529174) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615582834823) (lf 9297870667660967264284) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819325083) (lf 8043744296414825070664) (lf 12819325083) (lf 12819325083)) (node (lf 14430134471) (lf 7305577260705321746440) (lf 14430134471) (lf 14430134471)) (node (lf 1693423836756377656) (lf 9224119724561060380708) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 34636696870927) (lf 6863008537417445982238) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630403) (lf 725160912994074632) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 6124985643284297842702) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 8781695121958818873412) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325703) (lf 981891930814890000) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 9298275998224501112872) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 1071945232067444758) (lf 1679437) (lf 1679437)) (node (lf 1892519) (lf 738671709997269012) (lf 1892519) (lf 1892519))) (node (node (lf 7600842263877932630150) (lf 8043708236831480463376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548469) (lf 9372062977818008420398) (lf 1548469) (lf 1548469)) (node (lf 16174948557) (lf 1126007669787672644) (lf 16174948557) (lf 16174948557)) (node (lf 9372022478413690945710) (lf 7305649328194964455450) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84628054252200188107210760) (lf 7527109337371195686940) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 9371909871923351961676) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 7305604282303086018568) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163867) (lf 9224281854147646013476) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7010483411371519295630) (lf 9298077834343338311710) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8412670172896167502018) (lf 1157552656710696968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087639) (lf 7748326143371455447054) (lf 6376087639) (lf 6376087639)) (node (lf 3506473) (lf 8781596046065551425610) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1171595) (lf 981902379597906006) (lf 1171595) (lf 1171595)) (node (lf 3288719399) (lf 9298059827641410191404) (lf 3288719399) (lf 3288719399)) (node (lf 14027432133) (lf 1044923634571608090) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803241) (lf 8560199058696801173524) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252850312) (lf 6420178589958019465240) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292327) (lf 9372026953419035902006) (lf 12819292327) (lf 12819292327)) (node (lf 46734814781461) (lf 141300801044554) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980582613) (lf 7748515301152875118618) (lf 16980582613) (lf 16980582613))) (node (node (lf 31887850700827) (lf 9150566931048665137180) (lf 31887850700827) (lf 31887850700827)) (node (lf 8523341855) (lf 9298276019115222040654) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 7231871349203642138632) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025498287898684) (lf 8781532975879558823974) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 28590255439909) (lf 7379472340983537303592) (lf 28590255439909) (lf 28590255439909)) (node (lf 8486466157489772093634) (lf 882794047180668942) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14967038111) (lf 7453232281387094294542) (lf 14967038111) (lf 14967038111)) (lf 3424585)))) (node (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 100617059377319) (lf 8043618178033072422952) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 1157516373631746068) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810593) (lf 909805197302775822) (lf 1810593) (lf 1810593))) (node (node (lf 774704907479498884) (lf 6346391609265000529936) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 7583703087) (lf 7600896323561772761134) (lf 7583703087) (lf 7583703087)) (node (lf 122609439695047) (lf 1157562554194542628) (lf 122609439695047) (lf 122609439695047)) (node (lf 68177036410924) (lf 7453223278585886048278) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 954862087519248516) (lf 6420178592157042720796) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622837) (lf 9371927876426256826426) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 6124958618387998687240) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114652887) (lf 8781695098869074690074) (lf 17114652887) (lf 17114652887))) (node (node (lf 10478164998020239958042) (lf 7600842271570151194654) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548473) (lf 9372081032898448162936) (lf 1548473) (lf 1548473)) (node (lf 138003407855771) (lf 9224281838754483224584) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 891820485607211076) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 9150512894450206359592) (lf 57727112224777) (lf 57727112224777)) (node (lf 6040436811) (lf 738678859641421846) (lf 6040436811) (lf 6040436811)) (node (lf 15638241445) (lf 6051225691885624573972) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 7527109330774125920272) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174686353) (lf 8855364992568851546158) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 1157533969039278148) (lf 5436465169) (lf 5436465169)) (node (lf 140203773485263) (lf 7453376400973216923670) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118209782210711) (lf 8043537106642709839900) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004373065261210) (lf 9371909869724328706120) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14430036119) (lf 666607518889443336) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 8560172045895129923620) (lf 2056315) (lf 2056315))) (node (node (lf 52228882882575) (lf 7600896314765679738910) (lf 52228882882575) (lf 52228882882575)) (node (lf 46734412161093) (lf 738678858701897736) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 8781316789903305113614) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 9224444001326417690692) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454789) (lf 878297595452440606) (lf 92918464454789) (lf 92918464454789)) (node (lf 3959808045) (lf 8855220876281263800364) (lf 3959808045) (lf 3959808045)) (node (lf 59928551710789) (lf 738678859909857306) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 7453232284685629177876) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 9298140877041540218896) (lf 1187857) (lf 1187857)) (node (lf 12685058197) (lf 9372026952319524274228) (lf 12685058197) (lf 12685058197)) (node (lf 1728595) (lf 1157540566243360838) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 738675008532152346) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119307280507017) (lf 8043618171436002656284) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 9371927886321861476428) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 693629116653715464) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791611) (lf 9224317882944665042980) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 8191210140627843072142) (lf 9298086841542593069086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 1125988426656464904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376054863) (lf 9224065669270903930894) (lf 6376054863) (lf 6376054863)) (node (lf 3359031) (lf 8781695129655400267858) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624270987) (lf 1144052856904466556) (lf 13624270987) (lf 13624270987)) (node (lf 7449468943) (lf 8855355984270085161004) (lf 7449468943) (lf 7449468943)) (node (lf 44535523139655) (lf 1071945232335880218) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052579048063144) (lf 945837292856688660) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46732801155093) (lf 8855148807692109463576) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499303) (lf 8043681238323460374586) (lf 1499303) (lf 1499303)) (node (lf 119311307530437) (lf 1157552661676752978) (lf 119311307530437) (lf 119311307530437)) (node (lf 16711852213) (lf 9224254827052323602458) (lf 16711852213) (lf 16711852213))) (node (node (lf 102815008792731) (lf 9372080982320913285148) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 9372026969911710318676) (lf 17114325179) (lf 17114325179)) (node (lf 104575551798932480008470554) (lf 747672312182259720) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14093889002893577404510) (lf 891803992932794406) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 3490021413) (lf 6862972514117985091624) (lf 3490021413) (lf 3490021413)) (node (lf 1646665) (lf 909815644944941070) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 8781397854696597929998) (lf 778329) (lf 778329)) (lf 3457357))))) (node (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 8855220874082240544808) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1157552657113350158) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056857) (lf 8560172033800502018062) (lf 1056857) (lf 1056857))) (node (node (lf 13758603403) (lf 8043465042451602014224) (lf 13758603403) (lf 13758603403)) (node (lf 105015105872015) (lf 9371873825534146887724) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556239) (lf 1157516374705487908) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846282987) (lf 9224443974938138624020) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516339658901) (lf 8043618169236979400728) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639543) (lf 9371864826031473524794) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 141302814310504) (lf 117112149942421) (lf 117112149942421)) (node (lf 138555109966036) (lf 8781541976481743814682) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 120409073901723) (lf 6420241643651337650206) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 9372062999808240975958) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139083) (lf 882780301003620360) (lf 138003542139083) (lf 138003542139083)) (node (lf 17114816751) (lf 9224281855247157641254) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 819750800968704134) (lf 7527172394363048755240) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128106595131529) (lf 909808497246945300) (lf 128106595131529) (lf 128106595131529)) (node (lf 1712289) (lf 9224317870850037137422) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453732484) (lf 9297870661063897497616) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7583703081) (lf 9371783754641110941742) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 1157536166049300518) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 7453232285785140805654) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 7526983236581629083676) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624059232283) (lf 8855355999663247949896) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748119) (lf 8559928836122088685576) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654621610166) (lf 7231871364596804927524) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 12684861589) (lf 9150368773764572102686) (lf 12684861589) (lf 12684861589)) (node (lf 1515681) (lf 141300800765985) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029609626) (lf 1044909887589253128) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 909834884116725828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 21991843299337) (lf 3359103) (lf 21991843299337) (lf 21991843299337)) (node (lf 97318121824393) (lf 8855419032465845207080) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410282221707) (lf 891801246972297238) (lf 120410282221707) (lf 120410282221707)) (node (lf 1908967) (lf 9224065672569438814228) (lf 1908967) (lf 1908967))) (node (node (lf 113811198697611) (lf 7600959357463881646096) (lf 113811198697611) (lf 113811198697611)) (node (lf 1523894) (lf 9150548926545760272430) (lf 1523894) (lf 1523894)) (node (lf 5436416017) (lf 1044942876494856260) (lf 5436416017) (lf 5436416017)) (node (lf 131407143362735) (lf 8560235088593331830806) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 963870386017198214) (lf 9371729701549977747484) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074925) (lf 9298239987019668127816) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 7305586267904576503816) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 8560181053094384680996) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550798350) (lf 9150422816960100646942) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747322053) (lf 891801246032773128) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 8559964868217642598414) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 8781596043866528170054) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261243017) (lf 981891932425502760) (lf 110512261243017) (lf 110512261243017)) (node (lf 475182) (lf 7527109346167288709164) (lf 475182) (lf 475182)) (node (lf 12249124504285802504266) (lf 1157532866709061658) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 65977744687144) (lf 8560172037099036901396) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 10035389090458612408328) (lf 9372080975723843518480) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 11437260579666835849238) (lf 9371846809433940754486) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 120410953392339) (lf 1157555959406379078) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 7453232287984164061210) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969822190145161576584) (lf 8043681221830785957916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 9372062994310682837068) (lf 4228341807) (lf 4228341807)) (node (lf 51133398278171) (lf 7305649318299359805448) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144052860663316666) (lf 1125990074984267812) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270353) (lf 9150566932148176764958) (lf 270353) (lf 270353)) (node (lf 5235081287) (lf 1157507577135939598) (lf 5235081287) (lf 5235081287)) (node (lf 8523603999) (lf 7748371179367729233934) (lf 8523603999) (lf 8523603999)) (lf 3375425)))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049348) (lf 7379508369780556333096) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485861384) (lf 1125988427059118094) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827033) (lf 7453376396575170412558) (lf 1827033) (lf 1827033))) (node (node (lf 13758505093) (lf 6715317483540607893520) (lf 13758505093) (lf 13758505093)) (node (lf 855780697969049742) (lf 9298239971626505338924) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929432590) (lf 1157536165915082788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 8559982887014198624278) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136316053) (lf 9298059816646293913624) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 9371873833230728282170) (lf 8120639529) (lf 8120639529)) (node (lf 14564368533) (lf 141303216980076) (lf 14564368533) (lf 14564368533)) (node (lf 138553767657652) (lf 909811794372542490) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 981886983818403978) (lf 8043555122140730982430) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 516145) (lf 9372026973210245202010) (lf 516145) (lf 516145)) (node (lf 138003676356819) (lf 8560181037701221892104) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 9224317884044176670758) (lf 1056895) (lf 1056895)))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981531652230) (lf 8855337967672552390696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7969930299079227113608) (lf 88520619032596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876163) (lf 1071934784022609934) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 6862963493724590800912) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 9150485876150976970798) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491791) (lf 91268123033638) (lf 131406606491791) (lf 131406606491791)) (node (lf 69276682272814) (lf 9224119716864478986262) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 47282624118807) (lf 8043492070646436053020) (lf 47282624118807) (lf 47282624118807)) (node (lf 12685107355) (lf 8855365006862502707272) (lf 12685107355) (lf 12685107355)) (node (lf 122609976631495) (lf 5682263782215928414216) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929))) (node (node (lf 17044242358287) (lf 7379508364282998194206) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105505) (lf 137449759055994) (lf 2105505) (lf 2105505)) (node (lf 6241869901) (lf 1125974681821478920) (lf 6241869901) (lf 6241869901)) (node (lf 3440913) (lf 8781596042767016542276) (lf 3440913) (lf 3440913)))) (node (node (node (lf 84122371432583) (lf 3506559) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447385737) (lf 9150666016837537234984) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 1157552657650221078) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911047) (lf 7453223277486374420500) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198828687) (lf 8043699229632225706000) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622741) (lf 9298239972726016966702) (lf 12416622741) (lf 12416622741)) (node (lf 16174948559) (lf 141300398391364) (lf 16174948559) (lf 16174948559)) (node (lf 8855513644349823500462) (lf 1125982378402873366) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 31337759301641) (lf 8043600157037493141532) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107757) (lf 9372081006510169096264) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 6051225685288554807304) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 7748542328248197529636) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 105014032031887) (lf 8043681222930297585694) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377247941) (lf 1157536164036034568) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353229) (lf 7231817309306648477710) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 1126008766681940038) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7379454317793297612932) (lf 1080973874818842696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315234853) (lf 7527172396562072010796) (lf 7315234853) (lf 7315234853)) (node (lf 121509793849541) (lf 1157536165243994138) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899593) (lf 8560181044298291658772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 114908697059465) (lf 8043483061248158040088) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639127) (lf 9371909859828724056118) (lf 12416639127) (lf 12416639127)) (node (lf 119861130453186) (lf 1157540566511796298) (lf 119861130453186) (lf 119861130453186)) (node (lf 1153054011328954544) (lf 9224119719063502241818) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 50029859676187) (lf 9371864809538799108124) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 9150666037728258162766) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905947) (lf 738665112927502344) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732019261) (lf 7748515307749944885286) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319057) (lf 9372026940224896368670) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 1157515273717448718) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070879) (lf 9224110705267177717774) (lf 14967070879) (lf 14967070879)) (lf 3506497)))) (node (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 3087335463) (lf 9150404808059149271080) (lf 3087335463) (lf 3087335463)) (node (lf 110514274869385) (lf 738678859507204116) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810649) (lf 8781541969884674048014) (lf 1810649) (lf 1810649))) (node (node (lf 13758603397) (lf 7600761199080276983824) (lf 13758603397) (lf 13758603397)) (node (lf 8781505959783715618958) (lf 7379508373079091216430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 141298250907684) (lf 131405666967751) (lf 131405666967751)) (node (lf 68177238007884) (lf 6125057705276382412822) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 954848893111279748) (lf 9372062965723380514840) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416639129) (lf 8855419042361449857082) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 1157562559160598638) (lf 1761367) (lf 1761367)) (node (lf 16711999703) (lf 945840591391571994) (lf 16711999703) (lf 16711999703))) (node (node (lf 51129237069845) (lf 6641611579735509680158) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564849) (lf 9298276037806919712880) (lf 1564849) (lf 1564849)) (node (lf 138003676356763) (lf 8560199052099731406856) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 1125991174495895590) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 9298077839840896450600) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 1125988427461771284) (lf 50033081294923) (lf 50033081294923)) (node (lf 128658297356482) (lf 7453160227091591118868) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 42884040622095) (lf 7895990169053459496976) (lf 42884040622095) (lf 42884040622095)) (node (lf 16174686381) (lf 9298077843139431333934) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 1125991177113255974) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 882787997585014806) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118207768879239) (lf 9371657643955939688476) (lf 118207768879239) (lf 118207768879239)) (node (lf 16845889723) (lf 8855401035659521736776) (lf 16845889723) (lf 16845889723)) (node (lf 118211661586583) (lf 7453151213295266594824) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070709319761976) (lf 7305793448880598712356) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 52228882915343) (lf 8043600158137004769310) (lf 52228882915343) (lf 52228882915343)) (node (lf 1663171) (lf 1157506477221642248) (lf 1663171) (lf 1663171)) (node (lf 8389369941) (lf 7231790287708884205582) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 9224416979728653418564) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370119) (lf 878288799225069596) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118005452542083208) (lf 9372062974519473537064) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388921925) (lf 1157555956185153558) (lf 44535388921925) (lf 44535388921925)) (node (lf 15503777959) (lf 8781388850795878055956) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574581174410) (lf 8855364976076177129488) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12148056213) (lf 9372080992216517935150) (lf 12148056213) (lf 12148056213)) (node (lf 14027432081) (lf 1157562556342026308) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 7453223280784909303834) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107194376) (lf 7600896313666168111132) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 8855419052257054507084) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 7453178234893030866952) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163835) (lf 8560235096289913225252) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 8191075032088930599054) (lf 9371864810638310735902) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7822338331541218279556) (lf 88519813726216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376087631) (lf 8559982882616152113166) (lf 6376087631) (lf 6376087631)) (node (lf 3506479) (lf 1044946171472969802) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1269899) (lf 1135039060579942512) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 9371846803936382615596) (lf 4228243495) (lf 4228243495)) (node (lf 14832738501) (lf 1157552657918656538) (lf 14832738501) (lf 14832738501)) (node (lf 132506789159081) (lf 8781559987581718446100) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220629) (lf 6862900447727854010392) (lf 1220629) (lf 1220629)) (node (lf 12819292311) (lf 9372062982216054931510) (lf 12819292311) (lf 12819292311)) (node (lf 51132995510293) (lf 1071967772794011722) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582581) (lf 8560172040397571784730) (lf 16980582581) (lf 16980582581))) (node (node (lf 49480036745243) (lf 9298140883638609985564) (lf 49480036745243) (lf 49480036745243)) (node (lf 12819325111) (lf 9372062995410194464846) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 7453232278088559411208) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599005) (lf 9224254833649393369126) (lf 16980599005) (lf 16980599005))) (node (node (lf 28590255439909) (lf 8855211866882985787432) (lf 28590255439909) (lf 28590255439909)) (node (lf 8486430125394151096454) (lf 1157532865903755278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114587343) (lf 7748380186566983991310) (lf 17114587343) (lf 17114587343)) (lf 3457353)))) (node (node (node (node (lf 1613957) (lf 3539297) (lf 1613957) (lf 1613957)) (node (lf 96218610196615) (lf 8855274917277769089064) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502125705) (lf 882794047583322132) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777873) (lf 9224281842053018107918) (lf 1777873) (lf 1777873))) (node (node (lf 918820095555354756) (lf 6862900443329807499280) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 3288703017) (lf 8043618181331607306286) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717255) (lf 882796797234806822) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 7748371183765775745046) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 6641539521041959993372) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 9298239979323086733370) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 7231763262812585050120) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114652855) (lf 9224416956638909235226) (lf 17114652855) (lf 17114652855))) (node (node (lf 10478164998020239958036) (lf 7822203200455068467230) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1548465) (lf 141296371245064) (lf 1548465) (lf 1548465)) (node (lf 138003407790235) (lf 8560235080896750436360) (lf 138003407790235) (lf 138003407790235)) (node (lf 3416479) (lf 8781541999571487998020) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 89462576903014139050622984) (lf 9298086847040151207976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120410416455883) (lf 747686058896179222) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876165) (lf 7453178241490100633620) (lf 1876165) (lf 1876165))) (node (node (lf 113809185431687) (lf 7600896307069098344464) (lf 113809185431687) (lf 113809185431687)) (node (lf 12550856885) (lf 9150512897748741242926) (lf 12550856885) (lf 12550856885)) (node (lf 5436448841) (lf 909834887673495620) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485231) (lf 8560181045397803286550) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145159) (lf 8043555121041219354652) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094124085) (lf 8855419050058031251528) (lf 4094124085) (lf 4094124085)) (node (lf 8191327264458147414166) (lf 9224038644374604775432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523849851) (lf 8781532974780047196196) (lf 8523849851) (lf 8523849851))) (node (node (lf 52231030431767) (lf 7822257243650597011486) (lf 52231030431767) (lf 52231030431767)) (node (lf 46184589230149) (lf 1157515273314795528) (lf 46184589230149) (lf 46184589230149)) (node (lf 8389369885) (lf 6051207674188580175886) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 7748542346939895201862) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110512261111941) (lf 878304192522305566) (lf 110512261111941) (lf 110512261111941)) (node (lf 3892690988) (lf 9297942734051098345516) (lf 3892690988) (lf 3892690988)) (node (lf 59929625469003) (lf 1157515274522755098) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129453998121) (lf 8560036929110215540756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44533509398537) (lf 9371927853336512643088) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148056213) (lf 9372080995515052818484) (lf 12148056213) (lf 12148056213)) (node (lf 5839167571) (lf 1044943976006484038) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279995991999184944) (lf 8781388854094412939290) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 119307280490633) (lf 8855274910680699322396) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091061) (lf 9150666036628746534988) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 8781343808202534502408) (lf 16711885001) (lf 16711885001)) (node (lf 140204578660539) (lf 1044925280752042020) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1318945) (lf 9371873817837565493278) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1157562552315494408) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 6125057700878335901710) (lf 8523604055) (lf 8523604055)) (node (lf 3522871) (lf 1071972167417954386) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624369291) (lf 5756068777307456864272) (lf 13624369291) (lf 13624369291)) (node (lf 61026049777679) (lf 9150503889449974857772) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534087) (lf 1157555956453589018) (lf 52232104534087) (lf 52232104534087)) (node (lf 8855486620552901755048) (lf 1044916484659019796) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801187861) (lf 6346436649659320827928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499287) (lf 9298059835337991585850) (lf 1499287) (lf 1499287)) (node (lf 14564368595) (lf 141301337915474) (lf 14564368595) (lf 14564368595)) (node (lf 16980418773) (lf 7453376403172240179226) (lf 16980418773) (lf 16980418773))) (node (node (lf 102814874558603) (lf 6346436652957855711262) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292335) (lf 9298276022413756923988) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357895706) (lf 8781397851398063046664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093889002893577404478) (lf 7748542329347709157414) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 99517413531813) (lf 7379481348182792060968) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 1157536164438687758) (lf 44535120453701) (lf 44535120453701)) (node (lf 778321) (lf 9224119712466432475150) (lf 778321) (lf 778321)) (lf 3359055))))) (node (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 1026919682631073957) (lf 9150368779262130241576) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259970569) (lf 141296774512654) (lf 57729259970569) (lf 57729259970569)) (node (lf 729121) (lf 882783599538503694) (lf 729121) (lf 729121))) (node (node (lf 13758734475) (lf 5829873768000938803216) (lf 13758734475) (lf 13758734475)) (node (lf 131404458746023) (lf 8855419034664868462636) (lf 131404458746023) (lf 131404458746023)) (node (lf 61029271330887) (lf 882795697723179044) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040943819) (lf 6051225692985136201750) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 8855274908481676066840) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639449) (lf 8043708259921224646714) (lf 3825639449) (lf 3825639449)) (node (lf 14295916693) (lf 1157555961688080488) (lf 14295916693) (lf 14295916693)) (node (lf 138555109966004) (lf 9224263834251578359834) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 837756402579759242) (lf 6862963501421172195358) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325151) (lf 9372081014206750490710) (lf 17114325151) (lf 17114325151)) (node (lf 121510733373595) (lf 8781532959386884407304) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114718431) (lf 8560235097389424853030) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531660455) (lf 7600959370658021179432) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107132035209) (lf 945844442366623764) (lf 128107132035209) (lf 128107132035209)) (node (lf 9445732885817342951584) (lf 1044913186124136462) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1171471) (lf 9371657637358869921808) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 7600959373956556062766) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491847) (lf 945847192018108454) (lf 131406606491847) (lf 131406606491847)) (node (lf 69276749652046) (lf 7748380190965030502422) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 29688827412503) (lf 7600770212876601507868) (lf 29688827412503) (lf 29688827412503)) (node (lf 67624193450011) (lf 9150503904843137646664) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384967) (lf 639585921125171208) (lf 14564384967) (lf 14564384967)) (node (lf 139654621479094) (lf 7305658340891777351716) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 14832345237) (lf 9297942726354516951070) (lf 14832345237) (lf 14832345237)) (node (lf 2105529) (lf 141302814277665) (lf 2105529) (lf 2105529)) (node (lf 9224362949183415074970) (lf 8781695088973470040072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 8781560013969997512772) (lf 3383707) (lf 3383707)))) (node (node (node (lf 39584029343753) (lf 3383707) (lf 39584029343753) (lf 39584029343753)) (node (lf 128104984289447) (lf 9150566937645734903848) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314800843) (lf 909815645481811990) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257863) (lf 6125057704176870785044) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 7822320286348798918672) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 9371909855430677545006) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 1044942874347372612) (lf 7583965201) (lf 7583965201)) (node (lf 140203773255855) (lf 945838392368316438) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 963870386419851398) (lf 6862999529118679597084) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074909) (lf 9372026963314640552008) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 7453160220494521352200) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 891802893421166628) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550765582) (lf 9297996769550045495326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125907840344261) (lf 1157533965012746248) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 675618016679084046) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 1044943972449714246) (lf 3522845) (lf 3522845)))) (node (node (node (lf 6198790635083801870468) (lf 878297596391964716) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 12249124504285802504260) (lf 891801247240732698) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132506789404873) (lf 8781532965983954173972) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956873) (lf 5829873772398985314328) (lf 9731956873) (lf 9731956873)) (node (lf 1396149973103861782) (lf 9371864823832450269238) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 981902380739748034) (lf 1126008769299300422) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507192074417) (lf 7748380193164053757978) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822190145161560200) (lf 9150485866255372320796) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 9372081008709192351820) (lf 4228341791) (lf 4228341791)) (node (lf 51133398212635) (lf 7453223270889304653832) (lf 51133398212635) (lf 51133398212635)) (node (lf 1135045110511911098) (lf 9224443983734231646244) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1319071) (lf 9298140884738121613342) (lf 1319071) (lf 1319071)) (node (lf 5771952199) (lf 725164211931660302) (lf 5771952199) (lf 5771952199)) (node (lf 14967070935) (lf 8560027918612425900046) (lf 14967070935) (lf 14967070935)) (lf 3408193)))) (node (node (node (node (lf 106661890015364) (lf 3539291) (lf 106661890015364) (lf 106661890015364)) (node (lf 1368103) (lf 9371756729744811786280) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 1157562552718147598) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827025) (lf 7748524301755060109326) (lf 1827025) (lf 1827025))) (node (node (lf 11611119761) (lf 6862891436130552741904) (lf 11611119761) (lf 11611119761)) (node (lf 1071961176731410598) (lf 9372026947921477763116) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858300615) (lf 1157540563961659428) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 693636813235109910) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136348821) (lf 9371864807339775852568) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 8043735281518988918842) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 137449758998636) (lf 14832804037) (lf 14832804037)) (node (lf 1135043460841767092) (lf 8781559990880253329434) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 981886983952621706) (lf 8855211861385427648542) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 499761) (lf 9298276025712291807322) (lf 499761) (lf 499761)) (node (lf 122610245066907) (lf 891787500258377736) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056893) (lf 1044926380263669798) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 9298059825442386935848) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 141297177165844) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925351) (lf 1125977980356362254) (lf 1925351) (lf 1925351))) (node (node (lf 43433863667727) (lf 8043555114444149587984) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686383) (lf 9371846805035894243374) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297862) (lf 141298385125414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735787) (lf 7305793441184017317910) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 87421443301511) (lf 8855148809891132719132) (lf 87421443301511) (lf 87421443301511)) (node (lf 16845873339) (lf 9150512912042392404040) (lf 16845873339) (lf 16845873339)) (node (lf 14967038163) (lf 6051198663690790535176) (lf 14967038163) (lf 14967038163)) (node (lf 1693423836756508760) (lf 747687705345048612) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 34636696870935) (lf 8043591150937750011934) (lf 34636696870935) (lf 34636696870935)) (node (lf 9445588753034933305504) (lf 725157614459142152) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369947) (lf 9224443968341068857352) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 9224317900536851087428) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289417) (lf 9298239969427482083368) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634058123378647646346) (lf 88520753250326) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911015) (lf 7748371182666264117268) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 9298077826646756917264) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515701) (lf 9372026949020989390894) (lf 1515701) (lf 1515701)) (node (lf 14027448465) (lf 1071964474259128388) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762365821102) (lf 6125057707475405668378) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 48929945346057) (lf 9371765730346996776988) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107741) (lf 8855365009061525962828) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 6125012661583527231496) (lf 14564384981) (lf 14564384981)) (node (lf 8255135803) (lf 8560199067492894195748) (lf 8255135803) (lf 8255135803))) (node (node (lf 122606218076303) (lf 8043699237328807100446) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747289221) (lf 945844441561317384) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832738461) (lf 7305604285601620901902) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 8560235117180634153034) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7379454317793767399558) (lf 1144026468625399884) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103365905588388) (lf 8855337969871575646252) (lf 103365905588388) (lf 103365905588388)) (node (lf 13758980293) (lf 945844442769276954) (lf 13758980293) (lf 13758980293)) (node (lf 128108474212521) (lf 891794097328144404) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11879456905) (lf 6198817661073102192664) (lf 11879456905) (lf 11879456905)) (node (lf 1515703) (lf 9371927874227233570870) (lf 1515703) (lf 1515703)) (node (lf 1744981) (lf 1044946175029739594) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 7305793443383040573466) (lf 1007699) (lf 1007699))) (node (node (lf 50031738724379) (lf 8043735265026314502172) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 9298239990318203011150) (lf 4228243487) (lf 4228243487)) (node (lf 52232909840411) (lf 8781388844198808289288) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020102025499227553852) (lf 8560172046994641551398) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1351717) (lf 9372080983420424912926) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 747686058359308302) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967038159) (lf 7231871352502177021966) (lf 14967038159) (lf 14967038159)) (lf 3522881)))) (node (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 3624206375) (lf 9371765736944066543656) (lf 3624206375) (lf 3624206375)) (node (lf 128107132035271) (lf 1157515274120101908) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810641) (lf 7748542316153569624078) (lf 1810641) (lf 1810641))) (node (node (lf 13758734469) (lf 7895909104260166680592) (lf 13758734469) (lf 13758734469)) (node (lf 1071961176664227982) (lf 7379535394676855488558) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858267791) (lf 1157555957124677668) (lf 114912858267791) (lf 114912858267791)) (node (lf 68177238007852) (lf 7231862349700968775702) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 954862087519273109) (lf 9372080980121890029592) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416622761) (lf 9150566947541339553850) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587207) (lf 5682236760618164142088) (lf 48934106587207) (lf 48934106587207)) (node (lf 16711999671) (lf 8781596019677272358938) (lf 16711999671) (lf 16711999671))) (node (node (lf 10478020867438799962132) (lf 6862972508620426952734) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564833) (lf 9372063014101892137072) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 909801898767892488) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 7748524331441874059332) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 9371864816135868874792) (lf 57727112241161) (lf 57727112241161)) (node (lf 5235114059) (lf 725164212468531222) (lf 5235114059) (lf 5235114059)) (node (lf 1908965) (lf 8559964871516177481748) (lf 1908965) (lf 1908965))) (node (node (lf 42884040736783) (lf 6862999522521609830416) (lf 42884040736783) (lf 42884040736783)) (node (lf 11879653521) (lf 7896134300734210031662) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 1157562554328760358) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735727) (lf 8781532967083465801750) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782161559) (lf 6862945485923151052828) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001528610971) (lf 9150548940839411433544) (lf 138001528610971) (lf 138001528610971)) (node (lf 14430134423) (lf 7748299118475156291592) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070709319761976) (lf 7453367401470543560740) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 52231030431771) (lf 9371765731446508404766) (lf 52231030431771) (lf 52231030431771)) (node (lf 1728707) (lf 725162012505718792) (lf 1728707) (lf 1728707)) (node (lf 6241820701) (lf 8559955861018387841038) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 1071964470836559940) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111943) (lf 878304192388087836) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034123400) (lf 9372080988917983051816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928820162635) (lf 1125988427595989014) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908841) (lf 9224110708565712601108) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574581174406) (lf 8043744265628499492880) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1482917) (lf 9371765743541136310324) (lf 1482917) (lf 1482917)) (node (lf 16174948553) (lf 1157536168196784198) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 7748371185964799000602) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84122774184073) (lf 7822257242551085383708) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091067) (lf 9150566957436944203852) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 7748326140072920563720) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 945846088949710884) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8191210140627843104918) (lf 8043708244528061857822) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 141296371859464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604059) (lf 693632415188598798) (lf 8523604059) (lf 8523604059)) (node (lf 3391797) (lf 1071967769371443274) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1663115) (lf 1144046259834699888) (lf 1663115) (lf 1663115)) (node (lf 3154436111) (lf 7600977387255553949740) (lf 3154436111) (lf 3154436111)) (node (lf 990906280989769924) (lf 88521021685786) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835670185) (lf 9224281845351552991252) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 29139004497941) (lf 7379409281792660979736) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564855) (lf 9372080996614564446262) (lf 1564855) (lf 1564855)) (node (lf 12544200349672429731860) (lf 1157555959674814538) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16711983317) (lf 882790196608270362) (lf 16711983317) (lf 16711983317))) (node (node (lf 49481915793435) (lf 9371927859933582409756) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819325103) (lf 9372081009808703979598) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 7748380183268449107976) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606779068) (lf 7453376409769309945894) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2953117733) (lf 9150359772062875484200) (lf 2953117733) (lf 2953117733)) (node (lf 8486466154191170060422) (lf 891801246435426318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14966972575) (lf 8560036925811680657422) (lf 14966972575) (lf 14966972575)) (lf 3490121)))) (node (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707719) (lf 9150422822457658785832) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 891801246838079508) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105561) (lf 8560235084195285319694) (lf 2105561) (lf 2105561))) (node (node (lf 918828891648376964) (lf 7379409277394614468624) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 3288702993) (lf 8855274920576303972398) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 1157532867514368038) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 8781388851895389683734) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 30238650343447) (lf 6715326497336932417564) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 9372026955618059157562) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656897046) (lf 7305550239107557474312) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 17114521783) (lf 1071941381092376602) (lf 17114521783) (lf 17114521783))) (node (node (lf 10537361557) (lf 7895990176750040891422) (lf 10537361557) (lf 10537361557)) (node (lf 1548449) (lf 88520216551438) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675210) (lf 945830695786921992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 9224263857341322543172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 89464347826477860678582280) (lf 8855401018067335692328) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129206509478091) (lf 1157516373765963798) (lf 129206509478091) (lf 129206509478091)) (node (lf 1876133) (lf 8559982885914686996500) (lf 1876133) (lf 1876133))) (node (node (lf 96217938927759) (lf 8043618164838932889616) (lf 96217938927759) (lf 96217938927759)) (node (lf 12483739828) (lf 9298086850338686091310) (lf 12483739828) (lf 12483739828)) (node (lf 7583965261) (lf 1157536168062566468) (lf 7583965261) (lf 7583965261)) (node (lf 131407411798191) (lf 8560199059796312801302) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 819742003801809030) (lf 6862972507520915324956) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094124077) (lf 9298140907827865796680) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 5682272789415183171592) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 9224254832549881741348) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52231030431759) (lf 7896044219945569435678) (lf 52231030431759) (lf 52231030431759)) (node (lf 5100863557) (lf 1157516372826439688) (lf 5100863557) (lf 5100863557)) (node (lf 14832853205) (lf 6124994650483552600078) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 909835983628353606) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92919001391241) (lf 927848736225869854) (lf 92919001391241) (lf 92919001391241)) (node (lf 3892690988) (lf 9371729710346070769708) (lf 3892690988) (lf 3892690988)) (node (lf 59928820162629) (lf 747686059164614682) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 747678909252026388) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035244966473436872712) (lf 9372026932528314974224) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1499191) (lf 8043618185729653817398) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 1157552660871446598) (lf 6107603027) (lf 6107603027)) (node (lf 111225898279995991998988336) (lf 9224110711864247484442) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 119309428007049) (lf 9150422815860589019164) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 9298239989218691383372) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 9224065665972369047560) (lf 14564270233) (lf 14564270233)) (node (lf 138004481663163) (lf 8781695104366632828964) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270367) (lf 8043735266125826129950) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 725160913396727822) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 7231862345302922264590) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 1126015363751706706) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11611021451) (lf 5829855753602429288464) (lf 11611021451) (lf 11611021451)) (node (lf 91277957943850287122137102) (lf 9371864818334892130348) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 1125988427864424474) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150634525732254580904) (lf 9224416953340374351892) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 28589181566997) (lf 7379508360984463310872) (lf 28589181566997) (lf 28589181566997)) (node (lf 12819292327) (lf 8043699252721969889338) (lf 12819292327) (lf 12819292327)) (node (lf 121510330785989) (lf 1071972170840522834) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980418741) (lf 7748524308352129875994) (lf 16980418741) (lf 16980418741))) (node (node (lf 120407060603019) (lf 6862945487022662680606) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819292319) (lf 9372081013107238862932) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439179) (lf 7453367386077380771848) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002893577273406) (lf 8560199068592405823526) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 125905692598437) (lf 7600842277067709333544) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964805) (lf 945844441963970574) (lf 48933166964805) (lf 48933166964805)) (node (lf 761945) (lf 7305793436785970806798) (lf 761945) (lf 761945)) (lf 3457359))))) (node (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 1026915284316102788) (lf 9297942731852075089960) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 99135754527527676485877828) (lf 1071945231530573838) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 106390194915959185433296928) (lf 8781532962685419290638) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 10537279621) (lf 6346382602065745772560) (lf 10537279621) (lf 10537279621)) (node (lf 131403384938639) (lf 9298140892434703007788) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 1157532867380150308) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846250187) (lf 7305604289999667413014) (lf 16846250187) (lf 16846250187))) (node (node (lf 99516071190661) (lf 7822320290746845429784) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639541) (lf 8855364999165921312826) (lf 8120639541) (lf 8120639541)) (node (lf 14564368581) (lf 1126027460996972648) (lf 14564368581) (lf 14564368581)) (node (lf 138555109834932) (lf 7748542322750639390746) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 981871590655615114) (lf 7527046288075924013086) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 516157) (lf 9150666044325327929434) (lf 516157) (lf 516157)) (node (lf 138003542139035) (lf 9224254817156718952456) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881521099197104318) (lf 945847188461338662) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 1035923583082487942) (lf 7896107275837910876200) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107668906121) (lf 1044923634168954900) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892581) (lf 8781695092272004923406) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 6346436645261274316816) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702701) (lf 7896107279136445759534) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 1157540564095877158) (lf 122609439662223) (lf 122609439662223)) (node (lf 69276749652014) (lf 747680008763654166) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 47281013456919) (lf 7822131141761518780444) (lf 47281013456919) (lf 47281013456919)) (node (lf 8254873627) (lf 9298077857433082495048) (lf 8254873627) (lf 8254873627)) (node (lf 119311441649815) (lf 8781289765007005958152) (lf 119311441649815) (lf 119311441649815)) (node (lf 136354878636214) (lf 7453232293481722200100) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 8117414157133615939732) (lf 9371729702649489375262) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1450145) (lf 17247862817) (lf 1450145) (lf 1450145)) (node (lf 9224371956382669815962) (lf 9224416946743304585224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375377) (lf 8560235113882099269700) (lf 3375377) (lf 3375377)))) (node (node (node (lf 39585103085577) (lf 3408255) (lf 39585103085577) (lf 39585103085577)) (node (lf 128105521160359) (lf 9298140890235679752232) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058124478226456770) (lf 1157536164975558678) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15638257831) (lf 7231862348601457147924) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955783) (lf 7896107262643771342864) (lf 113810124955783) (lf 113810124955783)) (node (lf 1387141674337476628) (lf 9371927869829187059758) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14027448525) (lf 1157552660737228868) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762366017742) (lf 1044917584170647574) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253401) (lf 8043591149838238384156) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 9298276015816687157320) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 8559964864919107715080) (lf 8120901705) (lf 8120901705)) (node (lf 8523833435) (lf 8781541981979301953572) (lf 8523833435) (lf 8523833435))) (node (node (lf 87421577519247) (lf 9371783745845017919518) (lf 87421577519247) (lf 87421577519247)) (node (lf 112713432342661) (lf 909801896485855240) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353237) (lf 6051225688587089690638) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 8781695123058330501190) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379382255801213173892) (lf 1144021519950659638) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703013) (lf 8855274919476792344620) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082885) (lf 1157533966220705818) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 9224254823753788719124) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11879456911) (lf 6862891440528599253016) (lf 11879456911) (lf 11879456911)) (node (lf 1396149973036613654) (lf 9371873831031705026614) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 117661972979906) (lf 1157562556476244038) (lf 117661972979906) (lf 117661972979906)) (node (lf 132507191877809) (lf 747682207786909722) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 9371846795140289593372) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 8043744299713359953998) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978075) (lf 7748371176069194350600) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052309766652090) (lf 7305793449980110340134) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1319069) (lf 9371927861033094037534) (lf 1319069) (lf 1319069)) (node (lf 5772001351) (lf 1157509776159227918) (lf 5772001351) (lf 5772001351)) (node (lf 14967070927) (lf 738668411462385678) (lf 14967070927) (lf 14967070927)) (lf 3440961)))) (node (node (node (node (lf 1122437) (lf 3375457) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 7379517376979811090472) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 725162013311025172) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105567) (lf 8560181040999756775438) (lf 2105567) (lf 2105567))) (node (node (lf 13758603409) (lf 7379400270195359711248) (lf 13758603409) (lf 13758603409)) (node (lf 1071953480082833550) (lf 9298276000423524368428) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405666967755) (lf 1044925284308811812) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 8781343815899115896854) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283269) (lf 8043744270026546003992) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 8043744288718243676218) (lf 12416639157) (lf 12416639157)) (node (lf 14295802005) (lf 141304022384748) (lf 14295802005) (lf 14295802005)) (node (lf 17114800343) (lf 9224281848650087874586) (lf 17114800343) (lf 17114800343))) (node (node (lf 1286173) (lf 9297933719155262193694) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 9372063002007264231514) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 8781541966586139164680) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056889) (lf 8781695105466144456742) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 9371846801737359360040) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 1071945231933227028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892547) (lf 6124994653782087483412) (lf 1892547) (lf 1892547))) (node (node (lf 25290780835855) (lf 9297933711458680799248) (lf 25290780835855) (lf 25290780835855)) (node (lf 11879686313) (lf 7600977388355065577518) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 1071947981584711718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090799) (lf 7748515298953851863062) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985504407) (lf 9150296715071022415900) (lf 100615985504407) (lf 100615985504407)) (node (lf 138001394393243) (lf 9371873840927309676616) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976631447) (lf 6124985639985762959368) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693423836756508728) (lf 8781397866791225835556) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 52228882915351) (lf 8855247890182446678046) (lf 52228882915351) (lf 52228882915351)) (node (lf 1614019) (lf 1157503178686709768) (lf 1614019) (lf 1614019)) (node (lf 6241869853) (lf 6051198666989325418510) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 1044942872938086468) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110510650499207) (lf 878288798419763216) (lf 110510650499207) (lf 110510650499207)) (node (lf 6789194545579406164104) (lf 9372026945722454507560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058124478159274122) (lf 141297311383574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892551) (lf 8560027921910960783380) (lf 1892551) (lf 1892551))) (node (node (lf 7600770206283894702214) (lf 9371864802941729341456) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685058197) (lf 9298276001523035996206) (lf 12685058197) (lf 12685058197)) (node (lf 14027432137) (lf 1157555959272161348) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762097385646) (lf 7231862351899992031258) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84628054252200188107210772) (lf 7379535384781250838556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 9298086866831360507980) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 7231817306008113594376) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140459) (lf 8781559996377811468324) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 122606218043535) (lf 8855355976573503766558) (lf 122606218043535) (lf 122606218043535)) (node (lf 125907840311429) (lf 1044923633363648520) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353181) (lf 7453178238191565750286) (lf 16980353181) (lf 16980353181)) (node (lf 3408169) (lf 945866979670638666) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7379454317793767399556) (lf 981901280086278228) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1433647) (lf 9150485875051465343020) (lf 1433647) (lf 1433647)) (node (lf 14832738507) (lf 1157540563290570778) (lf 14832738507) (lf 14832738507)) (node (lf 136905372803273) (lf 8781541973183208931348) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114910844559497) (lf 6346391613663047041048) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639143) (lf 9150666024534118629430) (lf 12416639143) (lf 12416639143)) (node (lf 51132995625029) (lf 1157552661139882058) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582629) (lf 7453367395972985421850) (lf 16980582629) (lf 16980582629))) (node (node (lf 50031738740763) (lf 8855419025868775440412) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 9372026966613175435342) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195803) (lf 9224110701968642834440) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025499227422780) (lf 882796793678037030) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 29140078370853) (lf 6420241649148895789096) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393151111) (lf 1157516373229092878) (lf 118211393151111) (lf 118211393151111)) (node (lf 17114587351) (lf 7305658328797149446158) (lf 17114587351) (lf 17114587351)) (lf 3547567)))) (node (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 3624255527) (lf 7379535391378320605224) (lf 3624255527) (lf 3624255527)) (node (lf 114912455614601) (lf 747686058761961492) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105565) (lf 8560199055398266290190) (lf 2105565) (lf 2105565))) (node (node (lf 13758734493) (lf 8043483056850111528976) (lf 13758734493) (lf 13758734493)) (node (lf 3288719377) (lf 7527109347266800336942) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967695) (lf 1125990077601628196) (lf 131405666967695) (lf 131405666967695)) (node (lf 61579966644268) (lf 7305649325995941199894) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 954862087250813060) (lf 6346391615862070296604) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622745) (lf 9298140900131284402234) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 6051171642093026263048) (lf 48934106587159) (lf 48934106587159)) (node (lf 16711868599) (lf 1044919783193903130) (lf 16711868599) (lf 16711868599))) (node (node (lf 10478164982626875818004) (lf 7379481342685233922078) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 2105535) (lf 9372081028500401651824) (lf 2105535) (lf 2105535)) (node (lf 120410684874907) (lf 8781559980984648679432) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 8560181070686570725444) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 8855364989270316662824) (lf 26940786647049) (lf 26940786647049)) (node (lf 6040420427) (lf 1157509776696098838) (lf 6040420427) (lf 6040420427)) (node (lf 15638241477) (lf 9224047658170929299476) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 9371765723749927010320) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174686377) (lf 8043708253324154880046) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 891820489163980868) (lf 7583965263) (lf 7583965263)) (node (lf 132507191861423) (lf 9224254824853300346902) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 100615985488007) (lf 7379454319987958022172) (lf 100615985488007) (lf 100615985488007)) (node (lf 16845856923) (lf 9298122893429356281928) (lf 16845856923) (lf 16845856923)) (node (lf 14967038151) (lf 8559955857719852957704) (lf 14967038151) (lf 14967038151)) (node (lf 2040041) (lf 7748515306650433257508) (lf 2040041) (lf 2040041))) (node (node (lf 34636696838159) (lf 7379535385880762466334) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 725164211529007112) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 666610817424326670) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 1126007667170312260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 84122371432581) (lf 981891931620196380) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034107016) (lf 7600842279266732589100) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 51132458688581) (lf 1157562553255018518) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642313) (lf 7231871355800711905300) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842271574514024582) (lf 8855419019271705673744) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482901) (lf 8043618184630142189620) (lf 1482901) (lf 1482901)) (node (lf 14027399313) (lf 945864784204152902) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946257) (lf 8560027925209495666714) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094462601) (lf 7896044218846057807900) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 9298140910026889052236) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 8559982879317617229832) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791643) (lf 8781596025174830497828) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 8191210140627843104910) (lf 8855364983772758523934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 1157555955245629448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087583) (lf 8781343811501069385742) (lf 6376087583) (lf 6376087583)) (node (lf 3424565) (lf 1044950569519480914) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10403045515) (lf 1135043458626453624) (lf 10403045515) (lf 10403045515)) (node (lf 7449468967) (lf 8043699245025388494892) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 141297579819034) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 8560235087493820203028) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46731190542357) (lf 8043492068447412797464) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282290327) (lf 7527172404258653405242) (lf 12282290327) (lf 12282290327)) (node (lf 12544200349672429617172) (lf 1157562556744679498) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16711983285) (lf 8781532969282489057306) (lf 16711983285) (lf 16711983285))) (node (node (lf 49481915809819) (lf 9372026939125384740892) (lf 49481915809819) (lf 49481915809819)) (node (lf 12819325087) (lf 9298239993616737894484) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 8560036922513145774088) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 7748524314949199642662) (lf 2089087) (lf 2089087))) (node (node (lf 3489988645) (lf 9371720700947792756776) (lf 3489988645) (lf 3489988645)) (node (lf 8486466157489704943750) (lf 1157533965415399438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17114587295) (lf 747675610717143054) (lf 17114587295) (lf 17114587295)) (lf 3391821)))) (node (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774343) (lf 9297996775047603634216) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035269) (lf 909808493555621908) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 945833994321805326) (lf 1777825) (lf 1777825))) (node (node (lf 918828892453732490) (lf 8043492064049366286352) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 7583703085) (lf 9150422825756193669166) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491851) (lf 1157533967026012198) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574767) (lf 9224110709665224228886) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836387863) (lf 6862900449926877265948) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 9298276008120105762874) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 7453124191697502322696) (lf 119311441748167) (lf 119311441748167)) (node (lf 15503909047) (lf 1125984577426128922) (lf 15503909047) (lf 15503909047))) (node (node (lf 12684861595) (lf 8043564129339985739806) (lf 12684861595) (lf 12684861595)) (node (lf 2105533) (lf 88520619204628) (lf 2105533) (lf 2105533)) (node (lf 8191345281055680184474) (lf 8781596009781667708936) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 7748542345840383574084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 9150548923247225389096) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813212455051) (lf 882794047717539862) (lf 113813212455051) (lf 113813212455051)) (node (lf 15369543845) (lf 693635713723482132) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124972175) (lf 9297996761853464100880) (lf 113810124972175) (lf 113810124972175)) (node (lf 1491124) (lf 9371873826633658515502) (lf 1491124) (lf 1491124)) (node (lf 5436448785) (lf 945863684692525124) (lf 5436448785) (lf 5436448785)) (node (lf 140203773452495) (lf 909809595349286934) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 963857191877664902) (lf 7379481341585722294300) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124061) (lf 9371927884122838220872) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 6051207670890045292552) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 7453376408669798318116) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664234464075638292494) (lf 8043618172535514284062) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 5637734469) (lf 882794046778015752) (lf 5637734469) (lf 5637734469)) (node (lf 14832853197) (lf 7231799294908138962958) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 8560235114981610897478) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110511187435657) (lf 981891931754414110) (lf 110511187435657) (lf 110511187435657)) (node (lf 376876) (lf 9371765739143089799212) (lf 376876) (lf 376876)) (node (lf 59929625468997) (lf 1157516374034399258) (lf 59929625468997) (lf 59929625468997)) (node (lf 65978214719560) (lf 8781397857995132813332) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 10035389090458612408334) (lf 9298275985030361579536) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 31339772698647) (lf 8855337975369133785142) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619411) (lf 141300532609094) (lf 6107619411) (lf 6107619411)) (node (lf 111225898279995991730552880) (lf 7231871359099246788634) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6789122479188201341064) (lf 9297996768450533867548) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091037) (lf 9372026965513663807564) (lf 16980091037) (lf 16980091037)) (node (lf 16711884953) (lf 6125057697579801018376) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663447770) (lf 9224416962136467374116) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 270365) (lf 8043744273325080887326) (lf 270365) (lf 270365)) (node (lf 47284235075655) (lf 1157506477624295438) (lf 47284235075655) (lf 47284235075655)) (node (lf 8523604047) (lf 7305649321597894688782) (lf 8523604047) (lf 8523604047)) (node (lf 3391803) (lf 1126027458379612264) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13758505099) (lf 6862873421732043227152) (lf 13758505099) (lf 13758505099)) (node (lf 131403519221927) (lf 8855364991469339918380) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 1157562553523453978) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579047833768) (lf 1071938082557493268) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46182978224149) (lf 9371765728147973521432) (lf 46182978224149) (lf 46182978224149)) (node (lf 12282290327) (lf 8855355991966666555450) (lf 12282290327) (lf 12282290327)) (node (lf 14832804051) (lf 1157555960211685458) (lf 14832804051) (lf 14832804051)) (node (lf 16980287669) (lf 8560181047596826542106) (lf 16980287669) (lf 16980287669))) (node (node (lf 120409073885339) (lf 7379454321087469649950) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 9150666042126304673878) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139091) (lf 7748515291257270468616) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186097745982) (lf 909818391442309158) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517145063557) (lf 7895990182247599030312) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 1157540562485264398) (lf 57729259987013) (lf 57729259987013)) (node (lf 761937) (lf 7453367389375915655182) (lf 761937) (lf 761937)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p34232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219c310861d07560e940b2908508562f5408480330d1a1a2c0068a5f010a2b9289cc7930f322bc43ca8af507862b943458bd50846340a89bc1670f261e5c579879915e21e5457a87890c2e0eac1cf80f3034e253439a912f10561a34345879d14be2b943d58091116e44d61529133898a038a898c097129944be1a685bb0e6a1dc4414912d907220da895c5430b661cd4894c4f5217a20a2893c2c50e0907c60f88c9090771b74052869b05211f5e3eb882d10751ee63d187b8a24b1e4c39151238c521e5c3ca912185b61c1288fc50f0e0544760b6874518fd446e57385e113691b3e1e187028d9b1b3c31686cca23318741d583a502c200940b25117866e0b0a88acd0b04ee32b2889cce708fa344a888c63d20452d563cc879716aa1a2c5c3510f80ee0632886c6490d8d442e19b8184a213192c1fb51078c42187400d800f085d44160a48048a2071e543c9875f0b323fb2880c3a9072e00d4017828aa0530ed481450ff8a660fda87ec03307ed43ee03b800ca1f31bb467f50f7855e07ec12750f58f1e14f42e8860687ef0ec41fb50e9899e43a2129c25304a9433e3078793219d43ce264800d21a20ebc21550f1872e183c0eb50ef82f60032876c78b0b521d2c303877d216a203a850c1e7214143961da853aa143170c8724253855e428412950eb83ce0d4c1b983aca1d30f0c21550e786ea430a872c5e70c4927261d784c90bce30544e48625087615541ec46eb8f32135437550e38436093a870c60f0c220eb286fc7990dd530562de85bf07b1304e60a8c13075943763f2838ea1a71b5435449c98992434c3124997939202ac0548996939327240538aa4a1b7093c12b8647045543661d783d6a16f42dc1c750d783f6095a3f0c7c306521e843f050d585aa095a869c40f095d43461d883eb0019433e25784b30d0a1b22866c6890c65432e0398098a1931e8c40d50c78e6643163ce882aa187086c14550c18c6a0f6285fc6850c6542f641c87fe902f1e8440b8606a177182c25750b987d600da85bc7e3216b211442150b384aa00d421650b18f3620a439850af990e32141d650ad8c6e0f5a855c651045142a63298632a14f143c08950a58ca218ca851c33305e20b0a850c63d041532661a882c0992f325c64c83aca13f07a4842861d0759427641687d6a1370d5c15783aca13318fc23a415f83d2057a60cc47f07c5305e60b8c19075923b60f281e911d941fe341907ea12f0ed428084e8a12b0b5415e5093863e424616b82c0a11f1564842508d88a210d2845c2d30221422616a82bea10f07a42ae8162a10b07a40b1508383ca0ddc0e850818d06146283fc64b0c6541f61a690708a33192431945178a32145c303507b8a0a13a283cc7830c921ca283bc2f5067141d63c186d08fbb21143ee5069876a41a2839c6830c650fc61d883f08f031e2c2ef8780a0e31e342dd838f03361f94837c8390f7941b63c886df20d70e3c41088230fd141a628184e885c30ebc20883f085bf0b7c170838ea0cf18f43194805908a2012832c8450ff5418e16d820aa0c30ea41cb86850519416e0128a1d801e003250dc7990f2e287450b865714353fb63cc87950f263fb43418761063e416c364905f84de098a82ec27504c5416e3248feca0b3008c067505780e2410a5bfc7990f2e2dfa82ac1ab02ed414e3cc8797203f19dc807c3f907c5400e00a800c95df1e643cb865b0cba2bba5bfc65b0cba2dfa7f6c7950f26400c3af90030f2a1e4c7f68761063e40cc685863d201d3fb67f686170c1e407c2cf83b3200618ca828c63b0c653fb680f90030f2a1e4c3b0831f1fda3fcc67f504f8766006c23683d89fdb400c3ca87930ec2189c2b087970e0613b47f6504d84ca07e2825c0250019412613b825ea08f09ec10b501fa0061e543c98595203e1d82822c3ff07c5410e00d800ca083189c3cc87970c421874322842b0d0140e62808702a06b1e5c3ca85050e05407e18f856107520e7c80f8627206640d46859039207f408c136503d81ca008c81dc07101a140e6130861707560e7c1358c950032082c10382d3045a069c0508071181240de13a8212a06b33d42288436a0670c7c7f9503180e240aa811c7970f2a0b5438250198f321e548119018a03f0c7c7f9901ea05f322c1198ceea05700bc0064a4b8f321e5c3c98a5314961a7c502501f876a18cc67a8561203d4086072842ca03f342c21b84590c76333a801c7950f261a1c80187632042185c307859f0ac218b480f8d0b205610e280dd01b058540ae23e902d19bd407e81086170c1e167c2b086310c52407c8158436a05b1e5c3c985310e4140ae2288459199e006c814c50107b1407e31687970f26407a813c26504bd40961e18474a0471e643ca868f0d222b2a810c62d0f2e1e4c67a901f84ee4076391901b85ba085a80cca5b0d162962801c62d0f2e1e4c8018722a02f00ac0065015801e18c4809c0712023008c006500f9fe64036130900b84d63252804c0710019401e22c83c0a00b1e5c3ca8704a00718a4800c7950f2e3ffe15d87049ffb0bec29d4ffb8a6613aa7fcc68f0d222e227fbc47d07cd3fd613b8c529fe709dc1314ff184ee34127f7c47d08713fb67f5851309c13fae3cb87950f261c9439082bb0c4e1c127f4c2f91fcf19443914fe599fe09dc6534fe38c4218747f0c3e90851) (ReplayFast.packedGroup 6 0x822573c02b01e12b9631083ab0752028c050807101e12b8e1c787e715ab1e74415873094bf188430e83a9074a01548594a15806a09524dac6390f321e5c32382410cf1253629e873491ff1ef441c87b290431e7c41048b7805a03c2433c7390f261e545b286170c1e0e7c1cb83390b462c0c3a28b58907b003c006883b03f601f4034483b87520e7c13646818d02189c33f481d978a2f041ff8bd08fff1cd4205882f0fe7208c3f946db8042005412b41f187520e9412882550213004c80840bd82121e4c3cc8af10f2e2bcc05e8ae30cae151c260879515ea219c3c4861d0c2e0eac1d2839f03e218d438286db14be0a7c346834b0dc2207440f879b0f3a20dc41587710e6a16ec2d6830d129a2bb447f810d034e05940b0817d20b51b6e0f886350f2e1e543cc80bd0e0a1a041d4839f08c707ec13642a3a23200320f8c7930f322bc43cb8af3017a2b8c32b85470f2a2bd4681868d0d16297c5728091012e22dc4a682a306160c1c50a8ad503f607c2084c793017a219c084801b07af18ec1eb41098f262ba41e386170c421e4c3ca8af50f322bc405e8ae302122b9423a80750f2e2bcc32b886707520e94681868d14be024404a8097116e2534231830b061a0c1c50a88ff15aa07ec12b80510019042634583b9199502f63cb87950c4218740848039017a06ec89f842e83771e5c3ca863b0e0502f631081090072187405e842d0caa1ffc1db87930f322bc40dd8ae5097a1e5457a868b0b6e1e2423287f70ff21e6c3cf881d107a1b841c68770817b1ffc1e483b70f261e64578879515ea06ec572868b174e12f42db810900721e5c579878907520e941cb84110db6340c32c8a1504aa194c11589b508ca3f8c3fb879b0f52204440e8607017a22dc152883b01bd02f63c9862107560ea407880c1017a446a3ffcae7021200e430e8621085626d43ff4ae7821200e430e862108561b6c3c9879915e21e5457a81bb15ca1a2c30b83ab074a30b40b2851111fe05246278533028526d636d87930f322bc43ca8af503762b943458109007218841d583a900e601c48788c7701e230144da88b7035602a46278ae707d205123ffc10900721874310842b22661b6e3c9879915e21e5457a81bb15ca1a2c08480390c1e0eac1d483a5073e0e5c017803307da076484f8c4f15d626d408f88fe8377042401c87990f2e188430e81bb0db60f0c21790410e1b18d433c46db8f261e64578879715e606ec50a86590616042401c879515ea219c3c486210c3a185c1d583a515d2150c2d9873510521e6c3ff86db0d1a297c04888b7007623fc0b2908501e613dc1db8475085601d404a803300191b6e3c9879715e61e6457881bb142a196468183c78c6a44e20ddc10900721e4c43387970f2a188430e83ab07520e940dd91370caa10bc216825704aa0f0c1e283c7006a2ba438682db185a059447f80f70db544de0dd8d030cda44dc89cc7970f2a1c0a89bc1bb08a20fe427683c30776332a899c79310ce44c600b800c8377042401c87930f322bc43ca8af50c42187430b868d2282297c04888b7037611d4217842b00ea025404b8655129a0a8c7f1c7930f2e2bcc433853d15d60fb400642a38f2a1e4c57a834d0b761e6457884c5054a078c3cb8af30f120eac15144638f2a1e4c57a834d0b761e6457884c5054a078c3cb8af30f120eac2a182a38e6a20a4415879b0f3a1ef43d588130332037c30381670366029487889b483771e4c3cc8af10f2a2bd43468a5f2282042401c879715e61e2430e83ab074a0edc1e18ae90a8616cc0dd86550e6a20a43cd87ff09ee03cc0b288ff01ee44c20ddc7950f262bd41e18797078a1e64578810900721a3452f83a9074a44cc12b41098f261e5c579879915e21e5457a86210c3a0ea41d281090caa196450a81bb17aa10bc12b868d0d1618fc52f8ae503f60f0c38641bb8f261e64578879715e6042432c8a150caa1e5457a87890546018c03088ff116e07842a584c503762b942db868b01c61ea43d687af0f361e7c3d087f7102a209423284630c0e1b741db848115ce3f8c39241bb8f261e64578879715e6042432c8a1500c222dc03188ff00b6015489d82a3037544ce0fd870c83771e4c3cc8af1098a1e5c579854b03c2219c07187a90f561eb43cd879d0f3e1ef43da87e9102a05440dd86db929a020c00641bb82361e543c98af50f12183c1d583970b760d343038199071e06ec0b381d5136904263c9879715e61e64578879515ea219c310861d0c2e0eac1d286db0d1a1a2c52f8ae5228244f489c847500ea024404b88b7129a078c15285bb069a44cc3d4879b0f7a06640cd80f3226e152c47f810920b605828a0c7930f322bc43ca8af50d162b943468a5f0f2e2bcc433861d07560e94185830d060e44ec50a88ff15aa43dc0b29085020e00c4042800ca27b1e5c3ca913d17a244fe31a8702a27b1e4c3cb8af315d2150c3ca8af50f121cd4415879d0f561e6457886db0d162b943468a5f054644ce04888b703c644ca36dc7930f2e2bcc5ea913b1a06107466f83f90db614f41f2513b86160c3450a806311fd1b6e5ea8d03083a1e4c3cc8af105461b6c40f879d10561e5c57987890e691b6e3c9879915e21e24310860f0dc21b6c25b84c50d362b9c45b80e509650a8e15182a5142a018445b41098f261e64578879515ea)) (q (ReplayFast.packedGroup 6 0xa6c1c7836d06d20d9456680bd163a0a2c10682bb047607bc56c41bd8f261e5c3cc8b9500c601745a288dd053a06f23d4c7950f261e645cb85bb03ba2ca43de879b0f5201c401c83a9073e0e5c03e808511ba022425f80e3052e0a845668a4f051608fc13641bd8f321e4c3ca8b970b76130c3c4854703be204430385dd17021f943d4834d0c3a0e9407180df007200f40de8911071e42141818135017944ce3de8b28a25f20c4891c8190f6d446e88d912107fe3fc67f88ca8a243327c13b8ce2a237333c13b8c9c9737196c5cd50d78f321e4c32682870d91430666e8cef08fa34125c1c7990f2e1e4c5ca8b4916e62e0c56883dd0d42338a859c02d0019410617f872296530d340cd481d9652207465c8403198d2e9e33b80550cf1233e3cc8793174e195c4674ba78f321e4c5d38b44a0230ea41d290d695ab196456a50098c0e037c61688149fc728344074c2d8f3e1eb2096c61d0c1e0eac1d28397025a421401181d896c71f1c0e14a0d908a1f1a4fbc01f07b11f5e00f90c08ee31e5c3c98b62858f0b1c1a1c2d7060f0be415f42c781e602243cb87950f261e241d483a522220b5c579883b0c6a0a7c1288d03195a324c1198a5314aa28344fb85b706860c1c3b887d7058d2f0603990f096c714e43904b518c6a2bca59cc15502852ca640e84051651259e30e862108561e643cb87950c6a1a0489089d2853f1e643ca8793053e259c5cb4af38f2e1e5416b8704945f13b41df491390762a42467c65d149d22de52a865715e5094e04487930c4218741d483a5119e094c45b8b3916c610bc0828913006a0954581868b1a06332c5ea8cad046a101451749138012233c45b8b6304a6041459c808907520e94489825704aa087c89190669227188430e842f0f262c0c489868b16a2340c5d3c659145d04163cb8795020a040c3834b9b807e2f425b1c3c704a52ce63ca87930c4218741d583a9074a2ce4017803301e242144718915078e2d7e3ca87930f2e2e643cc8b970c4218742178b4b0cae00f45e84b398f2a1e4c3cb8b990f322e5c310861d08560f1c5a88b4a916f00a401288b714fb189c3cb87950f26187430782d70e0e1414470c53b0e4122de12987970f2a1c14086870284a7233c04487990f2e1e543c98253172e2e644bc84bd03be16e445b8029004a008c4708a550616196453e81b98f2a1e4c3078397075607644f6879717321e24310861d0852300c6638cdd18962d2c0dc83fd15db181c39a90c5102529f647088b70f3200043cb868100a60b5c08849678d1e2a42470c8b711c2009c003800107520e9453e825091c3000416d863d0222014410448b784a6233c3cb8795116e0b6c31e8704916f001c000809b0a7b1e543c9879717321e645cb86210c3a0eac1d488b701e2295401780b9017619642158ad30d9a2dd434086a11a09094e000825305ae0462129c8cf000202243cb87930c3a183c28282d70222094c01480250a7640143138720853f1e643c98aec84a72d6400087970f2a18841d583a9074a0e7c1cb909f006600ac099813101e202f414f861d0c4210ac3cb8793074a094c29e8b4914a6238401f881c8a7b1874310842b0f321e4c181853d103a2d44527803f11b914f63cc87930f122d14517896716721a2c32c853d225d2d661d483a5073e0e5c0138031213d2d4632b881d198e2ca62008cdc92271e643cb861d0c4210ac34087931692244c529804110392c0e3cc87970d021e4c5ca8911149e2d1432e8af380822f42576c68b0d222a3253ec8b701360f1e31a87970f2a0f1c086870493a71e643cb86210c3a0ea41d2824f0856191c33b48cf8a1e06ea044d1110f261e645af879516ca0224346883b14f922de31083ab07520e9402688b7049d21b61a382c70fab1cd43ea883910510a7e31a87048113022414f879310da1e5c3ca88cf0c6a1c0c27683c1199625ae21183d4921b1e643cb8647049219e2467c96b011244443c9886d0c2e0eac1cf890d119e0bdc006883b00e601c457281a721e204f408182be919f25ac044879310da4024467496b93a62434018802d119d24365ea911119261e4c1d483a512d5233e14f86550f321e4c5af862107520eac07888cf054a1e2426286e1103e1e74415879716c60e941cf8397213e24342a5830d0e69274e0038089053e1e4c43687970f2a187430783ab072e00a40128023189e30140ec89d30c6a06ac382870318ee0b5c151890d023a047c05e8b51057614ec51ac4e3031925ae1278cad046228d2044c96b053e19543cb879316c61e545b2879916be1e2430e83ab074a003c00b8bd517360594346890d14fa152c18680890e6a233c41982a5098a038c3d8c7a30f6125ae14f86550f2e1e4c5b1879516ca1e645af87890c3a0eac1d28039002e0594486854b061a2bb44678089010e29f44b5868d225d2bb63cb879316c60eac1d280390c3a005c0b2890d061a152c14f86550f2a2d943cc8b5f054a13145768a7d15e30e7c1d4911104d92bb63c4868d0dc2431c40f4ad580762f4214fd11110760a7a433c1ab18051db656a87aa853f44443c9879716c61e545b2879916be0ea41d28a7d0d1a340c32b8659165228d412b803900c2016c3cc879316be233c262879516ca29f43468ba706960a7c3c4809d01c601d403987a910ce1e6c41b876c95d7190c33c4ae98c7a) (ReplayFast.packedGroup 6 0x3763218676818b06f40db87930f3223740468797172a0414488830d0a9607843c4861707560e941cf8a5f0caa04d4052802d01ba2dbc25c85b7159a03144f585e1097e0e2c14e8a8d21ee2b6407a873512ee209c0d387a502ce2d8a25fc7930f32041448881e1097d16de3c98799020a24440f08297097f12fc06f40dd826a02940de8a5f0caa1e4c3cc8105122223740db8797172a0c342a581e10f12031c06489eb159a0db414b84bf01be03742fd8149038a1f1c3d288270e6912fe3c987970f322e54186854b0f12121686387aa826b1e4c3cc8105122223740de82530c3a18842158a5f0cce0ea41cb8135071a430c867438d837a1e4c3cc88dd0f2e2e5408289110a9607843ca8b970f122dbc1718acd0d9a02ac14b8c0917ee037c242847d0f5a2fec3cf846d102a02242db860685c70ea41cb90c284a7001c00087990f261e5c30783ab07520e941cb8033005e00d40ec8255049e27ac322863905c619dc5c090d1023e2dbc0548be2837b1e4c3cc88dd000e0004082891103c2293c01d82a1037a2c0c129879d0f56038c06e84b9014a2dbc868813484a700ec3c987970f322e54186854b03c21e24310861d0f6a20ac0a8811b071a094c216438d800e00043cc87930c1e0eac1cb90d1005e2dbc5d781d9015227aa0dec7930f32237452782a1020a244401d80010f2e2e54186854b03c21e24011802900de06f41a5c76d01c506f63c987990f2e188430e860f097e12e40448b6f095e12cc23684290c821c320dbc7930f322374046800700021e5c5ca810512220c342a581e10f12188430e860f036e06f425f84b9098602245b78b4521a20d2c527803b02a62ecc3db80230f4212bc418846d04a610a21a5c001000e43443ca87970c3a015452f90e90cda1c0a0dbc08d0f261e64082891107520e5c14b82a1053a2b345278a8d043606dc5d980230515094e32a8732837b1e4c3cc88dd011a1e5c5ca810512220c342a583a9074a1ecc01c803b149e06f40fdd111049d06de01c83a507521e4c3cc803b149e06f412781ed007a2d1452f86550f2e2e54186854b0f1206dc87b8ad90faa0b220dec7990f26183c1d58397005a00c410d8bdf03b22b3405389ea836f1e543c98799172e185c1d583a5073e0d341a3834112ee2b6458e81a721ee05e4016821b13d62f7c0538acc811b1e4c3cb8799172a0414488830d0a961e545cb8875074a03cc0db838d069a0d1c1a5897715b22a340868097011a022446e84bf0f6600e401e803b168a293c52f90f703f61f5c336803513a506de07987930f2e1e645ca810512220c342a58795172e1e241d581bd0bfe16ec2db89770112067404b808f151a237414e825321e227ac0db87350caa1ecc01e803b168a297c52747b383c2054c07183c78f6a20b43d541b783c220ac418879d0f421eac3f387b701be0e3c0db814e84a700bc011802d078e1b0a0dec7930f2e1e645ca810512220c342a58789037a094c0178023005a1b0c32a873501e61e4c3cb8799172a0414488830d0a9607843ca8b970f12187430783ab072e20a4418879b0f421ef43db8b29029e25dc0ce81d513d6047c5c0853b09b244ac4368b79021a2b62361c6210c3a0ea41d28255085a2c0a181c63b08e9094e3c987990c1e06f41cb83ab03b227ac0798797172a0414488830d0a9607843ca8b970f12094c1818b81023e2f8c0a787b30f6a1e6c3ce91330fce25dc0ce8097011e30dc54688dd03620a741c743038f261e643078397075607644f580f30f2e2e540828911061a152c3c4861d05c614ec26c85050e6244a45bc42e38f321e4c31083ab07520fbc01483ed16de03c45a288dd007a02a45d741bd81e61e4c3cb8799172a0414488830d0a9607843ca8b970f12188430e860f07560ea41d2811b006200940158033029e03c43d987b511ba1e6c3ce87bd0fee1f9c4098b2912ee067487889eb026a181c2eb85e10bba2e2c5b78b81095e12cc21d813b0862022405e846106d20edc1c7842b052e2d145818acd103a093c36186390ced04d63c987990c420ea41d580f111ba187430784b9098612fc5b78b45011212bc236842a820b1e4c3cb8105026a04c40998724826b08ec082811b0f321e4c43a87970f2a185c30783ab07520e5c006807100e601d40de90f112ee27ac17180bd026a2e042ee830302d605a45c58b1d0b460aec7f6875d05ee1c141458bef0c4e2b3436487a984f232c2181c7950f261e645cb834d0b76077c3c4839f072e06643dd87c30f4a1e843e3883f03821dbc1b2873906722c72171c7950f261e645cb834d0b76077c3c486170c1e0da417181990f761f0c3d287a10f8e20fc0e0876f0bae1ce42d18b8a85c70da43c987970f322e541818795172e0d342dd87890c2e183c0b58b8b0b461ce47f6876f05c620d414dc8450fb108ee30e83ab074a005c0078164820b0ea41d2839f072e041484f41bd8c2e0eac1cf807301060b1c0d34105801e1e643c98795172e21d43cb8b950c3a0eac1d2816101e60414006805100a604b40258023149e1a0446789eb11ba0c2c5d28c4b18060a840db81ab20fa31cc0ce8976820b0eac1d2861d02c203cc3c987990c1e0e5c03881d913d606f40828976837b077403880390f2a1e4c3cc8b970f2e2e543c483a9072e16ec1a68b290f7a1e6c3e787e50f522a340de8a4f0616))) (q (q (ReplayFast.packedGroup 6 0x188430b857908ea01d404c87950f2625e402d870115b602443cb8b99011a1f145a58657192230a40f780f514aa017448a405b8c7a18d411d87950f262df429e805a8f8b18f431a823b0f2a1e4c3cb8b99011a013c030805b14aa1c0432c8adb0f5b07bc648457984ca1e543c98797173202345b28ae501461a3c68186570cb22d2c0308a5484771e543c98797173202341d483a5220e08ec0078b4b122a095c45b453d8c6a18f431d87950f2615e401488750a7a238a2bcc7950f261e5c5cc80912232245418681e10c6a18ec04686210c3a10a45a5881d0982195c01280231852331c27981b880b718f43ca87970c6a18ec3c98b9910f20234310861d10760034548805b08522d2c32b80c5992209ac681405b80b61e543c9887901220e943cb870709ce13a431d86290756187430b860f0a6601d405e807302c203144f685a3122a04743b082bb15e9016e31a863b01221e543c9879717320234310861d0c2e14445be82c70cae19645a58a55085e018c0308039122a238c02a805b054a023426287950f261e5c5cc830d0a86024443c83ab0c2e0e7c3d980f712f20a7c0d342c79852331c2788cf881231e543c988790c42185c163809115e618ec23a801703a301d4006419599ba33e4625851b1709024604887950f260eac31083a9074a00044368195006a00bc014824f01e2238c43a86350fa906560ca8a7d15e5065604887950f2600044368797075618841d4802b004a00cc07888e311ba18d488f89668267041c0064091858e1e543c98879002e0214048800c825b18d42ff4091858e06543c987950122238c04b8979002e03cc1d4839f03a210c404684c503c61e543c98797173218743078b59025a27b43d68b7508762e442d785d702d6065c3dd87c5108a1fbc405881b0af243d426c8b8507de04cc29d47ad811a131415281e30f2a1e4c1d483970152178406f87a7108a1fec244869b0d420a3456941d182220b6c1364195811a1e4c3ca82c70122238c26282a5012e25e4042801701e61e5c5cc88790f120eac3078397122207440b391311286195431a87ad0f8e2dd40ca89ed025a076448a811b0fad1f1e3cc87970c42183c25884af0c820fac33b47ad875618741d28023005e00ac0b190a712cd06560f180a90bc2037c3d387ad108a208c3e387c103860e1c0ca49438f2a1e4c3cb8b99011a0eac310860f07520e941cb887511ba009c012802304a212bc0ec8a5516ea27b432c80a9180507465a881d092231e5c3ca86210c2e0b6c23a850f0e0d07463ca879310f200343ca87930f2e2e6404683ab0c42183c1d483a5072e21d446e8027004a008c12884af14aa2dd432c8c0303a202a44f648dd811a1e543c986210c3a0ea41d28257085a29545cd8b4a90eb1e543c98797173202341d5861d07520e9401a8033005209440b18a5515aa2452436c63d20c520de03991308fcf18ec3cb87950e060f3400647e58762005420983d4871b18ec1c647d989da1c0a3ebc1e1061a152c0a7912f0e691f0e40c87c28fab1e643cb86450cf11f3632986450f991f3e087800c8f9b192c6588ca90daa32b23cfc79f12ea25840b789328f3f1e7c4e3816b16311ef663d86d518e51ed61d88ffa8f4b05bc63f47a38f461f32370d06b0dc11e8604687970f262c8432c8a208f3f05b40b489e68edb1e4c3b689428f3b0c9c130479b8c961b1a3b6c7950f262b4c563911d15451c361a685bb0ede42c441b46c389c614422ffc6430c6516de29a82fb0e49023604684bf8f2e1e4c7f444858f2e44921c6c7970f2a40e214fc0730019094e41687b4820b1f9c1c740bd875601c45e0408d811a1e643c98875020a00343cc879307560ea41cb807100e6094c14590f1159a27ac05388dd00fe01f4044829f017a32b2082c799020a1e5c310861d07520e9400c800f0036093c58191070856191438642538f2a1e4c3cc8b970c2e183c1cf839700e201cc03a8bef1fda0ce42d18c0d163a1d145c5421f8c6e19da0dec6390c6506de25486cc818b311c62786210c2e310423a8459011102f63cc879307520e5c05281b6816f19e41168212811b1e4c3cc80c5037a00ac01680b901762b34366808d1fea30f2046c7930f3203140828911037a02dc4f580bb16de178405c8acd06da00bc011802d0d861954052808d0f2e2e54186854b03c21e545cb87890c2e0eac1cf811d017a1ccc41388290f4a1e6c3e387bd0386059c0d389770b7605a45948b1d01ea0aec56c41bd8f261e5c3cc8b950c420eac1d4839701e2009c027804d119e1a046018ca9036f0a2c13a8acc818b1e4c3cc879707520e5c46e81bd018a00e4011802700aa2d1426181b70caa087c56682930c8218d433b421f8f261e643cb8b95020a2444186854b03c21e2414b848501c506de3c9879911ba03143078023072e0eac01281d913d6009c1d4828b159a029c0db8bef04ee192460441b78f321e4c062802707520e5c01188dd037a01545a284c305162b340148621219e04d41c6911a826b1e643c98621219e1b32062c1bd0f261e6446e8105122218841d483a504a603145a2803d098604d40db84bf04aa207410d821f219e0e3225fc7990f2e1e4c1d483a50c8219dc314863921c61b220dbcbaf178a1e643c986210c1e12cc5eb848716dd04d600387990f2621d43cb83a9074a00b40f8824f0c72) (ReplayFast.packedGroup 6 0x13c026868080c71e543c987971732024402d9119122a0c3404386550f12152c39a882b105a207c3d581e1011a029402f88e3017202ec5698b75053212dc35086de80bf0a9426280de80bb1a84569405b810e037402e819500b6243401c86550f2a1e4c3cb8b9910f202343c483a9072e06ec48a805f00c6238c52a81e3054a131418580e30f5e003440c80710fa22094145823d0dbe09dc56941bb81ba00e404386550f2a1e4c3cb8b99011a1e240f0830d0a961cd4415882d0f5606ec89a88e283771e5c06e808700ba016c3cc806115d501760ca805b010e0374486865501221e543c98797173202343cc87890c42183c1d4839716961a0433b84c10a8e1914320805d122a019c18680e50e6a12cc149882b16ea2b4c41686a10532207c36f405d8f2a1e4c43c808d0c42183c1d483970546017403a80bd00e2238c256828b13da2dd456980a70d4230220cac00f01bb021c32a805b01221e543c9879717321e241d586210c3a185c1d483a502ca245406e819502361f5c0dd842b0faa0b1c00c824f05ee1c0c0a185330a210b1e3c98795122a21e41d5861d0c2e0e7c14f81a712f203dc5be85110a66003405e813e83771e543c9879717320eac1d280910c3a059448a854b061a021c32a87890e6a078406e882b105a204c41488390fee0edc1c681bb058e0f0c5b2808d097a1e543c988790f120eac30b860f073e0a7c0d389790b72181c23084310b3e2e442b4856d18dd0b1e3ca879310f203740dd8789010e19541d583a5012218740b289150f2e2e640ca811b0fae016c5be83d901ee25e404187e6832b0374310861d032a0b1c21581bb879206ea163c195074a021c02d83a90faa00640ffc4bf049d065606e87950f261e5c5cc83ab074a024430e8165122a0c3404386550f12152c39a882b105a204c0f0805b10f2023430b839f032a10440ff83e916ea12dc381851109c62e4400685d300e6181c0d385af12f107fe04381950c8a06e63c987970e41065606e861d010e1884307842b071a14ec3cb87930c861c8206ec797010e016c3cc80dc810f02443ca87930f2e2e6443c808d0756187430b83a5073e07fc0d38073032a06e40b28915058e2d2c32b8bd1007a238c043800c858f1e543c983ab012206541cf861703fe069c03988790477441c00641b9832a0e7c0488617075607fc0d380730f2a1e4c43c8a1c832b0e7c0488617075607fc0d3807300b61e543c98797173202343c4860f072e446448a81e1061a08ec01c8029004a008c0ec89ed032a2d2c26086570a7a30a462583b7023e047480281b9058e2e1457a84f316fa0aec51a41958476009401487950f261e5c5cc808d0c421874307842900aa0e3452a853b0cb2065211dc7930f2a024488c89150f2e2e6404683ab0c4218741d4834b1696297c2168a55005e2b5407888e283ff08ec3ca87930f2e2e6404881ff22322454186800712f202343c483ab0c1e0e5c01c8029004a008c0ec89ed08162d2c32b853d1852312c60183b701ee047c0d582c716fa2e1463984e3030d102e310861d0a2e10a211dc7930f2a02440ff9119122a000400383ab0c4218741d4823b06962d2c2168579005e03c404d434b8f261e540489119122a08ec1db879717320c340468789075618841d486570a7a30a401e814911c62b9c625423b8f2a1e4c1d586210c3a0ea42178b5f1696238c40e802f01e107fe3c9879504762b6c0488797173221e404683ab0c4218741d483a508160d2c0b2842f122a2d2c5af865711c62f44078804100e2295412b81ff00190d2e3c9879512f2077c3cb8b99011a1e2401c872d061a152c39786570cb22d2c52a806111c60a94262834a8e5f1e543c9879717321cb42a5830d007225e40ef88790f121cd441888190f6e0544007800d0f2a1e4c05e807300e227b44338c728e5b00e420587950f2625e40ef80910f2e2e6404687890756188430e83a5122a0584396842900be018c4718a55054a131432c830b01c60b1c3d7853310322e14418894c8e5b02443c987950476016c3cb8b99011a2d2c32b870309da03fc61442c78f2a1e4c30e86170a220b1c5be440b8f261e540488797173202343c483b70e5e2d2c26086570a8e1eb401c840b0fea2064418872c8f5b02343ca87930f2e2e6432b88790756188430e83a9074a05945e88915007a238c82b80f08e5f1e4c3ca823b15b625e40488797173221e404683ab0c3a0e9428b8165122a006c2bc8ae52022295456a88e300fa00322bcc05b0f2e1e5436745178f2a1e4c3cb8b990a2e0c2c1868a5500c6245228bc0390f2a1e4c3cb8b99011a1e2439789150a96145c32c8a5500c2238c398808d098a0a940ef85788a2f1e543c9879717321cbc48a854b082600e41c681df012202343c4861d0c1e30a467c873501ee20ac4188b7d105a20641e188130f6e2d940a884bd0b72046c28b853b17091cbe01c81df0f2a1e4c3cb8b99011a1e2402f806311c6295415284c50cb21cbc2bcc82b105a1eac071453d8982195c2a387fe8477016c3cb8795224d016e3ca87930c7a244c3c9879500b61c0456d863d0c6a08ec31d80910f2e2e6443c83ab0c42187430b83a9074a0e7c3d6853d034e01cc0068029004e10a412885788f5b1e543c987971732188430e83a9074a095c217857994aa233c3d6453d8c7a18d411d82650c76)) (q (ReplayFast.packedGroup 6 0x1f2e3278ce30e5e237216fc7950f262afc55e82738e7a10e2138c6430ca2193c48983a9072e0a34279862f0f321e5c7f89121122a07c43d782710b72230c34f8a3716d6197459542718c8613cc3288ff1116e32c4138827311ba0b7c38f8fea85bf13cc45b88dd0ca232c4321864f0f5e18bc0f887990f2e1e4c30e860f0e4a0afc289853b12860b7c3c0ca371472195c51242df929a2ea40b3879508f61e04421884b108a20643f187cb03860b7c0118bd7080628b44bf873d030628a216fc2c5063e13cc45b8c53175218bc3c480d7030613a427687cf186204ac080826106920b7a4a6c7970f26233c52948dd8ca232c4321864f0f5e18bc27981f10f2a0b04161871f11a6250c50d873f147623741ee8a2c92870eac30e83a5046608d464a8bd705a6008c009816100d5245668982771969244e1d48397051a1e646048c0317de2fdc13b847d15721b5460249119a12444c3cc879715762ae432b8aa491bb1e545208b7f166d234e4678b8291871e5c3c988cf16e522de01581c701ad21e6396826290eb11dc21c482b8cae28fa084ccef09e618bc817823502122f2a3fdc01300191f3628983e68f6f2e4c526865d16851ebe279862f0c421874214842d0f5b008c80147438e961d14027472d8e921d0c02745798af2185c30785a3073e0e5c19c87950c921cb467b8c6b064e1eb43d787fa8f5b0ea41cb87b68e5b193c39686490c2e183c2d1839f072e0ce43d687cc8fab342c23e8cde8f9b1e4c1d483970ca20a3454d874715451eb62b4832718ee319c23e86a90c861ef2396cd0f0c92193c68991130d521b543218d088af30e7c1cb83390c9215e430b860f0b4633dc6358cf5064e09dc2dc8ca30f5a20aa2bcc6490c2e183c2d1839f072e0ce43cc862115e21cb43ea857904ee16e441584ad0f5a1f3462f8577162515e63cc87951a1615e45328b130d1a2c5a436c62f0c4e006c1ea482b8f2a1e4c5828b0b0e7a2c223eac7990ad20964193827718ee317c32386530f5a1ef4633847d14fd1cb6578864904de0e7c1cb833909e6303468987d504ee000465a86470ca61eb4068808b0e591f5632484f30c5e30346898277216632d23e3c73b162d1cb630b860f0b461e54310861d0f8e10a439687d510ce20ac6778cd519e232f41ff8a610d222bea415c82b04c1219e3ca808916021cf457e482b8f321e5c415857716262c5457c868f0cae340a415c76d18ed1f5630e8621085233dc6848ce71a1e334c22c83ff15ed1cb630b860f0b4609643ea832718d631dc63184590e5a02223eac61d0c4210a467b8d0919ce343c669845907fe29aa3e3c4f30c5e189c310861d00360f54810809c8edb116463144f380ea1db43c9862d0f2a1d8418f84f30faa1f1c67a881f84f2098a3b6c0730ed91ffe13c90268ff71e4c0278ac70e8a2a8a3b6c0750ed91f9e16e90468f8b296434e8a568edb1f9c1cf839706720ea427980a50faa0a443e38c6b0f8a33d467b8cf104f21db4193901901062a5a3f3c4f3014a1f9c03a87c48fcf01d41cf839706720ea427980a50faa0a443e38cf501021db23ebc0750b451f5627980a500ea01ba3e3c07309e60294218806f0f8e18b43ca87930f4a3fb43af85610872120c23f8cb10ca6338a3d2c3a9014a0e5c14884310c2e183c1cf83390b461e943ea8a99160a09e42bc47d58862185c30785a30756029487884830af226fc0568a9a8f4b10c430b860f0b460eac05290f10f2a1e4c2b482790906130455f8abd156e1cfc3d247ad8c42183c3268653095913ce3d680790c4213cc30786490c9e12b23e8c38d19d51eb627987ad0f8f10c403887c58c42183c03784b089e701c427947b78ca20a323b6cc6b19ee0c9c30b860f0b461e543b68651194609dc3d7ca9b0e7a2a823b6c793011a1db43508b0a89e713cc3d6c07517f51eae1ff83bc89e701c42794735847e081a397c31f04c51cb6531874b14ed13ce3cc872d086201bc6048c0500e613cc7f68bef0c8e194c6018bf70daa11f453f826b22222faa279c43100de0e5c0398be70c2e183c1cf84f28e5b189c1d4839f207d13ce19c85a3181a13cc193857716091b7e18f82608b731a8c350808c8af331ec2bb8d128ad331ec1938d128a7b19441494517815202ac4cf44f3981211f43278bf689831e643c989db13ae1a7c4cc40bd96ae2d4c3468a7680ff02243cc8795169a1a7453a868d169d01f605e87990f2a2ae44eb8b6d014e234c03f807d169a1a4453f406f8c5a1884307806f0c9612ba25ecaa5165e1a7c59544b7932e230a232c1ab016901be3cc879307520e5c36686c70c9a0a2a036c06f000201b2230c1df01ee0c240a9440b8df618ca1f5c3b5031a13ac2f881d882c70bcc161837702790146028816286bf0d7c3ba43c9899e16fc312434b8f221b7a171c0150c6e25aa163c54f0bda132431242a3877212ec23242998056033211ec6071fc6071210fc1e30b72066a0ddc3b520f5065603a844881bb1e643cb86450822087a05cc64f205902463208678810f11b403a809a80c702ac604405d904a016e40c87ae809f1e543c98797173202343c48091010e195402d9119122a0784186854b0e6a20ac41687ab103e018c02688e3054a131436f80e30d3600f401d8b4b14aa013c5ba82e300b9013e310860f07d612ca026c7990f2e0eac31083a901e2) (q (ReplayFast.packedGroup 6 0xed427544478766111a227c3b3089d05960f4816482c307a40b0444987661122226c3b30899074e0f281d283af07940eb47878f261e1a3bac7950ee90b8e1d782e2890b015424247ed804a2ce23f1c38f0c0e43243f647dd871e0ca43ee87e2940f1f8c1c747ef871e1fbc3f64a05838e033a500c64b095200bc1fb49d380e2039404e48b7838e443a14ac077116d0a3e1478393052924364da80550f321e5c33c890d13a52386820860f00aa1e5c3c9861d11c127fe1d9812c837301540dc4905806224124fdc7970f26015439087230c3a183c7fe497984de13024a1c6ed19d5244e3cb879300aa234e3e6872091670154319467f801e0a7a2dbc7950f2622ca279c6350c65130602a87970f264072037c0550f321e5c310861d07520e94127842b0cfd0186008904a80ab19441d480550c4e0e94321902304a10156328864f13f6018402a80a509e618bc31686210c1e01bc25984c113f2183c3108055014a12cc3c983a9072e0a2c3d4882b157e1e5455e86430b6e32a2260c05500de1ea405283a9072e0a2c260406f80c227ec1d4839700aa029414587990f261904366806f195225e423b891311a6144c4a149139226406a4fdc64f07520e5c02a80a5051619243d487af0caa27ea48ac23303e91e063cc8781122a197432c8b2a922b1e643cb8b6b0cb62cb22dbc0551056018431691031a1209cc67744c18c86183c3108055014a12cc1d590f100c21e5c3c989fb0f5e341448a8c73098206ac2db8c4a93fb08d410a49fb80c2188430e838d085127e62cb844e93b71e543c985950ebd01863278060933b1e643cb89fd1576196455c49998b363fb2030c65100c1245666e84871a091ebe3cb87ae8f031e643cb87809167166c3af41078f2e2662030c0550c3a183c324864300c2144c38f853b0586041c459899d12260cdc48a499d993e121c6584915922a01542438cff12ef1bb468948b380aa1ea4052839707520a4c307862109661e643cb8ab9157627f432c894280c3015432487a9014a0e5c1d482930c1e188425986430f2e1e4c1d5872505ba0bec0ec8061042e22ca489c39f072e3fb419c48b39226327a030c0a50f321e5c3c983ab0c420ea455a8ac1158a2b0c4ce869d0152341445987cb0cae03c40308aa6905720ac4bb8ce28f5f1ebc4b08a050cae27ea4ccc7cf148a195c51449758f321e5455c868d15791ea613a87a8820f13cc31783a9074a0944083825482131e5c084897492f309d4654482b8906121c66a41098f2e04245bf882a92ef11fc67a497582122cd432c8a2692d71e5c3c9808d171e196452449678f321e540468b890e7e2c4a4a6c6ed19f124564b38ce6922309bc10b44bd8f321e4c25e48c38d1602223edc57708711f3e3cc879716762e1c32e8a428f5f1e643cb891085cf00ac461427196e62aec34f8b6a80ab1e4c316879500aa1d841d483970c92194414683371fda2fbc32486430ca2193c48a87930c5a1e543b083371fda32c464f8ca904e20b7417d871f12261f3a138c6430c9e1ebc3288ca90c5e13cc0f88057193e1e4c39c87970f121874307872504e2144c29d836b02360b9c3ed87ef109a1df42ef83e6922b1e4c31687950ec20cdc7f68cb1193e1d7c2b085951fde328a084c7990211241617b814491bb33bc8608438919f146c1f347fb88ee09bc36647cf89e618bc3cc87af03e2245402b869f02111ede3cc87970f2a1eda02ac65100a9042651e8b7f1665015e3cb8793011a233c4a6865b1691015632783a9072e19241468055021213cc317864311ba07c43d7805705ba0bec38f88d30ff61f3c87c8905122a259e3768cd8922b1f2c10b8913987a146c65347cb8f321e5c3e549058f321e4c66e8c4b19f2146c5628ac10d3a250a3e7cce718ae1f3c28d8d008ff724543768fe480af190c3d7862f09e607c41d48397051a18b43cc87970f261874307872500ae144c29d8597089e11dc3e787fb1226250c4b089051591258632c865b1555250e1f38cdc92271e543c98a09140e1cf450047fba24211dc1f347cf8f321e5c689891519ce34243e787fb12232b2450189058cba2aa246ec4f30c5e18b4310860f181a12cc22785970dda2ffa469c62f0b2e13aa02bc4f3038e00ac02b82989187071c0a247fb8d3a0f9a3e7cd09011a1b5468740558ca201523e5cac313fe196456040558f9619541cf839706721924279862f0f321e5c1d483a5051a1f3c39688c3153e2a7432c865713f22a54128825500aa1fea461c6490f96193c3e7839f072e0ce4161872d0c1e0eac17d81d50e3e18bc3cc861d074a44844698277118630f434f8b111382146c08f8ca7120a139c0b0810b0581234e6048cb10caa13cc31781f10f5e0b044a18a1a9187023436a9114908716e43cc8793160e1a7c58547cf872e0e7c19c8cb5122a406a3e5c6510c92190c6848c731fe215e6193826284e31e643cb827115de2b7c32c8ae084e31e643cb8a111426195c50741078026412a02bc62f09e600341d5861d074a0afc09e810700ae0592084c27117f619443248cf509e618bc3cc879707520e5c1468ca304ee190c3278cef03e21ebc08489fb1406195c50242718af21924279862f0c42183c1d483970c861944327828d095a244c45b827103e21ebc48882df21821f2c397864f0f321e54161871f11a61a7454e873f1595) (ReplayFast.packedGroup 6 0x11445668c0496ab1ce43cb87950c2e183c67d859d0ae22e3253dc6db07a91fee3cc879304be1fec21c483d8f2a1e5c54783a9073e118c38247d18cae1ce41fc865500aa1e5c3ca86210c2e1f446318cbd08ea0ec42028bcb00520fd441e8b6107722dec5238741171920f667887390f2e1e54346868b14f6022439e8b55148e20f438346db87520e9436d47d18dda1f4281fcc9d1fda334a819c7950f2640ca81cc233042540ce3af902d8ac210e232dc3f90f2e1e543db865b0cae2942814c20704321c8a811c4bf0519291e30b860f09c616724b5c2dd058a0afa4b3c7610ebe0cdc2cf47a192ce1e843a1896a943f00a450e49678f321e5c3ca89670e861cf458d8b1f0cb2287a4b3c79512ce408c32c8a470e7e2862811c7970f2a2e3439f8b14967b1cec59e4ce39a0a0ffc671502180aa1e643c983a9072e0a3414584a30d8d404662b8c7f08ca3032802c0550f321e4c24d86c685270ea41cb802f006a0a4a801c23304293ff613d82129ff700a41fa4ff580523fae008800c933b120c4ce4fe987d21c82568c26504c12b2e05c859c84e32b443cc87970f2609c255dcad10f2e188430784b11a022aea4a1c94319ed2a8e13b8216953b1a745654a9995321e643c98a9d15453f9602a8bc50f321e5c1d483a504a2436c20e8676953b1a7454e4fe3806a093a5fbc48308fa2fda653c82d194d340613c827717dd329e89082df19cd31be10e87228f4b1e946064c4f8f321e4c6274c6784ee084a623c23f188d2b462dc87990f2e1e4c564869d15a1318e6778cd507fe32f23a3cce719a60ffc68447418e821d1c0274bd780aa08cc11c822d1962311c5eb4c4f95061f1452e4a838b721e643c98a7f0d3e2a0a623c027044d2ab63d785b90f0112f63cc8793097a16e4554869d1559305602a8227186e30546184c379906324464a82770f5d30c66188bd104662ef2618c231047232a260ac00f00d12ffe2de85a297e701e40064be780420f525efc2ad0dd12f1601a822a978315542a683f09767006c86c4ba997e22fcc3124ba58b3213a25ccc3f90cf52e5e81982c0972b11f421a4b918be612b25c7cc4b18920eb25c5c0711b912e1e3b7912d21b92e1622c83c1086e13b42b084e8970713b42734b818b3213aa5bfc3b5053d2df61da90fa96f30d5c15383ac96eb192c1f94b7398de31b41d64b6f85661ba25b1c64716c52dae16e821496cb132c1f94b638482089a5afd0b70efd2d662028ab496a31d4c3854b4d8c4e0fca57ac42315e92a862998a1107ea13241fa84eb0832162a051caa10779027e0518003013d2d2e27484e70a3e162a5a4c47722112ce659c809a968b436459dc3f907c928ee51d83e296730d74136452b882a10642c584eb09d214ac27f8624966f18dc20883d4966b13b41e04b338c7640a2550c3f915412cbe2b0851309d5162e2bf858b0c492cb600d83d4965318ec1ea4b218a02139a58ec0e701312c661fc83f29623067c0c24b0b866e28e2584c4cb0dd12c1e3418a489607061c0f381a10c492b9601a8ae4960310341f94afb8c8a10441f94af9846207d257bc27904bd2bd600a8a0895df131c1ea4ae58c8a2b92575c275042d2b9e10781f48ffb1ff44094ae588220fd2570c26b14e92b7e1d786370c652b6e162831f05792b662b0843695ab09d412f4ad388060f92566c47f08692b1e0a48128958b05540324ac3838e0a6219ac32d05810cbe197833489a7134c0784335866a0eb2560c55f022d20a64148abfa25a1dba239c47307b12ade1be81d8956b11641de4aab84d62a42553c40107c92a9616b8a3e954329041f94a9f88b22a5e27883c0952b08b40fa4a91847207d2546c51314fb11dc1fb4a7584c207e4512c31f1449298e039904294c30a1c1134a5f84562966137825e94af09bc36986ca94ab0bdc88b4a5380e6006c527c3af001929261d79050948b205c42546938ed21b4c3494a438c7e00841ec4a4188ee10d251fc337058128f603b9016947710d41fc845107a928e6039819d031528de209802900cd28d63688a298ac221d2513c2c503f1289616282c093f311fc1f3484586ce43b2386c78d0e19077e0ef907087af0ebc1eb483980aa433a416c05520a5208e03d89f888c31514230405186360142151c5b10545206e0ef8b2890330c5484d4815855e439a399c78f0e6506660ef8198832f077c0cb419b83be066a3bec78b0ef91dfe3c5877e8ef31e2c3bc477b8f161dea398c78f0e61038e0f180e281bf078c06f415383c2054a0a7c1e1029d05460f081508edf1e343b746dd8f221b723fac8190fe91ff641187fc8ff3208c3fc4807905a201a400c82d10011fc641687f08fef20e43fb47df90721f7a405c8451015181e40d86069027205430348119026181a407c8110c0d1fae4078606871f1fac1c747e98fd20e3a510c79900aa1e4c3634a13875e415a0dfc1dd037d07060ee81c0838707740e140e183c603820e2c1dd03890d7e3ca835e810f006c04341958766065202fc1e300bd27de1d789f6942300cc87f413580aa04d23b8c0550ee1283e1d78c1494130ebc85640f183d603c20d3c1e7034d0f561d783d488970ecc22541d983ca07620eac1e503a91ba63cc86e887a70ebc1e943d9875e0f62273c3b509cd13961da84e487a30ebc1e843f587620fd21f9c3b107e513a61da84e889d7))))) (q (q (q (ReplayFast.packedGroup 6 0xeae31483ab0e8d15a636a883c87d718a41f5874713b601543cc8793143a1b242b48a98943b18a455d422184421c8a41cc62b00191e86013800c8e8f01ec2cb844c87d701bc228843b0e8e13a427683cb0756128c1e08cce87571884037843b09d610fc537862b0c5201543cc87970f260eac307839703b20fac0c3809321de0fbc41c8723044240823a3c06f0c52276c3cc86210e8e28743d080a510722aee25f9020943b01543cc8793097e408436485688f4301bc3a3843b15321e5c02a87930e4618a44ed8397073e0ce403784a30c6a1e643108839181a300c81082190f41208e4de89b1024223ca3a3ca6f0c1e0e5c0ea806f087618a44ed839f200a12746298c7b181206ac19c8d130f2a1e4c2b489bf138a087639e89c6840318f4136406f8c52276c315839f072e208c19c806e811700341f98635220d01be31d8abb05820b0c05c862913b618ac4118a210ad229bc1d4839701162b24100806f103a12f4110828c80df1e643cb863900de08743404201959218a4510856907520e7c1cb8023004e0a4468084bd040209b450e42018c7208043a387af064e31ca564c629144215a4310861d07520e7c1cb8429085618e4011826d052228766278a7b064e31dc1358c5a8117188430e808b0c6a10a2045c62b011601d450e408b8c1e0e5c0ea8629144218ac1d4839700ea112c006808b019e18d4148881d09792aee537860f072e18a4315882303aa28841d48abb10860a34148802d00f2033c225808b00192aee3148a211533342c31e900c951309ac130484390862a62541c07508da112a537c5350371288e136809894070f0c1e2913892cb02e467f4271943609c403187970f2a332c517870290d7116441a427180c619543cc87950c42187430b827113f60e3423a8429106a1a3c3488b42906b1e643ca8b230d1a2c9a138c6550c4218741388a1b08511de602a83a9073e09bc541826d188e40f4680427180c61e643cb87950ef209c45a38965168509c63cb806304e221ac4b2868b106a2c92435c7990c42185c50d847519721164591477980c61e5c3ca8705151209c43cc86210c1e0ea41cf877912ca2d0c536873b04da21ac34d847d095a2caa435c79910d60154319883516462f9c50184590d06333a4b2c0630f2e1e5438283a9073e19644b28a7108c628b24b2c7970f2a1c141d4839f0d1620d45358463144520d63108617143611d23bcc7990f2e1e545a08a6f168e1b5439d868b164a025c4b285bb069a1dbc41a90b50ef2176c1f24a898f260ea41cf805708c629ca50ac51307c909c632a827090ef0154866427184e212fc6514271890a444416e902f042907c6881896680c721dc0f8806300aa1e5c3ca87930c42183c1d48397142a0ed43198683095a12fc3908b7b051a1d8c13883371fda32c250ac1f113f5259e3ca87930c2e183c4b3487783e221da32dc4bf196907c61fc865b03e2280c50a84771511285602a87990f260fcc50a91010d9a344a544c43519ed292e16e84849407343c2288b2d10e527d601a83f483e3258450181f100c619543cb83a9074a0e7c1cb84bf22220a341368c9504a209ac5eb89f49407018c0f884bf0daa1e643cb83a9072e0a3456482770f321e5c1d4839f222209b4641826b1511258602a83b120e522a63d48c0883e312fc03183f9195a3fb41d886550f2e0ea41cb89f3051a342c88a88a912c2292c55d807703e127ce02a87990f261a0c58f86c691531e643cb83a9072e0a3488a8ac880c744440314107806614e41fa4063897e19541d483a504a2041c32e865707f201543cc87930c4227cc1f98a150f0200bc014910101e21b345018063115127ce32d8657097e19541d483a504a219743cc839f04da27cc53d810707f20e5c58f828d140630dc1359114963f01543cc879307520e5c254868305161b2253dc3a9074a0e7c1cb8d0f04d6325a523cabf101d1af6310860f0d7a030c2584107820e158402a87970f2a1e4c43b87631ffe1c8a43bc6550cb6286c3a3410790ee195432e865b07f201543cb87930e422c7c5bf874719ce2ecc2018a4717b6041c53d8451159a30340118a1296ff01543c987970e421c8c43b879513f612fc5bd8fff0ec52dee32d83f909c616645d98fed207e0ffc64f4b5580261cd258fcc6314370e344fd4a158caa015440a83f322022ab243bc0550f261e5c05c87230762197432b83f90caa1e5430b860f07520e94382863310ee1a0c2ce91110fa2041a43bc4bf0caa1e641d483a5073e0e5c1469111057609b41288a1b13e60964501481580aa0ea41d2881490e733dc22c8cd2902b0fcc0148a148cb7196c046873b10291db63b68c6a902b196c39c87990f2a185c30788150b3a21da40ac65b0caa0fe43db87950f3221cc39c80550c661a2440a872d163520563cb80550f261c8c05c83a9074a0e7c1cb8339097e0aec12882550026082c5bf9015102a04d243bc741171120f639d808c8cb70fe432a83a9074a196c39d805722221f4625f82508db71bb405c8cfa8cb7195c1fc86550f2e1e5431086170cb620f413287d10d1e2d8423a8bb30c42185c3ca879716c211d436d873900aa1e5c3ca879307520e943908723148e2e343a18b1f057612fc10582508fa3196c3cb87950cae21dc3e883f90caa01545aa80b919be18cc1ff840319962f5436d83d5202a) (ReplayFast.packedGroup 6 0xbc46180710475117e04782df0c4201bc30b8475107a18f42dc847704ba01543cc83a9074a0e7c1cb8ab105260fcc1fc845f077a42ba22fc62100de185c23a879907520e7c136826b14f1117686288108797023c2dc847704ba0b7c31e806f00aa1e643ca8ba3191615a402783cb0d3a177c1498a4d07e60fe44698cbd0f321e54310806f0c2e11d45ae845d08be1e5c5c9830b145e1e543cb879917261e245bb854311bb205c418873091a701bc31b841319de08e45e545698c7615a2461c05507e60a4c556456985be023c03786210c2e11d42b4883d8d3a230a32dc0b919d515a6047808d00de18f464586210c2e11d42dc847704ba0b7c3cc863519de196c3488a31156208e41498bcb001e15a232dc63d07520e7c136865a8f032c641df465b8c6a023412e808f00aa313c14983f3220e15a6037862b0c521e543c986170c1e1cec67b875f01720a7c2cf425d85be18f4037808f0c521e543c985690ec20c7c32d85b90f0209ac12e4781991611f4644465b8c7a0e7c1d4826d00de188430784ad05be023c3cc87950c2e196c5408b6d0daa1a3c5a784750c6e031232dc63d073e0ea4136806f0c42183c25682df011e185c32d869100fe11d41e286370f02031232dc7930f2a18a42b4875f0ac218f41cf83a904da01bc310860f095a0b7c04787990c2e29fc36a868b00fe11d431b88dc8ad318f41cf83a904da01bc310860f095a0b7c04783970ad2322c1359023189d15a631e839f075209b416f808f0f321e5432d847d222632241358569009e1a74545456980de0b7c04786350ad2430232dc63d073e0ea4136806f0c42183c25682df0f321e5432d8a7b106b2a0453f87bd8d1610d232dc74108710b7e037808f0c52188430783a9072e33c432d84ad0faa1ef48198d0f20460b7a3dec05504de09e488a8c05005a089a3a3c3f9077d1a5601a82288cb701bc31480b919f61bb44b38d0e887f18a403780b912cd025e039819d0141023e31a8d0b00de33d431086170c7618f4667847508b2023c037862912ca02e437689671a25023e6678d0b0c4218741d4839f0852338c136883514d5022e1d483a500523f8a037c06f0c5201543cc87930116401421f86c88117023c04589770c521e543c980970ebd16de28981b8887f40841d5c0550f2e1e4c470408f811601bc31480550f321e4c67f86c904de409c047806f0c52022c67f900519b233ec3ca86210c3a10fc32a863b0c7a10a46608c8d07fe09ac538408f80de18a40458cff200a336467d83a9073e10fc31d863d04da330404783ff0d160ef2047ccd919f61e64310861d087e195431d863d0852330464683ff04d629b2045c06f0756022c047863d04d632321e5c04f0f321e5454e8abc8117022c047806f0796023436a86ed087f18d467c43cb80de023c04583ab07950fae00b819d02310f2e39d86950c6a1b5467c43ab8dda022a05fc08d0d16013a045c0750f261e5431483ab0ebe01bc2278477017e12fc4fd808b196a127413b9010875701bc30b860f012e1684045c07b00de1e5c02a87930e460b7425f89fb196a022c8238c0c811718ac02a849d005e022a04bc79700aa1e4c390856100de18a43ca861d0c1e0e5c3b08999012e0c7c05f853b03aa12fc8108c5f187a41545f7849d00f200bc06b40bf80aa1e5c3c982fb0e45025e31485b6811f01bc67d86290f2a1e4c3768d0f0ebe266425f8cac80df02e4047806f08ee244c66f408f87d618a402a87970f26025c0d4808f0daa02fc03d85970e8e061c1d584bf0e460b740498b7d004618d431e8bd1192232a4065c231042902fe1f5808f017e032c34f8262819718a44ed808f017e0e5c1cf83390f260ea4027868d040229a205fc62913b60fac04786d50e5a20f413b865a811f025c0d4806f0c52276c1cf8397011e0ce405f843b01961cb4037862913b602e423b80550f2e1e4c4698ce681971e643ca83a9073e2c6c57f86910402299a05fc1a9011e13a431489db072e0e7c19c87010581023e1f5869b00de18a43cc86210c3a0ea41d2807b0b2e1d1c0c383ab09d212741e584bf2042023c06680230c6a18f4215824f103a30dc6188a2a812f0fac34d806f14de18a43cc86210c3a183c1d483a5072e287421f80970f7a07640ea80bf01961274063874716fa0f3c0078019085618d412b881d182a28aa3dec3eb0c52276c3cc879513d21ef42cb89e10e7a12fc65a827715311ef63cc879513d20e7c1cb833918fe1cfc4e04097943a0fac34d80970c6a1ef204bc43f07d61a7c36a8a730c521e5403d85970e8e061c25f9021012e2694346898294e70fac34d806f14de18a4310861d0c1e0ea41d2839703b2075405f80cb093a031c3a38b7d079e02540078019085618d4648825704d630544f7443f943a0fac34d806f14de1e4c310861d0c1e0e5c046804f0d161a34044843b087e2aec0ec81d5093a031c5be83cf012a003c2158635103a29ca55dc08d009e1a2c044868d0f260ea41cf899104da025c31c81870f792876537862913b61e4c30783a9073e0e5c0b381d506722874046804f0d1a264455d82c0943b18a44ed8397073e059c19c8a6f0c1e07541f58799075228744e082c1153209644c68abb840609b254cc7991576268250ec397073e059c19c860f03aa1e5434f86d5107a0c9c39d89c4907b342431c8a7b04bd)) (q (ReplayFast.packedGroup 6 0x22c01a8271009a01543cc87970f2603146378678811716dc09d82df009a013c02a87990f2e022c138808f174e0312045c3a9072e0a2c3cc8793006600a4045808f0606088436683ef21720422181c7af07da1f2a110cd01115104ee16f83a90002001c02786210c2e0e941038221009e000410382df07520e5c145806f04e204d409d824b1806340c66e8ff120322b3209dc0550f2e1e4c39082df006e04ec24242df809a000402780550f2e1e4c016802f0056008c138808f040e082c11682de811f013c02a87990f2e0ea41d280c5049e19e2026c04d0046013c02a87970002023c103802b005a08b4105879305bf1c8c39082d305ba144c10a83a9074a0e7c1cb8c3d177a2b1c60b42739962292c10a423b8f2629743ca8a5b00aa1e6436486cd0d0611dc21a82732032343a026c04f0002023c10380070c42185c1d483a5009a00d4110c02901e2095406e84750139023e02780550f321e5c0478221009a2fac01a91010052022c6418bbb0cf209d4648823513dd088602780550f321e5c1d483a5005a00bc0118271049e19e4648408f8002013c02a87990f2e188430e83a9074a0e7c1cb808f005a00bc015802304e242141278679085a30c45c78bd113e223ec0a4881d1852143c1eb408f809e01543cc87970c42183c1d48397009a00d401991010052022c0ec80f10cf230c44bd88a713de029c5f78af9175d013602a87970f260ea41cb804d026a0884145404d809e09c4000800700de023c6048d0510560134846809c80df12fc03740b7809e2582037c06f07520e5c14680b713e60b7a05bc06f04de328c02780550f321e5c05b41fb80ee2812037cca3009e01543cc87970f2607ec0378cd504e233bc13b867719ea0fe436681b788ee0f8a037cca300de06dc0fd827719e906de3cc8793036d07ee651804f00aa1e643cb81fb016f09c405b8cee83f70c0c185806f1946013c02a83b1005e0fcc0fd88771fda01dc11d41fb86160154037802f07e6013c3cc879707520e9433c841d03f50c2e1818cf5009e01543cc87970f26188430784ad061633bc7f48676861733c402780550f321e5c3c980630daa3fa4554430380de013c3cc87930d9a12a423b8cd504e220b4677406f99462fec13a83a9072e0a2c678804f00aa0e7c0379111191609b4319826b10c901be03783a9072e0a2c344813505bf150c32d406f97f6328c3ca87931fda0cdc88b876105ba1a0c8238cf480af2c5c0b48972809f01bc02b86290f321e4c02a804f0d9209bc16f8bfb21ae130465142df814a18a43cc879300aa013c36483a9072e12fc14540c984de40e202bc6290f2601543cc804f0d8e11dc21a86290f2601543cc804f0d8e11dc819806f00ae18ec1494057873e0ea431e826d019218a43cc879300aa013c363847700de1e5c3ca87db0c7618d402b8459017e1db46638c8704e60b7c135910715162a3c32b8a7080af18d431d87930c5201543cc804f0d8e11dc3ed80c90f2a0ea41d28ccb1a06324c63b82df001e441c02b8bd504ae09cc11c840514590b7e315829e80af0ea41d2800f220e095c02b429390e6343a064c6290f321e4c02a804f0d921b1c03786210c1e440406484ae817b1e540448b570e7e219a03fc7990f2a02f2027c63d00fe0e9402783a90cda1f42060c2f7027901fe027807f03fa20ea03fc63d00de01fc6788cf50c42185c645826b011e0c0c02783a9074a18d40468256811f188430783a9072e12c41488c4e811b003c4e9407f8c6a01bc02786210c2e0ea41d2863b0c7a11d412b883b00fe332c6818d0b0c42183c1d48397001e274c04784b1052212f203fc63d0c7601fc64a80c1199d01fe04686d500fd023631e863b19220304663407f809e0ea41d2863d0c4201bc30b863b08ea20ec12b87990c1e0e7c1cb808d00fe1164857826b001e274c25882910ef21f12060c7970f2a030438382c5009e097611681f6818313b4803407f809e0ea41d2825700de1e64310860f072e003c4e984b1052201fc2dc8ab0811f188430783ff080a337c5ea881513a612c2027c2df08be013c04786d50ad2116431a863b198d013e21f83cb04ba01543cb87950f26013c0608fe9169d030603786210c2e0f1423a404f887e013c047845f0d3e0f2c12e806f0f321e5c3ca86210c2e183c340830b16e22d845288acf168e12c423a83cf052603040348b9b11bd0c2e21f806f0f2a188430b830b06062c9a185c08f05be117c36a843f009e1a7c36b83cb04ba0f6c0378547080e1fd4418863b00de1e54310861708ea28cc1858732880f1e5431086170c1e101c20483b708ea2d3c5598a330962030401f88cc88bf10fc1e5825d07b60b7c03780550f321e5c3ca87930c42185c5c98b6d149a0c2c39083e90d022d0c3db854719de1ccc41787f308be0c0c5ae445f89761164203443f85be10fc1e587bd0ad110fe12e843f0ad218ec1e5825d05be023431a862100de185c23a87990c1e02e42ce845f198e342422c873d16a5117e30b806f0c1e02e42ce80550f261e5c390808d0c4211d43cc845f0e7a334c4398b5b146219741de445f8f32117c5b4456984ba01bc05c843f1285150e3768cf688bf0fa43e743cb8c76023c03787990f2a188430b84750796022422f869d16b90f2e31a86210c2e023c1e5848308ee097416f862b0c3a183c22c8ba9198e) (q (ReplayFast.packedGroup 6 0x1be3b8808e809b02040378109016e314c026817d021a05ec5f1404d810202dc62980bd011e01bc1d4839708b2310403880dd009a2f8c1488c4b09061b5403e417d8102042405b8c5300de188430783a9072e01c45f184b10522120c13c8aae82f7120c846413b8d3a10d2026c04d0c42183c50980b709610206040801b0102023c05c804f0f2e1e5430e8617021f1c0c382810f0a2102060408108811325a44e6816915f90206040813b00c6013c02a87990f2e1e4c30b860f07520e5c039807102f602dc0448c7f0b4630340d5817d04361b341458af1047640a453d421b80c602dc30b860f0b4631fc35e8af1017a086c110823b922e262c0b6898484431e643ca825913821a344e2421b817a01bc3cc87950476269434689a082fb01543cc87930d9228841378477016902de05b808e82f701c4039808f02fa086c0bd8964843705f47f6860f00de1e543c9861709b2167c3b1831f097e317c5f781ff8ae641520bec6210c1e12c403187a500dd05ee047804d00aa1884038860f09620fdc1d48397052201cc02787970f2a1e4c7f687030e0a05ec0be876322220aec7f2417d8c2e183c271859e82f70ea41cb82910c42183c258804d00de013c02a87990f2e19e41138ca917de34044ce4081809e185c307839f010204240bd817d034e40d42cf417b809e1e543c98617073e1d8c0bd8af3034d02060ff8081021107fe0ff806318fe04ec05e8795043608840848071010630340d5898f0d1e2742110c21b03fe018c63f813b017a1a2c346810900e2020c60681ab130d086e0ff806318fe04ec05e87990f2a04240388083181a06ac4f489cf0d2226320ffc073021107c607280668277046c307839703aa076403b808f009e1e5c3ca861d0c2e04243828703021e006c05c8510821b01343108617142611d2084c08f0762013400640c5815210d205fc19900be30b43e040bd811e02e467d80631a1e015402787930f2e1c842898795017a1d8c2b0870309da138205ec0550f2e1e4c391804f200101fe3cc879500fe29dc543868b150901fe13287990f2a3fe403f40638f2e1e6402a804f00c619e41d48677011e10741d2911103fd018e3a080628113023c1d8804d073e0e5c14f833880c71ce404786170c1e2b2c3ca86210c2e018c23a80bd01121cec5ab40bd80c601bc04780c50db611643768cc080c7023c03180b9017d018e39c804d073e0e5c031813b0179018e084810d1406013c0318795167904ee5298338821b013c08480630f2e1e543c980890d9e2cfa05fc08f021a02fc36d410d809a013c02a87970f2a1e4c376810d0e761c8c7ff8b16821b0ea41d2839f072e0c9c5298b7282132534062c0b9011f1e6409d826f0f260314106804f04e204347f886cd08ee01bc084808e8277013c138810d027621e4684410d811e07c4027879900aa1e5c33b86210c3a19e4125842b009a284a047c13b018a0834037804f0f321e4c310860f07520e5c257828b0d9a023c0868ca683e30e7c1d4826d018a083402780550f321e5c3108617074a07c433c8677049e108c23a808c83e307c402782710f321e4c10d84770d9a430210dc04f04e201bc084c109086907c64bc80c48277031409d868303e104ee062820d07520e5c146813a821b01bc5fb882b1811023e310860f095e013c138806f2182023a062c04f0f3201543cb821b0cee19e4310860f018a12bc026806f0c3a0884086801900e2092c8794221809e284c486421b809e09c425f8ca88213340c026806f08b2284c66340c5809e09c40848ca904360314110408f9a0a340c1d4839718060a4413c808e8443013c1388d0300de331c09ac4590869031610d80c5009e09c4681806f0f321e541d4839f026a09b441a421b809e09c466e806f0f321e4c860847f0d9a0a1c6014135875e013c1388cdd009a01bc02a83a9072e04d46238a1314c6300c1488c7308fe088209ac021009e09c466e804d00de188430e842d07aa11445098acd18050316027827104ca031400c8735026a086a110c7db14421a0c684421b8c421874216804f04e2340c037861708ea331c40e886a826b0e341d54109809a01bc02780550f321e5c310861d0cf219dc084810d049610ac10d8a13193e32b41d4839705162fbc09a847f0f5225d210dc25f02121e643c9826f0d9a04ea0dcc47d07c50436656804f0f3201543cb867707f219e41d483a5049e108c55a8c9c8213013c50d890c811709ac0fa404d8f321e4c0458109220200bc02682210d9a0fbc0dc404da04e0132084c04d021209bc81341098212022c02a87990f26086c09d86c90d9a1a0c06380bb073e0134132806f0002001c027861704c21fec21a831f0ac21d0c228910f05260f6404d81a7021a0b0209dc21b00de013c138813b00aa1e643cb86210c1e12b40478ff1203e4482047c7990f2a023c55e421b809e09c403780550f321e5c3c984770d9a430433c822d0436327c8908212843711f4139413b8f321e4c6818cdf027611dc36687d48277013c41641098116013413283a9072e0a2c09a822104bd023e21a868b1571022e1cf83a9009a09b4037804f0c42187401a8027005a26d41388cdd085a300c681847f086a114422c8be7198d0136000804f0c42183c02682df011600d413884af011e081c4da821b1806340c09a882b1a0a09e44ba408f809e) (ReplayFast.packedGroup 6 0x79c06680d3000210ec04d414b8c3e18443118619175213c45fe40fb83d607940f381e90006000400d801701f6223c440889d029603dc46281970d86061c464816b0faa31820cbc1eb03ca22740f4888103ce223c09f88c7023e1f5461f414b83d603ec0f4888103ce223c00780170032006c000800307460e741d3839517622e7c60d8c13032e096c361814b118a16d42a2830303d607a444081e7111e076c2fc882b061208dc1a2814f0c03094c0824303870e0e24181819a84b707ac0f2889d03ce223c0c388c902d630420a5c0010746005c1ce8395074e0064609800f176203ec00d8c1b0c0208c460b822d0472309c323822704de08dc0f581e5113a07a4440814b032e2e7c0f3888f03b61b0c46285b510560d140f7819b0f860e3c1b2825a832f07ac0f2889d03d2220409f88c7023e303a07dc017001e03ec5d8819700760e741d18019074e0e54609801b0bf2306a300c39d07460e9c1ca8c130bf307ac0f383bd08a220740fa4197802e006c07d81e703d223a42fc85b501f6065c0f481e511ea079c474816b02d22404484860103d2079c47481e511ea065c0b3816912020e741ca83388c031d54485881b0f8620fc40c419783d2079c474801701f6006c2fc85b5032d17e61df8c1a832f03ec0f481e711d2065c3e08c2d0f7e20043dd8a0d0f96136400b8c1103ca23d400184f50bf2180441681c30716037a416c1e503ce061c2cb8c210ac207a447a80a908711f2e00181e703ca005c07d8c11030a061c0f488e90036187c30886190a22241c2da81970f8620fc40c87cb0b39206639c8755121620561a6876e8f9703ec0f38017184a000c0f28c11030e166c3768c3281f7006c40a81e903ca23d40f388e9001e006400080030f9620640c2890102d203ea40cc0010032003c40c40fb98b203ec41548198f9607a40f388e9103203ee07d83be903307a447e82bb103208b44158bb92156320411a87fb191d20ae0f581e7077a07e4228881d84ca027a40cc04903ee2ee23e5cbbf190a012411682310472326c3e58cc2902b003c00d800103ca07a440a8bbf029200ec61f813d05ba030410a8c9a8ff7190c3fd48158006000400c800f102a07ac0f383bd08a20efc04f80f9209920561d181eb03ca079c1d381e91772052401d8c39027a20544908937049e08640668819127d20560f481e51772052461c813d00760e8c0f583a701ea205450589ab049e08640668a931033029c5f4481583d2079409e83a303ce0e9c06082bb049e061450b897f02d231623fdc6350fa11fd61df80f903ed1fce23b80ce8fab03dc1df47d18e6e19f2361c61f0c321b0a3e7c7590f0d1f2e32382f904511f1620283ff17851ef6196876081ab0c54187822881a7034c00380d48f6f107401483f28f5f0d3c16147a98012002c15a82a901a11e9615284c506950f1e186854b02a20f1c0704799875e0ec4309861508511e5e053836d03891e561d783b10c1a182c214479386220aa410c82548f130c3439847798bee07623b8c02502891db63b882c321060ddc0eb852f0ed91dc61be854303ae1db62f584ea8e8711b443647418c5a1cee1158229057e0b0c1ba82a9062a0b4402747358aaa15341fa472d80f2127422546db87ee1c7436646cf805a193453046bd8d0a128c22540fd829203f2357c5c10ee91a46363868f8da21a0615690de8ad317942b44665880a0ef2222c0350889081e009823f040d1976016864d050e08aa32dc5c500a9081e10383570411189629c81428c4300d41fb461d8be61e1a30bc4010779010e05380428c1f194c5e246058cea095a2dcc5e70bda13aa2dbc3ff077d162e2ca84ea8ad3153c06e446b88d6103c02a4547862213022a1c37d027217c40ec452b890610e2260c2af06a2013a25fc2410c8e19f225ec1eb03d2009c00984bc818307940f480c0897b08fc03244bb803a12160f381e92115117e1188212888b194c1f9429f804a0a7a21fc54d087b17b402a44078c921e0c39043d785f61c941e7c75b05850f2e2ca844c879301c4072800f011a026c1e2c35d034d0eb634183ab8c8213ca1d4c5fd0c06181439f8367170d0e9629a84e6873f04bc0b043978abe0c740b2438d8d5e1ba2197d0df0dd21dd4332868309e5068e0d1830b802e0442181c8ff029d0b7e1ad86330d061dd2163c59509d10ac62df85c509d10a4e050809b056203c2139c68500ea11bc2254271816a2a340954221848e0bbc114404d809a2de210dc04d0a5505f60268aa082f70134581410f809a2d2a086c04d0b150426026832e81bb01341e440bd809a0b1a05cc04d139102de02690a0811f013440c4081809a43aa02ac04d0c49013e1d6804d809a015434383b3009e22ca03fc05713c901be0b5895e80c71104319405580c61e5c02a87930e461c8439686ed0e8201341d9804f097e18cc830807f222201ba03fc04d009e0ecc02a86330d0a12fc6569115098101be026804f07660154319839f075209b43cb879500de01fc0408fff108502060268685201501fe026804f0766015431986850f2e1e546278cff0e061c1427182bb14c901be026843d088a01fa031c04d0766013c02a87970f2612fc3918633196a0b743428aa31a2501360408063009a01bc62b404d811e02e4026407d803611d2026c04d009e1e5c3ca861d0c2e006c087404d809a)))) (q (q (ReplayFast.packedGroup 6 0xa320a9c21907460e7430c83a70eea1d3c14e82510e36419a082c623074e1ad4374408981b605a40cd81eb03ca227c03f81db03ce0e743118619074e022414b82a5133e27841c686e90ace1a6c35b86b5139627543cf87670986177c3ba877f11922912044c0db02d2079404489ad118e07ac44f81db03360cfc1c7805b067a1f0c3f78803108216cc37f89dd0b6a087a044c1db01b605a40cd833f020a094c46380f50112054a10fc0f7043e0ef427b45b381b60cfc0b4807f03ca23242b7c76f13c9159e31183a70ce6437a19ec03d0986038a0cdc1e50f221e3c4f087e913c502260f280db02d207ac44f885f118e0e743118619074e00f44e580890f221e344f0832f13c9022606d81e502d2231c0f5889f007a272c01c80f510be0cfc03f861f03b6079c3118619071e1f0c10f8089033627741dd83c319a210bc23a866d0cce0b263438632833716d40cd40db918e0e8c0f581e503b6079c1d381e91256225c1b280db12e60cf437986f1128e04544b6833b060a03e42a28b9f0ace24e43f4896f054a0414129909d02a60b2401c803d03da18144b1456780760a843008152867b079c06d897303ca24ac1b281eb112e231c31183a712e20c342a5856721be25bc15284c50ade0cf419d893b128e16cc49c803b0bbb1964399882f185a038a2d9c39d074e118a2b7c1e703d6225c152854b061a1e3c0ed87ef10661e222b3c1e712e21e3c30c839d0eea0794495836503d6225c42b81db0c460e9c32a83ad0c6a1ccc374883312de0a943f7833d067624ec4a3829d0ece18b42318678853b1d3c09640db83ca079c4958365118e0d0406d8971061a152c3c681e703d6225c03f81e503b6188c2b386550e66209c41990b50fde0a7414b82a5127625044b78b6f0d6a1a6c3bd879e8acf1e340f381eb112e076c31183a721be234c4b7432385861c7427540db86821e343b481e503ce24ac1b281eb112e231c03f81db0c460e9c06d87630f3e343419190df1a0e25bc36a82a50ef6211c426912d0fde1dbc18285b3128e1be44b6432380fe079c0f5889703ca24ac1728bd9007a00ec4b1867512710b960f581e905ca0c8c33a851d801e0192191c1eb03d2003c03342e58046009460581ab18a90a6e036803b17b10546341876481b70d043c681e503ce24ac1b281eb112e231c03f81db0c460e9c0f487110e1e252c0a0811d060231543c186e912de0a94503829b05c901fe03f83230e221c3c06d832703ca07a430c839d0e721dd40f581db03ce188c1d389bf117a2c5c4ac8903161e2b743c685bb069a14fc2ee830106d21cdc86f8b13054a13143f140db8e7218441ca87870c320e743ba81e503b607a42b385750ade23ac398806f0f1a036c0b587a5104626f429f8811100e147206dc78d03ca07a40a081eb03b6079c48f888d1292255c08e830106d214fc28e8c4d101220143b587b9140e1fac06d815091d707940f388f2864701fc30c839d0e721dd40f281e7064623ac479c16f02da1d1449848eb8e7218441ca878703d6079c46f88eb0f4a05ac44684c50972256c359895291d71cc42a5830d0c320e7439c877500de1e342b7856711d3076c46e48e183d6079444d82a51381237e0f281e7138605ac4ae406f83ca079c03747a583d6079444d84c50972270435989b88e6307940f381e911ce05ac47943238e7218641ce877503d607940ed8623074e07a43d290df11c20c8c4df88bd162e240c58a8b130f1a0c961a6830d0a960a9439887b10fde06c402f432383d607940ed8323064a231c0b489e313ca227c46f89e091c307ac0ed81e703d225644b98971112e23ac4b78323064a237e3c6830d0a96234e1528ae28e6320cc39847a58e7218441ca807f0f0e18641ce87750caa0c9c3d248c982d216ec4f248c783ca079c0f488f702d223aa462c78f10430c342a58aec8f4b1a6c0f581e503b6079c0f489bf117a2c5c4ac8903162a1e342dd830d0a961ccc417883110421e9458986b3160a178425c88168fd3188c1d3867121bd01fe0f281e700fe1e7a3e3c0e1185a1fa203fc619073a1ce43ba807f118a1f1a03fc1e503ce1d2c39f807e918b07940f3873d00df01bc4e248c38036026a3dec2f9057e0be434187830f7a1934391911720f20c6446288c30ebe0ccc2f286f70c660ecc00483b50b3e08ac30c827f009d2316326878305f21bcc39148c385f21c8c15e86f30ec11ef619687bd06b60af2459c3a7073a079c0f58a228a7b0e0c360853c878b170c1e241e186560b020eec1e103ba146c093410b862e042c2ac8164915309e43544139827217c40ea450d8a0e143402a48a7a21215a45ba488f87ea13241fb4881889a131c2274879802a0f4a43bc4131ff511ce00d84728a8f11b4224420b86e6082c2a38ae8887f131c15884eb087e13a2439c685089d21b619982f5058521ae007901290cf190c56f486585da0b3415e4843805e033a33dc645082218dc33d483d83d6079c1ce86230c320e9c23a883b813e20b41364835851a0332416c1eb03ce006404d482b85f2183a40ec7832219206e16a8ae8903331842cd86ed19a120060f581e5074e0e5406980cf005a0a323eac3f9045a19f23e5c1eb03ca41623e0c1eb03ca00bc24e80ce8d872ff42cb8be48bf314c41f84303977e321422f8c9a84b7100407d42378e6e1c120cbc1eb03ca) (ReplayFast.packedGroup 6 0x15c0f281e70112247c2d781eb11361cc403f82a503ca07ac44d81e7123e20544e286f10de626ec4d48345067a087a044c0570e6207ac0f281db03ce0e7430c81e902d6175c44680a90f3e1e2c06d895b098a02243ba87670d0e038446f86f10de625544a281150b52151407c880f184242f42b984f481c318641ce80890eea02a43b386870c5218b40f581e700ae05ac44680db12b613140f2879f0f16175c3988623061a152c0b4819b0cae253c07081e700ae05ac06d814f12b5066e0ed8ced0e66159422e41698e5607ac0f3888d12b613140ed86230c32195433b87331062205c070c5ab0b5225448128954811302240f581e700ae05ac44680db12b613140f280a90f3e1e2c2eb873100fe076c03787630b5a343468886d51a0e038441088de81c307ac0f3888d05ca2f6401e803b129e19d449a408983d6079c02b816b111a036c4ad84c503ca02a43cf878b0112175c398807f03b60e7430c869b0efe212c091877500de16b440b854b01c2237a091c6830ecd0386423912d1096076c0f385ad0ede205c1a38545128a1be44aa40db83ca079c054879f011207ac02b816b111a21542eb873100fe188c1d381e90dd2437c34d865503221dfc3b18849218a036c46f87e90cde0a6c49a40db861a152c39940a983d6079c02b816b111a215403f81e50c460e9c054895b0dd2437c08286b3127a034c05383ad181502a604481e700ae05ac398807f03ca07a405480db01c2237c388870f1292050408e878318a9038634d81eb03ce05ac446893d014e131415287910bae1cc40ed854b01c2205c3f587d3104a283413e834b0f2e196408e821481c3079c42a861f03d607941ce86230c3216b42d4856312be25543ba81910e9e038432586bf01a630045fe86570a0210a44a740db80ae05ac0f380a9127a07ac44685d70e6218441ca878701b6237c2a5814f0b5a257c3a780e10f121c6438d882712ae252450681230f2d02a604480570bae05ac398861103ce0e9c1ca80a90f0e036c46f854b029e16b44af874f01c21e2438c853d0e36209c4ab80a51292283409181c4829f015c398854b061a07ac0f3816b111a13143c885d711d1036e1ca81e702d61cc41d181e5073a0e9c0f487110e1e25240a0811d189a314436a8737171d02a60f581e702d6223426287910bae1cc40ed869b0d761b0436289530152038406d88df0e221c3c4a48957023a14fc11e40db8a96036a070c1e710aa16b42d4895f0816255206dc1eb03ce223426282a50f22187c0ed8623102e1fac303882520ca1ec41a5848b01c2195432b83db007210b44a7408983d6079c02b816b111a1cc403f81e507160dc40d881ad06da0da43cf893d12920414388895b11be13141e3803b126a086410882530f0632ca02bc1e503ce02244df814f1626015c1b8836d0f3e041454d405783ce02244ac81e5137e21a431183a7029e2c4c37490df0322015c1a685bb0d3607a448180db162a152c186816903d622f403f81db03361e7c2f1877f1096213440b87ef09720a5c58286b71535066e31183a70dd207ac45e81e5137e076c08286b315362c1414b85e109721f8a0c9c8290e6506461ce8619075a1dd20a7c1e90112240c06d8b150a960c340b481e712b207ac45e81e5137e076c1ce8619074e0a94262832500ae1dd40c9814f068a0d240c88ad714ca1ecc01d84631431064e43481e9120607ac45e81e5137e079c1b881b1035a0db41b4879f078e2a6c56e829d007200ec3c98a18829f066c26282a50fc60e3c0c9805b2246017c0d5814e83370a940da81b3071e016c02f40db82d202240f4890303ce07ac45e81e5137e01fc0cd80db06120c041828a1915ba2b5c3f4871116261e7c26285e303d2240c0f3895903ca26fc0ed86f90de62c3402b85b50a8a291a0b4c08910d207944df807f03ce188c1d387910f161e345d58b130f3e015c071c74f0dd2437c35884f281b702240d7819b01b607a448181e712b207ac45e81e5137e01fc0ed838f21ba448c8968169143200ec23080e3161905a604481af0336036c0f588bd00fe1fa40b484c5162506be0f289bf03ce0dc41b4879f0e222b720cdc1e7011225640f289bf068a0d3456b86f300ad05a60f4890303ce25640f289bf03b60e3c86e9123225a038c58685b50a8a03dc3f181af029d054e02d833c81c71bc402b85bb0edd036e0f588bd05420a9450c87e91625022603f81eb03ca076c46380db02d20cfc44f80890c0617f42a285490a9627744e589e301c6054c0cd87ef05420a944c0856713c1066e0f283050df226b20a9c1e510821bc42b740e383ca079c1b0836713661c443cf408983ca036c0b481eb113e0cfc463807f03b6079c044898100760a8418481530f3e066c4f08791098a038c1b089b30e2217744f140e386120a8401d838f00b6038a0cdc1eb03ca227c0ed8623074e1ba4359810513aa034c4cf84b90a2e0d8c5ce87c682a7231c18481eb03ca05a444f82a100760cfc0ed8623074e1e2c1b387ef071e213402d80e30bf613143bf89e10d361ba2044c1e501b605a40f5889f118e01fc0ed81e7033602241c48301061a0c144d989e3135a1fa44f084c50e221e7c38b89df0bb61df442588170de62322044c0db02d2079442f807f03ce02241b1836106ce267c4d9879f02a627940f287110e1a278a129c3a7072a)) (q (ReplayFast.packedGroup 6 0x6444ec40f98186038c02b81e503ce062463c87770d49030e071805703ca079c0c4861103d6188c1d381230ece1ba434389d7095a12c401780c300e20332061cc6918ea07ac0f380c3086a114422c88c318c1038e02d805703ca079c0c48623074e0e5423b80e301f2048c3748c7913d61a8c4d080a9052103e623b81eb03ca188c1d380f90dd2437c08280d317ca045445180ab134904560f581e5022a02ac4278190822b21641d640f988ee07ac0f288a113d21d3c07c89a100ff034c03f40f98c3207944f4886103d223e43bb81e704de1a9c63c86c101b7036c20589af022a03d460840e388ee015c0f281e703121da40448c790eca1a1c634848317ca02a6038880081131da40a8405b80ae07940f3818903d6188c1d3891f1256214c442805b125a1ba486f819112621d1463e8763020a1acc044405b83ca079c495891f0312015c63a805b18f202a449887450d161a3463e8923122e1d943438c69010a10d423b848310022f92054c1e503ce062402b8c7500b631e436a8c7103d6221426282a510a607a4472892b123e2e840ed839d0c321dd414e873912660d9c2ea806f12361bcc37f892f124e152c422406f86760c143ee405b83ce07ac0f2888500ae06241ce861900b624c43ba812300de1b0435f80899232034c492807f81562f92037c619073a1dd434181e703ca214c0f488e501b6102c48d8927022a03e4608405b83ca079c495891f0312015c3b4874502a231f202bc1e503ce0e7430c807f00ae01bc0b7816d0152016c34d80890f3e048c1b387750efe24c442385ad06822afa044c05700de05bc0b680e300b602a40f381eb03ca2214044892d098a1e4403f81db073a18643c18775126216b41a08a4680b707940f3805700de05bc0b68089125a214c0f488e500b618b40a78719025a1c6c0a08929123a04846288c4d0daa31220a7c05b0c5a079c02b806f02de07ac0f2816d110a022449682a50f2207a4472807f03b60e7430c879f0ece0d9c3ba8d0d1a2224c436a85ad06821dbc68388410c8e1fbc659830906020852071c1e703ca07a4472853f0a9624a4387892e80b702a40f3805700de05bc0f581e502da2214044892d098a0a943c881e911ca01fc0ed805b126216b41a0876f107e205c2a2853f0a96249c494892f0df21c3c48d879f060a0ea202dc0a903ce015c037816f03d607940b68885011224b426282a50f22214c0f488e503b60e7430c877500b61bcc37f86fd125e249c319830d0a9616a43a788170f3e0d9c190838e80b702a40f3805700de05bc0f581e502da2214044892d054a1e440f488e500fe076c1d3839512360cec18280e30f3e0d9c1c787ef00b621343bf869f12320a44052805e81c7079c0f2891b0c320e743ba81eb110a131442981e911ca076c3a7863308161bbc4938115125e16a407c8c2b118a1b5461740a980ae01bc0b781e703ca05b44298611072a17442ea856d0ad6174c494879f124a02a43c3871d0e32054c34386330eca1bf415e40a983ce015c037816d02de07942e989250baa1e7c42986190d7e02a41a0833b1262246c06dc6fd05bd02a6037805702de05b40f281e70baa1e7c2e989250d8a24641b1869b03d223942e889290e1e24bc18681eb110a022449684c5054a01fc0ed906d0cae24841f4878307be3392044c05700de05b40b781e503ce188c1d386e9011217542e9879f0d662492044c05700de05bc0b680a9011207940f388530c460e9c37490df032224c41a085ad0f1a01fc0ed8a46815307940f481e711ca15242a5892101b624ba044c06f03ca015c0b7816d03ce214c31183a70dd2437c0c8893106821e3434d81eb110a07a4472807f03b617ec25c84c3124a248407086b701b61e7c48c892f06ce0a5c1868b5e80df015c03f81eb03ca076c0f3839d0c4618641d387310112216c48f889b01c602a446f830d029e17ec26284b9098627044dc89b70dd2038435b832f0d361e7c4ca806f06de0a5c1a68b5e829f079404480570e62079c48f80a911be152c07185af03b6053c3cf85d5102e20c43c4414f80ae1cc405488df0a960c3407181e503ce022448f85af03b6237402b80a911be07940f38089123e16bc42d873100fe0e7430c83a70ba215b42b585d3137a26e407089c1029e05ac35c86bf0f061dd46868d0700de1a3432c823b0c6625f40fe826c82d7152c0f281e7123e216c30883950f0e1c640a986870eca18cc37e86fb13521e244dd80f52251054e3088623095a14c4674414f8112079402b85d31372038447085d1137a1cc405488df0a960c340f5889b10b6184431183950caa053c3c387331062054c4db83e9172205a6343812c829f195404481e500ae1cc405488df0a960c340f3891f0b5e216c03f819100de0d340c940e18c460e9c35986e88153038c0f2808900ae079c070814f015217442ea89bd0e1e1e7a071c1e50112216c03f81e70c460e9c3c8878b0f1a2eac4e0879f01c627120a7c1e50112079c48f80570e62151429f8549137626f44db870f0f3e036c47086f90e2e1bc44d489b100de0d1c07a830506d6077a06dc623074e036a070c1e503d6226c31183a7098a130c4e089b701b719bc86f40a980ae07940f38089123e16bc0f5889b0e62076c31183a7102e203c303883f20de42f43d880a91382437c3f4866f12fa26dc150833c8153) (q (ReplayFast.packedGroup 6 0x62463a882d00ea31a422c8c6114860e8c1ca80c30ae20452061c05703ca079c0c4839d074e029c13680a908a220b403a8c69086631d422d805f00b607ac63e80db1126030c45d40db873a0e9c053826d00ae07940f38189015231d4228882d00ea31a422c8c610c7e01c400586110c4612c434180f50245030e1b2833f0fc20662054c39d074e029c136805f00ae07940f3818903d6030c45c88cb015220b44488c7d00ea036c63440c3873a0e9c053826d00be015c0f281e7031207ac30c80c301c31dd463e80c501c204743a2873d1181047645f874b11c5038608280c500ae07940f3818918fa18641ce87750c220e540708786820b188c30c83b3075e11d2070c64900ae07940f3818907460e743118619074e0e5431e86330d0a31a423a857116e61404381870f09c9031602b81e503ce062463e8619073a1dd402f81eb117a236439f88db0c7a0b5484a87110e09030e0538085073a0e9c13680c3018a041402f81eb10a207940f3818900ae31d4343844f01c2235c08e8c790daa04b4638411d8d0e017c0f588510d7e419a082c0c303ca079c0c48057086e31a207ac6bf0c65031602f805703ca079c0c481eb0c460e9c091876711b61ba463c868701ea235a061c0a7073a0e9c136805f03ca079c0c480570186031207ac13b18d103160f581e7111a07a443f84bb182203d416a88b48187016c2eb873900be015c0f281e7031207ac0f48365018621ec2d7833f018a0662061c05b0bae1ce402f805703ca079c0c480c318d21a1c3b381050b5e0cfc0cc857b10161eea082c3650bae1ce40f581e7020a15ec40687a30382047c08e88950e3a222a082cc750b5a1a62061c39d074e029c136805f01b6041406141158a022dca082c1eb03ce0cec16a88888187016c2eb805b06ca1ce402b80c30f921f7c19440c380ae07940f381890186016a06dc05b06ca175c02b81e503ce06242d7833f03321eec50680c38186070a053c05f00ae07940f3818900b607ac04f88ab115a221c22883650bae029c2d7833f03321ce4062c7bb141a202c0e1857b0187038c63c80bf8f06048a053c1eb073a18643ba8c7d0e8a22ba02fc05703ca079c0c4805b00be029c634807508a207ac0f3839d074e20ea053c45118ea07ac0f3845918c2027c00d8265013601c4053405f83ca079c0c4805718ea016c0f5805f04ca09ac62c80190186026202fc05703ca079c0c4805b18ea036c63480c517ca01c402f8bb714821f2a02fc437018a2e842eb86990d2e16b40ed81e703d2131402f87a7185a283440981bf038605341c38365017e239a07dc1e703d6021c30f862303d21f0401181f100ca092c21440a7814e2f9207cc42b01f5036e0f281e70312015c06d8be504be01e40f581e504de034c06684a3005a31e413b8c5c81b7016c053c0a704bd030e038807517ca031463440a983d60e7430c87390e8a1dd446640898c7a146203fc6350e6e19da037c6350e6e19e202dc05703ca079c0c4808900fe01bc02d80a907661e0c63a8c790daa0a7463840a980b601bc03f808903ca079c0c480570f061d3c3698c7518f21b5463886430c6a1cdc33b80a918d231d422c8adf18c102a663c8c690c46038c5f28071100220f42088b9080b7016c054833f00fe02240f281e70312015c63a80c318f21d943438c6901b61a2c0718be500e2290440040e3890610d206dc61103d6079431189e5114616bc05f80a5090612c44ec40c382a201fa054c07f00de1e0c02d81e5137e16bc0f5889b10b601bc03f808903ce062402b8c7518f21b54638812d0d0e1d3c63489c5069a1a2c21a8483017d01be03f808900ae07940f3818902461d9c3b18c790d0e01bc4e3869f01522652037c1e503ce062402b8c75011201fc0918c790daa31c43b386870ec61ce402d81eb074e0e5419f80c30b5e01bc45280db0522029405f40db83ca0e741d389a704f209dc12c8be518ba26440168b6304d901be2d78c7518f21b5436c86d7174207940ed81e906ce175434f80a911e201bc4c986f3118a268a054c3a7072a0a4405483a7072a0a3463a8c790daa31c4314862d0da6184431184ad01b6104433d867704321bcc15e40db98d231d463084590275030e63c8c6903ca279c34e843880ff015c0f281e7031218441ca8c7d018601fc3c380db0e8a1cfc4f340db843a26fa03fc1e503ce062402b8c7d18ea030c044868d073a0e9c03f80e3137e216c4c289950e7a036c4e340e383ca0e741d387450e7e217c4c5899f13ce036e36086bb01b501fe0f281e70312015c63e8c750186022434681eb073a0e9c07c87450e7e217c44f898b13ce01fc07189d481f307940f3818900ae31f463a80c301121a340f5839d074e26fc42d889b130a1cf403f89c71372038e35f86b901b7080431940c383ca079c0c4805718fa18641ce877513ca1d344e2407f84de07ac0f2847700fd022602b81e503ce06240f5839d0c4618641d380890eea31f406186e901b627944e288a30e9627b408286b3022a01fc4d240db874e188c0f28619073a02243ba805703ce062463e80c321be1ba407189bf10b61cf406d89c681c707943a2873f10be279c06dc6ad0259030e4e089e10e8a27a2044c0c301c6016c02b81e503ce062430c81e901f21a0c044811511f221844eb89e90d7e036a08ac1e50c460e9c86f86b310ba) (ReplayFast.packedGroup 6 0x1fc33e84d10f191e3e03f867d0f1b0adc374478b8e6e1c0a3c4c2dd0e711dfe34285188efb11f429f477b88fa233a3bcc4830a7d1dde11687d08edf135c217476b845a2e623b4c2751c411d8636986a884e306ac138469f8c9e1a7a3a5c5731f051d1613b86ba8e7f17bc3c3473d8e6e1bf438285c70a211ce60d5812a84430fcc11083f689ef13dc39047338e6e01fc33e82b716111cc6343844e8e5b1cdc391471b8dda3e0a103c4bd040d1c363768edc8dfb1cdc3844221835a1274110872c8df71bb47b246f38dda3d4211fd05f0c1d081e1038c47047e2d541148209054e0dec06a804e8ddf1cdc39046eb8952066a33cc6870cf10cfe342833e8dcf28bc27246e189061aca36ec53101e919b631e866c8db714e450046d984663ff236bc6351e551b1613d80b48d8309d423246bf87f228ba35dc26b04bd1876132861c8d6b1fc43df46b384f21192358c4052209129e31a8e24892b129c24a80548d4f14dc25383f68d4b09d481c46a3891e144c53e84388d3f14dc25283f68d3b166c22646998c6a3f1234bc6fd0ec11a3e13589148d1b11dc13790d28d17039404d4679871a163c2c183de871b113c1c6844c8837149420d83f48ceb0dec1454673889e19ac225466d8c6a3d0a27bc4f70e4d19ae21d84450ad203d2333c4190a4a0fd2331c4030cb3052411a80488caf08d410942b985720adc03441938c52064a310c47f0a7d1876228808c8c0f070426186e70dd5181631d8dec8adf18ec2b7419383a6420c0c987668c0718f431a8ed68bb718f42ed46018c6a3b1a2fec6351f1917ee31a8fd68bc718d473d45e18c6a3f4a2efc6351e11177631e863b1d9d176e31a8f5a8baf18f47aa45d58c7a18ec79b45d38c7a18d47a945d18bea07522e7c4770f9916ee31a8fde8b6b18d478b45b3890e09ec23245af8b36113a2d6c23103ed16a61358ad48b4f146c2d2c48707cd15ee39586628adf18d47d7456d81ca02622b3c2c503ed15961ff8d688ac7089c115831104ad1086284842110f106de22881b68a9710042354547880212c22a2c40307c514fe2b9843882a7054c034453d82be0192293c26b0f39145e20083e289ef0bd430e44f589e205aa269c40308d5131631a84c38c52189c3c1868f038112fe23b88ce8977100c11c9104836f099406c809c82db06dc0b644b987fe12c627883be87030e040ea448f8ae613820b6c16d0779122e1ff87ab08a206dc225445d89e2146c22e83e688d7146c1f244639bbe36ec6f28ddd08c3146c186445d88ee113c2b084e082bf057c0b0855d00d1116e2a6851088ab026404e85cd034d10fe02790e10c3e14ea21ec5e717fd0fa61fc85130321044e0ce811287bf01d411e8055091a112a1eec62b143d0f2e22c80a2878f131c23a43a985660ae404e439f889e112c2f2838f8b7e16821c6c49904790e2e04c84d301410e261ab826c870f09ac0fc438383ce07ac04c4175831e05d21b8c2f904d6297a123c24704490dbe17c82248683189c1a0436b85f6445a0d2c1a501410d9e29b84b086cb116414e436387061c8a11ec46904790d861b9836086bf189c1af436186ea183a1afc51f0e6a139a1aec44f110210f21a6c7830ebd0d2e0138228869318a431381d903260e0436841d38bd6074a1a3c31302c10d1604d835d01390d063c18722867f126c22788a708950cf617b82be867719ac393432f84ee40e2194c3271fe50c9601984190a4e0fd2190c5bd0b8a113218dc6290c4e106433480550bd21b1a186c3ff07c90c2600b8116860b01d4247846908950c060a3804885cb11dc0cd42df8b2a06c4152c43f089d0a862de8054853f00a420e83f4853b15cc21b429b87ba10e214bc401077d09f623b825384de1b4211ec46f00a908ee1358e1e844315a4227421f8aa60fc2088c111211e046210ec18f04ca028210cc45104170fe41de40db83c6036a0bec64502f905ee039817a81f7004c07d42018c961b6a0f8c63d0415077e206846a80bb131c02e405b854a016a0cbc075032d076e007829e838b003c0f8407f8c8601fa037c64300dd0706341881c812f005c04b41bf80ea151a0dac313073d06ce321822083631a1c1e541af8c7212fa028c1e900a104761bc811c82730df409c41ad80f21f020cdc6450f6d064e1c287788323194c4fa41898b9e0d7a0b6c451089505ae20283be82a70c6c0b0415188b21eaa0a7c5c70ee9037e1d890a880bb1324594405b898a037c02e805a8277169c30485a482470bec15f4121854e0a2a08fc62d0c4e119c1ea84c9089504763ad81158bd21e1a07ac64f0c410386328872681b70a9426286e0818b01d422640c38c822b7a054c47f0871029e29884ea80bf128c439405b854a1b7202bc1e503ce06240f5839d0c32015c63a805f00b60994135809f18b2038405381e700b609940f581e50312015c63a826b18b2006404c807518d2423404f40a783ca079c0c4805700b609940f58c7504d6316400c809900e22f943118619013e01d484c8c69020a120c23f8c7920fe319202dc05f00b607940f3818900ae31d45d081eb03b60e741d381e9014e09b40548451105a01d40388c6917ca115422d845918c218fc0618897110622f4062833f06ca036c0cc88d10f7641bc2f0847f141a203c63281c10fca05345db40c3815211441ce83a7014e09b402b81e503ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f64598485037904160f581e5074e0e5401580790532033c25180c1051902260f581e5074e0e540608853020a00ac03c82990112033a082c105000212ba082c3a7072a0304145885303ca07a417d8123095e189441380070766187c0f581e70c46021c149838310a210ac42c843b0882080c5f881050c66190c11248538c221864429859f06d61672429c1e50fe9096e30f862307b6096a428c1eb03ce0e0c042809a84b710ac12d48438dd201fa41ec121013d20d61e684e88fff191c56f46c38822282231fc07b030918e632487230d5a19da257c1e503d21b0a090c121108e2162120c8551889089642887c5196d07f61208647044904862578843024218fc005908100e620f2090c1fd0c22188c1d383950c4e18a431c90df024118e6038863e895f18fc42c8639001607f413288350c821ffc3194121824212bc36548518f8a330c2018bbe908707f41328835906a097c13a8279195d20d60f581e50c22188c25683a7072a0a340698bed2092301a3ffc6110c321a0c3eb817a8d870bec09e463f8d86184413286190e26098418f87ff107a167c341863e8fff07940f381848e270994389463f876a192431f46c390b200640f581e701361144308862303fa12b440082650d8633846798acd180d1b0e42880e310a62fd20fec1eb03ca0e9c1ca81fd005e01c4421883483fb1b0c41e87ff10b2099442d81fd10ba301c56a8cae90bb0ec483f485b90b2006440d483d8c220e7430c839510791b0e13281e503ce01cc361484383d6079425488428fff216c03887fe907b0ce42d180568fff09943ff883c90b709943ff885b074e0e5434d828d03d60794066883c90b700bc41ed04917d918fe42c86330c7e20f2427c47d09062fd2389c6df00ad1b0e36f8184896f188c30c8474890b184431186450c8212ca082c1eb03ca12da07dc7030e26139a04ac3b3109d0226251828c810b0edc1328451012a021442c883d020a217442d8869011212141db883d0b2e165426c80fb0d8631743ce8cb28d871b0c56a8c0a8d871e7456a86c2890b0edc41e80fb090a2182044c3b7107a03ec22786110c4600340148089096521a642c885b010a0edc41e885d020a02541d183a70c7a206c2ff825482f7015c30f861103ca0e74311839502f521864308ca515aa2ff2430ca9707460e741d3839517ba2b5460b485f994a3fcc67e485b90b202141db883d10ba18f442d47c58f8a2f3c2008cda90bb187c30881e5073a188c1ca84410d0e015c0bdc17b0671216e08290a4896f265c25b88b1015a227225bc1eb03ca12da42cc39d074e09b242bc561063e015a42acc5101c62f82429cacd172a301a428cca115aa2fe2312c0330c49082631c8208909f008c5f9484d86f20ce2425c6370cf91746287863b0e11088e161803107260dd40b1822302aa436a2a9c3770ba105862a981608f5f0be43d7830686df19441b748498ca20be413f484785aa0c1a422c22b004e095a13fc229055208aa100c03504fe089c15b820090831abc1b68774907f0d5419c483b862e0afa2a9c5530ab2139a419c54f1fc120c62a685c700a920be3418b088faf01cc3eb41d783aa075c414c02b0285209e012813c8fc30b543f048258a26139a410c07500c10db627f84e8826304c400641a580ea0e0c02a823d0349070e1b681c28e7718bc004873a85db0bb416582be903b0afc16083110101205e2768116902b0bfc0188228902318d428286fc901f1914319480d958e0b7415f880b858a1f42404c5bd0bd20152077c27f048a0892036c0ef049a1094036474b8a5a13aa2bac5751f163b942bb8f7a8aeb1d2c2ba85711dc51d2e3a58eea8f9b0c843e646b789961adc5ef480785da0afa402c5bf0b45200e17d87288feb0e9429a82fb02461dc40a0c10b02810ba617480310fd60afa3f8c2f90ca21ca23f7ca0f0b411fae175831702791fa636886cd0c82437a2e8c37d0585034606685d101a1088e01882f704451f8e00082d5057e1f860f882c08fbf08c43fa80488fbb139c000863b0ad11f4e04d84cd01760a4a3e8c14901fd0a9631682a508991f362a6835c869b1a0c1a647cb8b7a15342f280548ad315a486c47c795821c222b4c3d90ad213a23e1c5e700a9196e86c83d50a9a196a3e0c41516ca19da3dfc46d07a91eee2ba90548f23191427940c7818e0632399c6430e650e36039838c8ed718d43b540db8f22036a0bec03302f90b261d982c8840f009c10342df8d0e0b7a07dc07501f508de31a823685071944141478b8c6a1e2a353c02f0d4d106e327841a8ccf191433341c5804607123dcc015146d1a7603d869c8b5f01ec2d743258c8a0c92182c68506090a7e322829e820f193c08340c1806203021efc00f01ca008c034438d87be16441c6421f8aba087a20cc41901b9161605a8561063e06a40c643df871a16141ef45f1876240c21c0c02901ca01c450084a9019e40f42f883808f6f01d419f468183821b4426886808f67126c88447b18766191c1a5c68709e5092632382490695092e1d88ff48413092c00982088ed7190c0cd841d0e65088603c849d005e08823b0c7610ed51e9e26d83e485370efc14d84e08f4b0c7c0ba80a08ed70f8c3b582128f470f9c23e8f1c8d3b1a1c34e45af8d0e16ba3cfc51b053a123c1dc846a8f2f0d947bc428385fa0a0c11547938892) (ReplayFast.packedGroup 6 0x224636807d015631a40d28c7900ae1dec6324057811202ac30886190b3e069402b831f04c609bc31f882b18b9022605580890c3e184430c80d301f2167c02b81a5063e217c328812081f3034c21880f881ef192452440d381a603dc01e4105800e019a069c0ab0c2207ac0f286230c320e9c1ca859f00ae0c7c0d2814b0ca2193c14684ad01a604145fc881f19e5069601e817b875e18ec840414b80ae0c7c044861f0c22052c6798ff31942048617c8121047e14ea0a5c57310ea015c01e80890c3e18441d181eb03ca0e9c1ca81e9020a20040698007051a0be411482bf024214ec3dc8afb21a9048601e87f10eb22922082c07d00ae0c7c2b9905501120e8c1ce83a7072a0a446038ff317da0be4307843f109e2fd428d8b6681570e741ca80ab10f503e601e81eb03ce021c67440ab807a02ac84b40f783ce07ac04340ab807a079c0f586110c32021c2d140858a621eca031c531164100fe38b8702807b00f432780f8807b05ec01e807b10c206c4055808508a2187c30881e503ce188c8858241030e0c7c21d810502420e0c43c803f00020ef41fc83f3035e10041308bd304d62ee201fc17b007a01ec0d880ab010a114430f862302420e0c2178001077a0fcc3e2403d82f603e41d981b101560214228861f0c22188c03a810502420f04276803d18222edc278866518da31c431a84e90c8a018a01ec0ab02f6188c0d880750c3e0214308810501f206b422883bd07f20f041c1800100fa03dc332814b184e2f7432281ab07e600fc23b803d0161052e1fc807d029200fc0d5814a807f0fe403e81eb03ca07a4093887d0a2600fc1fa819111da191412a414b89da05ec0d681b102963004274864508760fca07bc1b108a205ec30f80ab010a1844311810500ea048407c81ad078213b403e8bb1175a13c40d58857179a03dc412812681f305ec1d981b101560214228861f0c22188c03a810502420e0c07c87c5035e096c1e08bb109da13c40d28bcc835f02ac0bd83b30362114460e83c109da13c466b81a589d211040964197876617fa082c017034902ae055856103ca079c082885b02f712dc0d841058362188c30c8475020a11dc055856100ae0e741ca83390d0e01d4227410582f632ec03a80ab0ac207940f38105032e061c630410580ea187c31183a7035a06bc1c18105001e03e4251842b108608920d7c0ab0ac21c4a0cbc17b197602ac2b08057063e01f45f881ab15a2332403a807d03ca07a41c180170032003c60d8c85177e052413588ee82f742340d840ab836212dc0d78bf100e202ac65f81ad196e065c0bd8687089e173c275417b82f6065e0d78bf1015632fc4308c610b2a065c668826f0af106be0558cbf014a07f443081ae83fb06c42288437197506be42a831f10b2165402b40ab836212dc0f281e700ea02ac02b831f035e061c42a41af81560ecc26c807d0112187c30881eb0c4607a40d68cb70a76146c46a890f10d62efc215803d166102ae0d8843b088201d430f8623074e02ac00c838304ca0c0c5f88ad515ee326c66684bd0c9a097c13786cb0fd2437c5b181fd006a1c4421581ae860729640cb40ab836210ec03a83b303d607940558bf1032e21ac067826f005a0c0a055c81900fa06c421d81ab190a33240f581e5073a0e9c136826b04be26240558898836301f43eb8881107a1a1c34e8c61110609940d88bf100ea20b4242844b190a2efc23b8465152209d466187b1193506c6440883d0fae01f403c81ad0d7a21440d88cb708ee233c65f488383d6079c04f485790ae01f21e7cff304ee0c7c80d40af8fe20be41e7403b807602ba440c83d03d6079c1ce83a7013e01d443c826c90af06ac0b8885702e521fe2bb905490f70ce412046bd80f21af2428c07910011f5e3eb81eb03ce2b4404f47d78c22186418f80570fae0c7c0f281e7030a214442ccc61064e3342428c31f058207ac0f383a7013e21e41c4463f84ee31e20b9c1ab02e5090602b861103ca079c30c85a10c7e167203ec24100fa114441ec1eb03ce20f2120c07d08a202240f581e700ea20b4242809f18722ed41328a9115f2312461d87b118aa02240f281e704c21e7418f818518690486007887f090901f6044807d188a079c0f58087187e01d4428800110f6310c090849b04162dd2090c08900fa311404481e703d6021c03a885110f6310c0d68be118a209e461f887918721aec626407d83d6079c311861908620484440809f00fa220c341847500360e0c038824080fb0224218812100fa0e0c0388be110b210d203ec1eb03ce027c311861900f9220e3118619149211d2082c1eb03ca01c408280ce91032b640bd4859811211fc2418c430c963142120c0890481214604481eb03ce21441c18859187d21860f281e710c121fe042838290f7022461f800f04b62ed243cc01910a121a609090ca90c3165c42dc07b030d2166043812090ab02246308bf120aa30fa12ac3a303d60e9c0f4825504a200a4009806690a70ec43c84827858a048a07cc61f0c46006c07c481b8a0a139a257c00121b112160f581e7001e026a101c451053906f629a84ea8113022400384ae8113022409084af020b00041c140c18c8241ca044c08900ae0e8c0f281e7073a0e9c1ca83b3020a03042578007000200940c383390d0e113c0de8255103612bc00380011165)) (q (ReplayFast.packedGroup 6 0x1e2c349807e8bf3193c2fc488185f614d408e4763860e0be432884bc823b0afc27584e70df2047235cc783109900ce01983b105f603e432786b90c650bf617e82ef85de013a3a7c2cd05a2013a2ccc00f0be10c8e2cc8ba5147e0cdc37f83230ec51a5e20085578d2e0f9224cc74f15bd123624c848d00aa155c34a487d80f200bc0f5487b8052028a438c40103711c261d78ea107663a8c38490071d4d201e16688068e130ed475286ed1d560ebc750862b09da13c426d84dd1c5e0b5c16782c1057e1c2c38486af0e2e21c243cc02f16e9127e3068685093d21a6011807101ca0342430c96b03ed089e01a8653044d217e159806e90b7067486544b78092051c25b485980060e7631d839c90af08c411c8e5a908b211412841058006041242acf3710a31bb479e484f875e0ec420184051e65127e24f869090270adc12847f99ac23ce411a8f22890b34dc2428d2c8a8316c42a088130ff20a8a421cf231e560ffc7924755846208cc6d246af8eaa1aba2e5c54f099e14b43c585cb00a920f601882f7105920d6306861b0a7520c605e83d486830d0484043c38d0e2a0c3df904f09920f0a392c64f0729047616187270e4a192408e45e78002000c2f385eb01ad093e39b86290c5a01fc33e82b7049d1ee601987b8905b12f415f414b891a052a39fc7270e460de439f482b84fe08ac06a833e859f0b3c19a430b833a0c2a413c07904490f1604d83c50139209617c91168a87150c0c648218992135c06744d1a1b201fc26881e89033189c39386f7057d205e1ff86970619203e31d850107a220d486c43e188020f8421c85130dcf1584373480980ea0ed482d48018a9e139a3fad04f08da01d43f4c62908951f8e41381f68af700ac50944a58af61c9a21dc4a508751f861ac83348fbb171402a47d7804200f23e7c2d702451dde32186350eed1f3616b82be8f971a0c0e086d1055a19d23e2c2d70f870b0418f905c8f7314e43d94283805a0a0a3dbc2d306791ed624390d281c30be407047b180e22c72173c2e7027a14a40b2477b890e1aca084c61b2175039e03881c701ce013c0848b1081cf01c414080e705311dc6000875d8c9e14c427584e70e0b0fdc44785e70b7a1cd402a46b98c9e0fdc39485f306f21ae43e746258c9e14e417d8727072e1892374d0df075a1ba2114c07504511b0e2f68302879b18dc00a829f15ea1f940cd854d0b8a17b41e68054827f104432286370a620fd41f880010d8604fc27545c78e6e1bf42e387048e830ec4407473b80ea0892377c6430ddd156632782c887871a1c0f483c30b1e11321a3c3f9220905860b08559068e20ea308c6490c211c4e1d988208d2b13a4273857d0a420152340c6530d2907663c186830d01012e0258098830f061c0ec818a8d9708e40fb46978a262e0c1df4673846607da16fc59705be13aa299c5330ce506960d284ea8cf314c429a8eb885bf18a42cb807b05bd19ce27580330349144631d85108cd718a415d869686830d0415f465b85f6048c1a0c6f7068118fe273857d0179188e27582df85be13a20c1c1830eda1fd230fc2c110ca013230cc2b70622013a308c7830d061b2220fc687083d15a61b982be8acb0ccc3b3837f05850286003800101411436004800b140900f601e9088863b0c742af908483b30ddc0ec405380a6421a260c5c5099e015225ec22b04fe0354161833f869e0dd402741df8c8e00c417b863503be0cfc31944b7800207dc1df82c5102d0a8628082a0892b071c09e44939c8a08d47274485846634ba220cd630aca358221fcd350dda34ea21ec41500a910ee249805480b709d413b805a883f160c2264325896a10cc244431b803e140c18d40f58ca603d444785e700a904fe2f385bd09f208f402a80b915dd015e09f81450ab2015a0c1c7f50a6a03e40c184ea82fb19140198a110f6a14cc0be83250bce0e8c447858100a910660aa813e879b131c1d3c41f07a90e8e273843d09d50e76280831a83cb00740f243958d0e088218dc31b09cd0e3626484d503810e0e002863286c30b0c15f8361069e013a01ec03d0fc10d7601e87e2867f00f439d431b807a15a2181c03d0cb50b8601e883085bf00f43e642a5807a0d72150c03d0fb90a4601e82a484bf00f4404425b807a106212ac03d0719090601e866a847f00f4339423d807a1252114c03d0cf1089601e82de843700f411e41fd807a0c6a0f8c03d0f6d07ae01e833e83d300f428641e7807a229a0f2c03d03e1077e01e8740836300f426041af807a077a026c03d009906b601e821a82fb00f40be410f807a043a086c03d0219042601e810881bb00f406e40bd807a02f205cc03d0171023e01e808e80ab00f402a404f807a013a0d2c03d0c4e0fdc2f3888f09ce0d7c150414b88ce052c090c003089503ee01e80fb02962bec05580070241052e206846708960f540038b4c82431f2c22740fb80060f3422540f985f60b0a02fc07900bd034e01e864f0b7a1444298888f0f860fda043c2fb0ee1015e1898164807b00f40f381eb010e034c02b404380860492069c01b10d102ae32282e0812b18ec42e40898a622e0203ec0150129015e0558057007a01f401fc62916421404274875d0ea200fc161407d80ae00f484b803d00ae2c84055805709c600f431d8a4901f61c7c3aa82c280af00f40f581e7010e) (ReplayFast.packedGroup 6 0x126c32586850b7e074c2c880fd029606bc453805481fb074c2c8849b0146079c014824108861a1443e83b31c023dac82e831f1afe046c325863305820d24162818503e6063c16980fd1cc1074e24d80a303ce00a42df82410886046c2f0864b0d0a21f41cf81d30b42182c2f486d10f36127c37280fb1de23eb470081ab02360a2c33a839106ea0c9c84288228147178424d868510fa112c223807b0ac217f47788e0101463eb22fec49b0d0a111c2f0844b000e1ecc2f2807b095e18ec3f745e18936178424d864b0d0a0ecc1f983ad0c0e18ca2fdc2310ff1178e11a866083e73dac6bf8f371f5208c40f945e18d0a0ecc003844b075a0762257c003000207aa07dc49b082218dc07d84af15f503ee342849b01f5176e51386fc8b73001c44f429580f21af402f84a30b7e0a5446381cf0b410c8631485b9095a0c8431f84e886430c842aa8054825f04bc06641f384d607ca07ac03501e916ee4309002815f1ebc27187f1015e21322dac2810c21129628984a48adf0fe443c43e989b605aa177c4ed02d509c627f805484bf0ffc1df84db06190116014804484b31d3c177424389ce13ac32183b50c6a04b437781150e6e13ec356825f084a19da0f7c5e90ddd024e00183370d3a166c049818a834b0b7c3bf4177a12e158405440d58462319a051c32720a9011629881a48087049c2f0809f094e010c34c847f0872158404f84a700861a6409385e108fe0f9c28984df09d617ea021c09f094e176c0218029006a1c5c46540438086090c46581ef0bfa027c253862b0c4e035441582dd0c0201142f1883704e216d2022c0a30bb615bc0228a2504c5010e12188cb03de17f404f84a70c5609bc307822705ba08b4415860102ee16d441b85e30292010a0bbc1ef0bfa20ac300826f0c1e0b7409385e1013e129c2ed8739035629d42898259034a0fa40bb424383de17f42ed862b0cfe16d4468826f0c1e089c116824303ee07d41628259013e129c09385e110560bc4177860110fe16ea468c09f094e18ac33f85b503de17f431380d510560b74138860083df027c46b40a3813e129c2ed80a30bfa07bc01485331195028e09385e10ade189c01a80a287d315cc2fd41ef8ade049c2f086270145027e04f88dd0bfa00b446f88cb024e17842b786270c2e028c34c409f91be232c04f86990ade100446e85fd005a18ac038800d002e178c2ed882b0c02011453a81ef2209027e46e85fd005a18ac038800d002e178c46f88cb0bb615bc31388d10c02011406a8a7505ba07bc56383e92209011622881f90fa203f413283b9031e011406c809e91a3237446848df8c5621aa46ec62b11ba21ac46548dd8bb6236e11888d9919a07da468c82b0bf9049e46885fd024e232c315886b11af129c46ac27511a7085c16e872f0585234609388cb004e232600781d0824f01d446884a70bb6049c38bc5fd0a6708c481b412791a2129c31588d30d3200d40068127002e178a093c0350ade049c2fd84f1077e0fe4464871703220b743008513158d049e16f8533034a16d43008513024d234e2b7862902d923462b786290c4e088403c869902db10040b648cd92d60852465c6351b4520ae018871785ee2322383c02d105506ee16b81bb1036141415f82c10d5e1c5c38348c98c4e20b2463c02b01ad23161d890e491870c5419f4133862e04cc0b248c18eb6213245fc54f0a750ad61c982b490770c4c41d41d18766074245ecad101310d860398b8a815b04ac1f380ad042d09fe31388a281ab00d413f836101aa0afa177c33505de0afa1adc2c30eca0b041ad830f009d0bae167804f05960bac15f48bb8642155445cc4a100a922d627d852109c922ce3768f5e91631a1c52448af846a319a093c1ab0292049a456c46d0d790ad615a80d0898712a42614587845a0f7a1c6c6a710f20e3405f858700a913161c684c491570ddc066471191561c446f648ab84ea09e47b846938afa01521bfc3bd09da0fe434941158e6e1bbc393837f0229229e29283f0914b193c451c03511430c1c44fc2f909791cd6372809085570a9c155845481eb16f439a80f4913b1cdc31a864300de19f426a842a8d87216c36183f290b7017458046398c5218e2111c2f304451f1e28587c68e7b18d439e414182820afa378c6370de10f0e03a83c283b319240ec47d3800e1f4a399c6350e6503d601a80f48403193410045c7802e216a20cc6350b8d0b6e012841883cb0b6c0f2477f87661dfa419c4c91065174616b85d08f7f006c3df40ef8c8e03ba103c013040d1bf631a86fc90f312a443c46af86aa1aba260c55509811a9e32786a6883700a420d41fd882a07f244dc7370c6a1c0c1ad86fc91331c9c2f78722912f155429884150dde097c2754895855e2ce20a0c0250056139c3b68140808b0524022478d87aa190c268807f0e6e18343c6884a808301041f248938dda399a094c6ed1c1101060948041042922463768f30911b1bb472a45ab8b5635a2445c37505151bc657a84230de219f2444c39b034d1b1e2f685ef0d8d132e26586d08e2309dc703455f86f60d8a1c2c0cf095622220ebc3850abe1c440eb45ab84d6368a192c3250b561ff2086c10d09d5222624b8054910f11fc2a2485786ea0132249c2331b69121624288570925156e2ad8428910b0ccc3a748838ff236041198d708d27))) (q (q (ReplayFast.packedGroup 6 0x8240a0c3b5048604b43ab86ee820b3c1c03684e709d602bc7698d53020a050474440af85f202bc161414180da3c1c40d8524820b139c09182fb02820412282c5eb05b508262db8f08820b042c0a1406d80da0be4844810482730a843b141059da60afc162806d020a3c2436582551aa50416783806d0c8e18d439b813880db04140368f091dc614141048ed28a0b3b8c0368f09020a400a27fc2a109c5082601e801313fa354a0b0c0150739041616e9089020904e61da85c10c650416771806d1e120b7476980cf8466159c15f406d80da3b8a056c3e50faa0852036c6430a2601b4769852f1df60b5401e82090042354c5538eee80db3c1c29a8e890e6e14b42908635076a18cc289852f1df615fc28284ff02c201542e082dd0272032c0568d531b9e1094036802301d601fc08280cf070a2c222e0c185058616463918759109915fe3c584e90b821d442d1456985ae2042297cf070a5e018c777452f8a5e3c1c2b4864f1e12139c27584ed0e0a00a40b58d528ad314c4783423d847a0fca297cf070a5e07c4771452f9e0e15a476986450a6214ba2b4cf0702fa3a241068531053e139c6a985050a4914be27384eb06ba1c12292ce3b1dc63c1c06582dd09ce0afc222c4ed1015105e127812c808b011476985251da214bc76d84451daa1bb420b8edc8a5f180c0a98d4b008a3b4c2928ed11db218ac03a800f10d61e846e38ecd093709ec3da40458c060114768849b0987054c6a54445888a15f42c4830500aa13ec34a44458c06177422284ea8937180c2ee862b093621ac6e344178c0617741ff846b0cb63a12022c52f1db6180c31a81531a9600a40228ed50d3e106c20b86150ad21bb46e384c31db915a62978edb008a3b5430181531a9618ac3768edd04aa1e0c1a08ecd0cd61f0a022c60302a601146a545538afe0db220bc02900aa10ec20b8b748a5f3b642ee8459086a180c241847d1b8e3b440a985991a95149630181531a96011420d8ed50dda08a476e451f88ee03f2281c5130a36139c76a44f99d9e005428985dd1689138e42c800c89bb054c12a8d4a897b40b427544458a260c3212ac0270ec5054e0a98ed50dda3b7412a82f9088e1ef47428edb088a0d0c71c444582921114024846b045a1a04768444587f2100c768860f088a1a3476c425582a63b543768edd1d9a095428984dd1d0a14e425e44dd89f2213c20285dd2102137212ac1531daa1bb476e84e307f2213c20184051da21774767864f07e218cc12a82c908ee114421a8ed289c7138c74284f9846a441471c87cd09ef0b744fe44e382a63b543768edd05f641e426ec8af1db512f65698ed082a712f47688153098f144c56944bd8a62054e27384ed164205ac767406782a6019a257c4c70fb9116e271845a893f15a4160449b87fe30620e6c1cd019d08f628f823c89231bb46ae448d89f60f62223c2f90ca200c425e833c888735d46cd82331acd0fbe1aa907687b31a542c484e88693006c1e242a580ea0f120a7c355029d06fe03a84fd07b2140c0df8349078a135c26687e907a906fe27c84fd09d60a940df80bd0c520f521ecc59705be13ac41881be86430f4c1ec84c90641073e24888b880af14bc01581cf00ad0fb62aa880087871f94313887684ab18a4316825507e90eee015805683f700ac0fd41d58aa607521cfc02f20750d2627c80fa8607193c24684f685a700a400a8a4e8523133c214406b804a01aa139c075003600341f783ed150618a43df425b8036074212ac00107a9090620690d907a200042638b00847f1a1c24e8a82843f18ec00d83c282430f441ec84c9024107f621b84dd200d07ce56c80a681eb194c27380f509d507c632880a70a6203d427341e780f6165c14840858f7202120d7c685025904a612d8882810b02142f084af0936192c342887d07662a0c03a81f1047e00a40f982551782087c08981af03fa079c29283f107f204a4833824104b64414449425b8ff217ec11c8f6c848323546b841e789361a1403a887303ce112a0fec49b0d0a095403a844b08a2126c325852504160fc20d7c4af03e6192c24d868504aa2f0410f811300ea112c228887303e200a411f8a83010a178443e852503ce0fc41fc81af03fa1bb471b41fd89e20eea0d7cdbf1d4206bc81b41f389361a1403a887304e6021426c85e10c960e7c2d083f103a607f43a041eb8dda3be20d7cea11a8208d475840a3864e1eea042c0a3093602144398685088e192c003821907e50616161834f057d02160d78085030a178403d80070f6617942d086150936192c34286910e3a0afc16182d10d71079e24d864b0d0a164412a825b114d06160c281af8d0a27fa0c2c49b0d0a08fc042864b10fa0ecc0c28f851c3a06bc7eb41d38bd2127a0d7c2750d76174c31941858d0a192c24d8085047e07ac014887d076606146908d7504ea40e48338d66830b028c24d86850896114433240fd8cae295c2f140a3810a028a07dc5890d25028e24d8685014601d422540a38146126c325868501fa1ecc1f890fd000e133c757887301f606bc2f4869081fb028c257849b0c961a143dc8eaf029603ec07e86910bde18ec18140a38146021624d8685030a112c0038084830b126c32585310f660fc400384cf10e6162426086948147126c051807510e503f632580fb035e17bc24f40a38146) (ReplayFast.packedGroup 6 0x3b6c31b83cd020d04fe02283af0c6e18cc09f83ef083a3c4a211c73f0585107613581f915f20b146aa81f5046e08b4378401f824603e417d834f003d0fbe2809097164217942bf43cd879a0ac62088118827f04fc1588ed4827f18dc1d78013210204fc0f5841c86770b0c0c2801e856f3a1c1aa8e8e83d718dc1d7803f0bfd04fe31b83af21023b5476d813f020f0d547684045808a041c0f5833b020e0114009870d0dda3c6c11983ef1e0a0ffc1df84f1056e390a1f7cf1b1e3e1164332887b1ab90cee022810703d60114083870d00261bb41fa8f1e848b13c41e084df0489041e08385251d9d041e009810706763c44789845907de1eac77e43ef88b22d6443d8d548677041c022833b170a004a19dcf1706c61342083c01307de108a019c2fb0a72041c19d803287df01142e985db002617745c283b507de38fc2ef85e188021f7a2efcd5911aa21ac6ea45dd970a3c022edc53109d6139c0f78bfe8ba7004c5c28ed88b8303e417d873e8a6f11dc1fc86e708710fbe84882d70f9a0fbc11b43638a6213ac27383a317fe1c142fc8bc10c1a00a421742278a6204542754045808a0d8c113452595c23bd2113cef515c2089a1b1c045044e004c1b185370a4a2b8412f8f008a6f0d8c022822700260ec4292853709e216dc3c1885d068219ac160831f0f862a2471f85071ba916de81c8a7504ee16461358f1c8a6f08cc803903702d635642cc8dd48a5f14e417d88190065149678b900704d613c471e909304c1141e00b85f086c7011411380130a0e18d439b83630f06101c391851305ba0fd40568f0086c70fd431a83628a0f004c1d883ad0ed60fd412042279d9e004c0fe8ed8808b089c022810d1da912c63d584591e250436788823301163c4a022c227002601140868ef31dea08cc1da90371b960de44358d4e821b004c113810d09622e14268c8171e0112c65c28f168933126422c868f1e322e5477f44999e2e3c74780843388fa4112086c013044e0114086853109ce029c38086f50e421d6c160410d876a41cc0868ef3065e3bda086c53103e6090420d8029111e0432022cecf1dae10cc76883ff008910ce29884e709d613b4382802902d6352a0f9c45903e5089e00982271de2108e76a83f51e25107678987451e290fd61358459166a176a1bcc26b15f1089e00983b50c6a41cc19a822706c62e143a28ef686c73c0478e835588fa09dc3b042279d9e3b641138ed0866b18d41da85ff0a621bbc3ab84ea860314044078b2107a2179440242b18c6e140459090970a2617942d182b107a20fe420883e51da1082600a820885fb1b5423e82770d5109066ac80d51e39043e2808241021d0b8613b847d1fe61d24355429f88b22b3212ccdcd10d635420fec45903f9091621983e6847b01c48984227875a3b6c09ac47d026906e6017823d07e901161da81b9008a41cc76d41df8dbe0b0a082c2c50b59004e0828847002506ce0a1822d060104167698ae11e15038639b865105f2077c0708899106a22fc31c878e80cf1cdc31b8651006a2b9408287c1036614dc122806703d2226a082c03515f6089c35b867a80db428c12c40678ca20bf402783630c1d00763a782c08027004c3eb80130c760074036829f1d120c7477d851b16760a7c0368013003a18ec1708ee31da604147848233002a0ebc86c85070dda3c3c8408f0d1ffa373c01180e500cd0c7600a864f0413104c014820885c33b8c76981051e120b3611982b796d61f3214fcee31da60414784824384661f8a082c643002618dc1d7801d08460b8c00a806d0e6e134403f884b0c1a0adc374829e803b3b4c0828e89003a3c246a9806d0486134c77d424380da0a7c009863b1dc621741978f0c84131b0c1fa41198c860ebc39b812d049e212c1c88311062a22643918639046e12643c3401d820a3a247718ed31aa608c4009801d1c760d1c39b86370c860ebc319824f10960e64188859110c904167698d531dc6020e11887e2803f219c32187370b210076009801f075e18ec2e887cd05ae143c08b811913ee0c74041813080273b8c00e80131dde3b4c0828efb00da082471d824305ea0bec744846109623c242ef83f90c861cdc03f867d056e18643a78335053f1bb4787424380da082471d84f1057e0b0c2db8f090bbe190c39b87270e46144c1bc874f049a2cec33e420985ae0bb43e6909105ba0bd48018f090bbe190c39b8209046e0efc1aa83f9009e093433e410580da136408282dd05ea090c14f90031e110a7e20d864f0e6e18d420e873d0cfa09343a742438052193c16b90031e12177c39b829f0dfa08dc3e0853705c1041615f82c3058a04143398f08820b193c39b8635033610743a086390cfa19dc39f824d105d00766a9806d1dde3b8c26c810505aa00f41ae9089003a0b7471d84f113fa0a5c7848efb0283199c39e41059aa63b8c08282dd04863b8c6a98ed304120a5c77d814110a5053e37e814f046d082603684ed09e21bf416b8e3a828308c403681f7058a1bb416082370ea63c3a082cd5300da0afc3e682cd1c7613c414b816b077e3bec78483f9049e214a057c14109d501b6082806d0027004c01e406d9e0e01b427384eb1aa6047405782dd1dc60824121c9fd1e110826783806d020a13ac16a82c10d5e08da082c1051e0e01b427384eb09da14bc77d8b211dde)) (q (ReplayFast.packedGroup 6 0xb5c18441d9843e076222ec01b023f047c52441d9824e07640b4845d090a0ecc27c820d10d604a463385251f6112161d984f110d60f042288297077e1af41ff85b688bb05a40ec820d076621ac24288d883b301d4093868702d2124c253845d03b2149470141d98a3601d410686870b660f9c23b844b03b21c4481c8fb0894f129c6d986a51cc5129e28d830d1b6a2b541358e7a892705a409380750766124c25384b3896636fc1218e028967083413a9037207204a482d8eb0894f0ecc27884b30c924204266804504662b8425344cd876613dc84044b380ea0f6c34381670782114414b83bf018a112c1ff858f09661334152800f0b6f0f3c6d2449382d2049c03a83b30b9e192402285b70925173e2db8db5065e36e22dbc20d04ea40dc81c848520b638d20cbc687032d016e330805b008d168e46685ac881f367c3a28d9c872b19240224169876605a20d3c61b0c26006c236840f07a60a4c28481a6824f0e5434381270aff193c1104127872a08a420d80850c9e15fc0938d2715f209ac71541278c9e09dc16490390e8a049a2bfc687076613dc31944d18c8a134227bc2750d7640e409341d1802e07421cac3950afe0ecc43585a30b5a2be4162826b057e13dc7e245a39b1a1a3c6c5459188a21af22bfc39511aa14e6708868f1c1d13461d9834a872b0ecc34384f3072a1a1c1e784d10a0614e43248f9a8a7301d41d9886b0c8619246c787551f8e13d42028e6f0a6f12dc89844d1879e190c32484d08a4b08cc46c411f823e02e2281c01b023d13462688fc68173189c3a1801b08da2a0c05c80c4823f01d43138743209e2a0c08f88ba893323043664395872a193c24c44ff80463faa24cc499072a3f04321868f1f7d12661ca85950d0e13ac274871f0e320afc37f875e87bb00a4464439587661a1c279839509320f741978fbe87bb1a1c1d983dd0c6512c61188ffc87bb09dc03a83dd08be40e46cd449985920b1c3808b96872b1a1c1d984f30729009601288c8872b12642588085072a10743528e20896312642588fc30d4a383427cc6bd09bb128c0ec44b1904e12c4268c6a51c2512c62ca82c70d0e0ecc1a6c40b0699126624c873b1f7d12660428fd9083b1654053433b8466233436543018c9e009a13fc02704fe0c04324859114e90c063248eda857b1d3c15e427f8026009c13f8301021a00fc76a833b0ca23b9219dc32f1e210c0613f802706021074197833a883b193c77f433b8c9e3b4218dc51316410c06328864f1dc1043619d827f004e004c20e86510c92220418084b1021a1244774410d8c5e189c119832f206e3bdc747831b1c8212ec0864301804e1924328841d067609fc261801306020f6c24c44c38026009c324841d04fe12c62488f18893f005c80b441d867609fc01386510c9e19247708eff065e3c0a19dc27f004e18bc0098ed70c9e3b4432886491d9a3b6c457847d1a964114767801509fd09fe3218026826b04d484b403f88fa10e426f83e6804f0cec013827f007e1074009849f05f21bb4782851b13f20f9c6ec847d0cba3c8224fc6ed1d210cee451803e826b15847f74027802604d419d827f007e107417c87bd1146130c24f84b109a2146c26e8027045609bc35d87a289bb3fdc6ad44d185f23a3469e826b09a112c62588ae108d6100c78b44d1804e297a261c4d90c6e038456f44b195c23a3224fcae11e01107619d841d15c23c4a20ec135027200fa1f7c63b06350cee09a803f05f20cec20e43718d763c4a13fc447007d037e13f80de826b04d401f824985f20afc16182c5063e07dc116905f06dd04d609a870d007e0be43de88a105863b6c016831f103e371a09ac1351de200fc76a82491e22004c1b884b11df90dc676a83711e25092600982f9049235541f78efd08022ad478943ef85f21a04307822d04de07dc56d8262826b04d41f7803f04af0be43b187af0586009c19c839107260dd412b836e87df04d401f82f90f5e0b0c426872c83230fbc1f34135807e04d417c87bd0ec60b0c77b802d063e207c6e54135807e004c09a85310dba14dc0c8449188fa3fdc1f7cb2f087104d600982f90f7a1d8c2ee82c307de00b418f8135103e375220ec4dd1dad080621d8200821b04346ad4371806a0dc21f7cb851e390c062198ee8807f00fc7668ae11dcd0906273813f8dea101a056cb851dcd01163c18683042a084c16e826f20f2173c368403f827e011401f80ad0026090420e870d0dda1a3c78f42b78c76143c16b9091093e20fc3854241960e09042db82b685fb18ec28782d716a2424215bced11db20bf476d42419dae0adc78b413f808a04fc104c63b041104fe01f80ad008a04fc1f782410922090418043ef9aae0fbc20ec6ed1e350fbe58380d51e310c063768aab1e3d0906583868f04810ade3a28f18827f130c76b41078c26182c2d188b4807f02b40228107027e00fa086c86b1bad00fe1d7863b0c66043431d839d007e425c5908015060214b4290842d0c2a168a09fc045015a041c31d806304123c446aa8aab1e25041e76a8ed711023a140318ed1076e140459084f90a062b4c6a540ad8026011409f8107079a007c38687370c6e1bb47828e911e3e146c0564107820e18dc1d790810e6e0f3400f82b707de0d5428d8f1d015b02b41358ae70d750fbe78187451e01041e31b83af2102) (q (ReplayFast.packedGroup 6 0x389a087c309021e054c13d82fc861314e411883b5075a319c709427391aa011402e82731a3a347c2928d23021e346c5c28d2484e709cc0dd804484e709cc00a839d008909ce46a804504e6034c6fe42fd95c23812139c8d5008a09cc069853884e709cc169c8d5008a09ee5c283b5075a0f3c715427391aa017470580d30089096621d85f8848321742988240816b120c05a410f8c8a18dc087422f8d061e0c32484cb0c2108a61da812c82d305a4027419188fe0642069c029076a034c00a84e281a700a405385310836034c27342218a62206a0ecc5d105fa1f3438a8a4882df1cdc80e416d8a261bba0b4c6e50381031e3258a48808b07641a480c700ba0764022847f016b09d421c80b502de098a022c0450a4a3f32022c6430c6a05a47e8816d0eee01120ecc0c711aa01740ec852515c238920ecc1530a7e00fc23b81d90d06080e5708e2a83b3190c106886703b21e0c0e087cb0da21b9444582c283b338ac0fe8e06834f18dc1e8416d87f20f8c1f284770a260704337840682d3190c243827b0ec1031e06388d50691031e02e88d5018e04dc0b68168831b18ec18e416d82da2b84702863b10ba38ac06a831d1a4905b61b285251c4904de70b868f1c31031e46a805d02a605a409b83b1041a0eb40638e050e221aea063c3b1075a15cc21c829d08ee11640cd80c682d32b84708415395c2386209bc01b04062cda093c3b1143d031e69280d51c5502ee2d486a51fa502e62d686730811024e1b28e6c80bb1cec05c805d018e08840498ed48173017406380b9026e3b5202ec1530126054c413815300ba031c34381271de207642368503017622b42108adf02d9049e02e80c702a601e434383b3024e3bf40b4886b1aa9049e43e812707ba05b678a8f11115e35520a9c075044a01740638153026e37420a9c13704ea0dc206dc093026d031e0638093026e031e0d380c70766036c4358d4b0d0e054c0968ed682d31a1c0b640db834e031c46a8dc6818f087c0d380c7031a036c1d9886b1a9e05a47798aab1de905a606d83b310d6353c06d83b301aa0eb477b40db876621ac03a868701b605b469e81690a360c346ab40db876621ac03a849f02d2046c46d80db097234aa0c6c0c7014a069c34383b30afe096406a8f0304520eb40c640db9d16009446d8d56818f069c0638dcb04ea1aec77a40c7834e036c03a86870766031c1178dd7075a122c6e9422f80ea1a1c13a848b0d7613dc0cb8f16818f01d41d980c7091604b46e940c795aa121c13580c681b723546e68dd504d60f7457c8d14818f09dc56a80b5206e1b64823826906d208bc45480db0165024e2cd85af00f20ecc0498337018e43ea082c105147d08a635e887d08a21994776418d9dfe21f478c41378b5e01ec2cd8687026e0cdc0c685f30ecd063688b8337156e063205ac275016904de03d859b0766024c88b8337001a04dc0c641a789b208820a5c48707c503c6236801b00ea1a1c1d982730296069c1e1839b01e20d120d3c07504520b4c0d3422180ba088405c845d1e6e1a1c1e78f570d7a030c26e42218172088422e83d300ba0f3c184846f00fa13e4242cd6d046a100c56989fd009211ac28982dd028e20a474e446f89f23cea1e9c68700ba0ecc1e783ad07a511760b48221017201e402e8687079e122c184c4f91eb9088605c822106121c9402e845d09f23d1a22ec05d04423ccc7a1805d00fa1172184c05d0d0e049c1848463879e3d1a22ec8af1ac5088602e82210e4a3d02110c22100ba0f3c392845d00f20ecc7a386bd08a219946b184ff152e392222ecf43010a3d72110c05d0d0e049c32a83b30cda17fa093c645044102e602e8687024e05a446a8de308ba02e46ee445d80ba0f6c03a868707660edc0b68d17001e412c231412780ba1a1c1d988d51bbe049c6f2805d010a37a41ee88af1a2d02e605c88b0889f0b7457544438a361ce21e9c8671e750c2634380850c822b7c79941278f22377a08fc8d51bbd017602e81d9023e165445a411f80ba047c093816903b21a1c0b383d30886006c2368a830176142423b830888873e9c119841f83ea09ac7d443d382d201d4343816d00ea0ecc43583d2854b2b846ce41d980ea1a1c0ec844b089e163c10d41d980ea12840e7821b083d03161e78d9e80bb01740b4811f018a1cec15281d90477387411d8914854b1cec1528dc11c3a1c4c6908aab1c3d0a9629986a50549031608f873b00ba05a403a81270d0e0ecc062848b1c3a2bac2d982dd06823f62062c73b11b603142dd82a59d861c4c6cd405d823e1cec093816908de1a1c02e81d908ba38020ecc6870d8209d423b903915063e9a02ec73b024e047c0b4846f00ea1a1c0b381d91b82017470041d984ea117c81b80c5841a08cc22180251d85017600d846d1506017401280c5083e0764152446f80ea1a1c39d848b1c3a09d435d8fd687a7122c6cd434995c2387a10ec45104390a4e1fc8265152a0f7a05dc07508da2a0c0628a1301760d220ecc293111203c208fc1d9023e01d41d984ff02d2149453a88db0b550c2680783d2823f0c240ec8687002e047a184c1d9024e0c240b481d900ea049c1d984b30d0e01d424583b3079e1f146e18e2708d3196c8404309841a0f6c08d8075076644c401b851b0d0e233c23b844b089e11bc23485610b1e0154270815b09da) (ReplayFast.packedGroup 6 0x14bc29290071d8d03ce00f80f303bf149475d40f3813213c4079801f008a01741b5812302020b1421b85ad08a219cc1e18d8a813313c400f804500ba02642978ebd065e0efc2b78ec08133011402e8eb902460b142d683bf013236220b3c01f00ba236c6c941018ac215cc13f8337116d02661fc81008073059c01c88db008a141c55282ed059e21b402784d9003e011402e827f0ae61f3c6a18ebb10d2005c072886b004608cc154806910c61e643ca859e8073007c04c80390a4a39ac3128e34813301140ef8e3106d602620efc5990c4a34a204ccd311c6201c4072800f05f6026413281de82cf011402e81670a0e1f3c75c41679cd214bc71940c18c860d5205bc4ed0f15007e00f8323016e011400f8077021218dc1d780c1020a02e657083cf1b5102de05c80b681cf10041f284db052d02e6552801e816f02e405b801f020a28fc6ce82c5070d02e605b80b9003e041415240b9816e007c05c81eb020a039c0b341eb80ba07ac2f0805d06e228fa0f5c1051a6502e605b81eb003e02e451f82c50b5a059e5708d38817313c40b38a3f058a02e20f5c0b7003e017451f82c5020a0da20ccc3b1205500460088077033a1a2a080c1c5028e03fa073c4f1048a0a6a05cc1f9078209a422b8453077e03fc080854903321ad405c40b7803e2a94022801f222e28fc18782c5066e008c03b867f001e03940fb822d07be14f42138425038e22dc28680b7221500ce88b8a3f061e0bcc073401f806607ac00f413780360e72019c137003e00cc46d82a595c2360a09bc2d1003e0ed409b8491170a1a5c15283ad1b510b4602e88db054a2b846ca42a5803e00ce1da886b0089007e019801e84f708c420f401f803e09ce46d82a4841701c424f41b984160712019c01f008a06e43208683004618d41d68383001629d413280e5013200cc16941b995c20f3c7ed41ad95c23f3a09bc04504f604dc3228553035a06e209bc27b04e604dc00f82d115c23ea2168c0450762007c1d68645005e103c2d683cb058a2e5c7ed427b84e604dc13d83b9076a0eb41688b851f910b465c280d51b1909ee00f816884e709cc2cc804484e7007c1398044813302643f0845484e7054c0b4cae11f81054e1da886a826f01740228153026e09cc1684153803e017402281690dd6054c7dd416980ba0b42084c3af0f59030e14080d081270b3c176886d10d20a04027401f80ba09fc00f80c3012605a4084427390ba12a443c8669038105a62b982cf087211dc176886d02d10426570829d08a20f3c13d40c380ba09fc02280c30212190434185730caa2b8453a829d04ca114404f80c10706002c3d290908213017413f80450186020c57083cf0a0e3f22041c5730105030e06188db11b22b841168d95004600cc75f810908d5030e168868315c2214c7de4033802205540b182eb049a03a4032401f80ba09fc019830907a60f3c570829d08a2007c13d8683018609cc759427b9f6a0b8c46d8da8803f007c13d8fb487a70c2402e827f0ae600cc02283d30d06030c21c8ae108ee3e640e0885d0cd221e21e9c3d3005e0fec43a8afa87f70f3c5708fb487a70f3c5708fc887732b847cc427b8c820bec13d430980660174049cae101260b4657083cf1fa9024e34180c31f4500ce02e827f0066024c2b9808300ba09fc0498573008a0b4418484f1077200bc32286a287730d94192c8db1b190c261e98645005e19541e783cb081239fa168c05d04fe024c1a2804481270114052805d0126236c1e782d11a8a34cc5e48bc708d6233c28d84f107fa0fec27083c10ad60c92168c3cf11b208b418484f102120efa049c3b7008a01740498137005e2b8426c8d950b5a199c162873c826f362409b8af88127011402e809305260112049ce6903360f3c2548e728067017413f804505a215cc019808385360a741dc87a68067024c1b280330105102604f885c8107020c6c643d39a622be41358e6c812715cc04984f1086e11441e1c071001e039443583c9078a026c2e4886e812700cc049434594ea187414e42d191b60174168834502460dc61628369870e36521a2c3cf11b208b4022805d05260c260528c23183e0f7c1fc83e307ca0ef41df85d9096a122428a84ef0ff90b4602e82d10c4a3622168c04501ca003c038812305a211541c4824d10bd0a4e27883c108a20efc149808c85a71f3484882dd06e62444434427388d60e54101c22d02130fe43fd40458212011205fc26f0d0619243c18a35017d011602e804504fe28fc16282730ce60174022827f066e445c1068e171c4a1aec13b8e270c921e0c05f8a290f95054e1da83ac8213054c02e804504fe083410186410d060cdc88b80f90f0602fc3e58593075a214c37781091189080e02e804504fe09cc19182d3040638843a28e1e84070174022827f066e080c23e8277119e1aec07c8dc485a709cc02e804504fe08341698e131c560f341fa8e0685a7041413b86bb1c223494039812682a70174022827f04e6054a0b7c64302dd09ee3c1872c84e70174022827f089e445a0a9ca3f058a0e1c70c413784d63ef2019c6450065043e1fc8118808b236c46a804500ba043c09b85251a4609ec2928b851c49043e02e804511aa043c0a9849105a609ca13dc1611c0509ce1da83ad1c0e0584693410f91aa011402e82730612043c2928241079e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac68f406d807602ec022806d011102ee01d808901a607c405580f501763df4298875d09ce00a4276816b1ae503d67b486a51f41034e036801f015b2b847bf406d90ba00d41af864b00da20b2044c1830076022419180ad1e6a14c43ae84e7005213b46b2816b02fa3d32056c089064600ec0568dff0a621d74273802909da347c0be816b1c2d02b601d80ad0eba00a46cb81f10a663e02056c3cf0076022419181f1040214c43ae80291ae605f427384ed02d63df2044c03b021a02247a78de11d3202b479385310fce0472056c65301e9022601d81f101120114327817d02010226108864f021a0f6c0698679015a0222069c0d30a620222069c01f1f0214c406984770d6508467d282019ed21d7425880291af907ce20a80fa824b08e420284b6816b165c05340ad9d32007c75140459be201146f0405b88ee1f6a01dc2a300b602b400f803b03e60f3c6f4403b83e6016c056803b024a02b4191843100b602d40864125803e220474e403b8862016c0568323021a07cc00f81ab040214c408e875d05ba00a40928d6d04ea00ec108420189061b120f9c241015b02b43b881f304020e746ee4201815a02ac29884e703e61d740148d1705de37920f9c0ab0a6202b43ae802905562c847018d1b15563812056c8d500b502ae29884e7014e16f42988115112e13ec12c40898746034a02dc1f100b501b603685530401016e02d81830112029c2b0824100c602ac5c28ea7015a07cc14d40d389ce1afc1f8405b8306016c21880d30c9e0406031836281a7193c02d8221055614c43ae80a701a6139c00385610b1a10e423b85f917820fe4080840d1d42395c6b8910506ba04a2155c531014e139c2b084ed087211dc3a385f880b70a8c02d42a589da144c40642a38ee200f200cc019007903d601a80f5105a144c3c4429b9f221b846fb405b8caa0cd402d4293810a0c0a08ac6430229070e3c181c284d3076415b41bf803606fa12fc56506b507be12181ee84a70aa415a41c18e1e070211fc39b0555088e3db822281e308fc078406780ce0f32090c4670241094632287c0848b00043e942438b7a116a113c6510b7107ae1da9072801b0ed400641dd8552230a0ebc6511029007e0f6801e838719243e541c18bee075a0c3c6350f1905f6322822681573dc42958dec80b7018c0f8805b1eda2e147c6405b886205f432281f1030e130c29884e7074613b405583f10e8e3a847b9805b1bd9061e0c384770a6212f20c3c5310c8a139c27583f10aaa16342c0843c820301542c084e50b92061a05fc58106d9016e193887e806701cc30481a10b02061a002c005079e0174019827f222e0b7400f805b0b3227f46b6405b866e280443c854f071900ce04f801f0a7e11dc469826f006603cc79d83651ec100ce341864b20e9001604f8005079e007c02e805b006609fc88b833705ba2bac6f480bf042d00ce00f86210a7e37a423b86830065016e00f811e800b0f3c00240338c921e0c12988d2800b016c2bd809f003e01740e1825f020201c479d803304fe0a7421c845108ee11a40e080f9024600141d488848387017404f857b003e3ccc7a3803302cf09fc14e84591e89016e1e7809f02ce016c1db8655003e3a5c74e83ff072a0f8c186822d046a11dc2898d3f0382101c1ef84d50ab5016e32a801f041a11847a3880700b6358c01180e5001e024c29e8251102616d202dc235080a2d6402d865682cf059c00f8e9d02f63a520b3c0710caa007c0b38f331e7611ac1ca83f90806161c2204167803e04240bd84851e8d027e00f8039003e027c1d890810c9617542eb8b5908b221ec6b3415b8a262d22082c74f057d024e5528092813f007c04f8f411e6e0ffc067c3bd08b23d5204fc01f02f600e61e78f56803f1494022801f00722b841da88db10d6368a01cc039003e14945708fd6810721e425484c510b900e60418039003e011402e8525019e2b84082851b08d60fe404f827f00ee445c08482dd0082368a04fc51b053a123c22884ed013e0f42082cae10a4a007c022801b0be23f12041c0390a4a056c28d8105003e0114052805d010609fc03b9117066e0b74570846b07ce010423b847b042e04ac13781a90386035c88787c9004615843fb8d8105360a8c21b40838a36020c247846b07ce0774662847b08f22b842a0829c82b7041408d801f008a01740b3827f147e0cdc43282c515c20f3c0ad8023001e03940fb81f9045a09942e3853c82cf0f3c570834502b7027c46c82310eaa21746c54105803e0174067cae11fa500e601c80cf0a4a0ebc00f8045079e15ec764886b1a8e08c41ca40cf8072033c292801f008a01740b38eb1010609fc51f833710ca04141628d4703ee008c435800f01ca08b429e83df00ca0044585879502b603720b3c01f008a0174106816706d609fc1e783451f6204a41ca41df8a26200a0b3c05d008a007c041827f020a059c1e780331b49059e01583db00ee28fc88b833710ca071c16282f3116e442c0fb859306b208b4007804f147a03a401983df0a1a208425640cf8a4a007c022805d1f423af40b3802b001e039446c8293045a2b1473840398072011406780f3805e284a067c01f03be0ebc17d8469019e007c1e78fc6813301dc08440398072007c04c852f0a4a3ac204cc01f1f2e090c7564039807213c400f809901e6) (ReplayFast.packedGroup 6 0x1e401583db0802111c02f83e50a26048c17d86430e5205140a18727038204ca086c2ff0366075a060cecf018203ee2238f22818301741948f3c8133001404c8f351e963594200814b1bc2084c07d4099800a026406081d501c2043407a41d59e6e06fe6b3807d1bc504362a585a71a2d03d669f807d1b7503866ee85a71d29030606d83db0182069c794805f04ee190c10b82dd037d030606d80c1021a152c06d80d78dda3a7a060c0db10a1026606d83db088e040402f407d8802052a002c00502c20014060807d1e9e35b404c80e101ea3cbc74e829b0ac202a421c88d31bd211dc137839d000600042f381d501ad03d674e829b0ac202a40d38de881c335b4149883d0c8e03d47ae4099800a03046b680e11d3a04e4797800501820c8c04c80c100fa198c7ae868910cd0a6e27484eb20d213b4289880d1ca5069e016876281c32204002409987de394a002c0c11eae01f47a780e101323b6c3108de9034e001479741a781323b6c3108de900461d8a002cf57053a11441718f5d0dda00147b24099813237a43768f65222e0b7412a8aeb1e5d0386060807d1e9e35b40708edb05363a7428d829d08d6123c569845107f213b40d38f5c8537111c149cf2f0af623546f440e1818235b40708e9d05263cbc28d804105ba1bb488b8f6485271bb44128f6481c303046b6807d1e9e0384797801b0af637a423f82750cae3d7431b8a3a81c3295437d40c1818204d403e80b50272030607080c1007e09a612a8221879e3ca2060c0e104d2359c1108f29115e3d4c31b80c08443359c23e854507c610d47a983f908a218dc11083d484d300fc0704259919e095e1e78e9284831df413f409f80e6027a110c0010ec5038603e8f4b01c2074e12a80b481c301f46b280e103a507ce32181be83a73a6405a81d31c96077e287826905ae0faa0e9c51b158e233c56982dd090e3d3415f82c31bc2191c38340e180fa02ee22380b5879e3c9a03ec3db00fa02ec05a80dd8c6e038443340bb80fa10c41ed805f0c6e074c32182c902021efc1fc81df01763d642358e9e8177037413b80ba81bb1bb406e41d380fa036c0e981df8df63d5a0e9c0fd079e02ea0dfc2c30e6e1cfa080c6430e6e170203ec3db00f903f61e78f30816b0f6c218805f016a03de32888b104ad03762bc8ed4816b036c32882f9060e108c37c863b209d01f603a81be80bf01f402f8f3f1e4a01747a480d90dda3d0202fc07d00be3d3405a8f4b01ba3cd432486ed1ea21e0c07b40fb88d63a6207bc4611d32077c18640dd9e961bb406e40b5816a07cc7a640b5816a3d3206ec17b1ea102d60b08b21098e359202fc05f016a0ecc3768f310efe036c32d834109f23b3474982dd0886376a02fc0b500ba136434283b30dda3d7c32480f71e7a23546f5805f0d7a074c2df85a108c23a7c0ed821281b31a1403a83050c46123407d40b5816a3d4c795805d1ebe1a140448ed701ee3ce446a8de50d7a128c228832704c6185c137903d1ad102d606e8f29016a036206ec0b501fa040402e80dd0c9223546f1805f0d7a074c1c7410191aa205c1d9886b1bb903f605a80dd0202359c3248685080603f2080c8d50442017c2518101080627f416e82c313fa195c2f182dd04de1b4c0c284988443205c6ee40fd8a3e0f8a06ec685011202d479b868501120ecc32480dd11aa21ac6f140dd87fe1a146b388d501fa128c6f140b58d0a03da03ec07d01ba01f402e80b50df60f3c03e421382460bec01581c70fd60b5c17342118dda3d22100c05d021904763768dea821b1bb46b740b580fa02d406ec3cf1e9d02d606e807d021a118c2cb84eb0a2602d408e820111aa3792100c8d5061a377208ec597212d02d608e80b50b2e13ac28983cf061a3cea05ac59709d213ac2a6807b09fa11b405a410d9e823d2c7a98f5704023d4c08683b3004619fa086c8af1acd037603e810d1e963cfc7a680dd03e7205c79a40dd9e9e3d340b080dd1ac9043603e810d1da23d1c02e83291e9106fe236801b037e0c843fa41218a0218ec09083d8821b01f408681f28403378c24d8f5483e73d5c76a81f180ba0ca47ac410d821a01f20bec46d00362cca086c17d04b604320bec2a1021b043408ec3cf1eb904361e788171e7504066b084410aad037611a840307c6084c35085e280fb01f479340bb8dda3ca205ac1cf089101f67958f25016a01f4011802b1abe3a4c20180bb08d63ca205dc02305423cac6af8403017501f605a8f2f1e4a037479481011e5201e4086807d1abd0436795854508ee3cb436a840315a611ac28986ed1d26197c798872b07ae1cc2080cf2b1e4a210c79181011192357a080c3e907c903767958f2501ba01f46af80f588060c6c1f240dd9e4a036642180bb8aae3c8a05acf2f1e4a376c2438f2b04f2434c79640a781b2026a04fc52b090609e42c2881e80db027c00f8f5280c701c42df85c30d15001e003802f0eb900ee1168346800f0a8c031803b016a00ec036864f0a621dc43ae80a70176139c00380290afa1624149881b0bf22f0421784d701ba0f12069c16b1a3102ee26886450a62029c273857d052617e45e081f281570c9c40f40898b2e01ec311406d883a00ee01d808900da09040558f351e9a14c43ae84e7005213b40b58d6480db00ec05d8dff00da02ac01d8e170a621d74273802909da)) (q (ReplayFast.packedGroup 6 0x194401380050f7a088a050c2490002004c23f825504220be4161801308fe0014328904502263d4a009c00507b603bc00981c102d5004e07780050f7a3d440098763064e06ac12a8d650f3a05c430b8265031e114405040ef800a09540778685034a359c200825505f20b0c18382270ec60ef4228844d089605fc12240ef9e96095434b8d64800309240008ddd0ec6095401a8d171bbe0a5c27883431b5d0006000800505f21d8c161803501470c7c40f8f4680031ef442880a3000213641ed816b08c203ba0b5c2f9030a0b0c3de84470ca2213419c87230fe20e441c982850aa20dbc29d88450bda19c436640ef85f20b0c18f8185057e1ef4198826304de0dbc18a804f01de22ca089c0ef03a9028e3de844701ad00061158001114a3cca000c7bd05f21d8c12a82bf0586061400080351ac60c7c7a480a31da2098c198826f06de08b418a804f01de3d0c202816b0d62012427681131c9108ae22388a51d2d075618f832b0662098c027826f048d044e0a3811283830be416187af060e07540e086b90dee3f9a111c47f0fb60a7c7ee42218dda38b210dcf9d0dda3e52108c43507c211646b542039e7235844438f348403205c02141f188fe10e426f89f883cf38a43768e1c80ff1b8c03f41d78e6e1c0c44d884083ab0b7c0e041d38c7607061d9864d217d06fe6d384011f6506ce290889c8353171423a41a3802a394a0ccc2d90345065e2cb80e683270ed4279414b802a3d1a0a2c86b1b29047e00a8f56821b005479d410b802a1bea07ec0e5001e14f207bc0e50a3901b628d8ac68063090c08a40158d36001400a800700623c94036811e80631a6c0028015000e00c41918ed1034e377c07b8f3f088e1b8474b40f7800e392416384ed021900c600a80070d3600140368ddf006203c646a8f248063095400a80070d3600140368f491c92042c003869b000a377c6b1827901e23cfc01885791da103c6003869b000a14ac2b08447060e13a42228e968063001c6b18597006213ac27482a51d2d037e79f809f970a3d12036c015000e1a6c00281a70215005600a80f1044100561e780df0d3603dc00a88a5013d005600a80df0d3603dc03680fd1e4602d48038f2c81fb00bc32782f905062124115826f04c60c7c15e406d914a3c9a00ac69b01ee037c0a2806d002a104c014864f10ee216c1b383f280db03c406f869b01fa03dc0a58f291e960ac4036414b81be03c40a283cf013f376c7938779013e09fa0a2c69b01e603da099c01b033103c634d813281bf1a6c07e80f707621a1c06d805d0e4a03c406f8ddb1e523b3414780b504f214bc32785591d26064c23281ab133611dc131840b1782144418f85830ec903c634d80f701fa036c07840df8d3603dc07e868701bd04f654f8f6281fb03f4099822081fb04cc37680fc8267229407bc00501ee042e1e78f2481ef001407b8f3f02163d040d38ddf104a1de476840f7800a042c02e8f251e82392407b8f3309e2043622382f904aa3a5c15f880b1ac503de002810b0d0e017479287ff01b603da085c005020308447a040c18c7611cc3c5889b0ee902d672284f11e4502ae1018214813311c41d3407d81ae3a6a002c07d013237a4002825511aa3cba04cc099076a21ac002c09900fa001479d8d6d0802155c79d407d80fa124404c407d818202ac05a8de100fa074c6b240b5879e069c79340ab81321cec0808099018202d4085810d026604f424380ab0d66235412a8ecc815704cc0558e84827b371c19482551bb5043603d82df03ce165c2758513021a0f941fc83ff1bca1cdc3998792821702d408080c1013201d40858225026604f40a184870d66145c6a541438d2e345a09ece85015636ea099cedd1bd61dec74f410b80f6165c27585130216043640f831f0a860b0a085c13307c9040604c83b510d6026406081a7079e1a5c6af40e7942a13aa018c83d00620bdc19e81e70eda2414174813d0a46042c0b282c705ee0cf416181850596088c19c40c18132001405a80e71e6a3a546b081011bba069c0604101890e1acc767859709d213ac2768513101a207c723831f147103ee3a5821a816b220404cc00501323cec7ab80b503fa3d8205ac0991e9e001479d8f57016a3a742308f5d0c6a1bb40cb8f64816b026400280b51eae3cec09182d71ca603d654f8f60816b02647ab8f4f088e3cbc02e86fa8133026413480b5013203d423e825504b103d61ed825500be1bb432a83cf0c863c9c36b82c91e61039e12a80c1879e3c8a05dc1a90fe502d605a8447044102d601f80bb07b6111c02f864307660d2c0804099800a026479d8f5701ce35b204cc005013202d4060847d10e2359c4678d3e818311f479b88cf1d2902d605a809910e200fc6b340b5813210c40028f370482001404c8f3706d63cf42b88fee8133001404c80b5018203d47a58d650a963a6207ac0f51ace3b54200814b1bc6069c0f88f2881eb043407d80f508d61dec099c4011a2d03ee07d8d4a821b069c0a1840108d6095a07dc40108d63a12060cf351e6e030479180e180ba2142060cf37034e038205ac099000a030479a8d650802052c1f28de10a2600ac08680b48183030407d81bf01f604cc22381438402357a099c401088e0f8c24383cf1bb503ee42a805d01f503060608d4b088e357c02e82770af235ba060c0c10766) (q (ReplayFast.packedGroup 6 0x22f201dc03b0132010400f80930435035613683891931024e0708093030a0ecc43586ed003e3ee406a8d86818703546bf4093803e024c074812305f603e40158295069e030c1ba82811076013a074c3b310d60ecc00f86ed035e3adc6c384d31f65024e1d9886b0125018e09d806303821672070c0e901c102ee28d88cf017604aa074c6ed003e2b847db40e19f3e007c7d680e105c23eaa070c071003e038409182fb01f20d3c04980e501d1038607082c105860b1418785ad212235fc12e80fc81c30c7c5448fa8812709ec6bf4041813205fc01d8f3701c201c40bf81c70c923cdc799804102460bec07c802b069e024c00780e501de03a43c190790e4614a418c804f0502184411786e508520ae2074c0ef0056030c0ab80e881df0a241bb829881d30ce402782811585024e07c831f02fe3cd40e3864901261a0c1b5878304fe098c13e853e812703e4091834f00560bec0bf81c70c92030c18b87cf02ca0e5c2948726808305fc79b8e9500821bb479e809301ca003c01188070a7a08b41ca40418a3605fc0208d608187058c24a833881830bb40118aa5059e013c07480c28083010416e86ed05863cf418f8395041e098a04cc3af007602642bd886b01de007c0808ae10181040600f8ae102021bb4765410183be05fc106846b07f21bb408c8e811b56198c7ef40ef82d2077c0bf820d15c236747628e790462198c0a48049021e3f5a075c16915c2007c060c6ed1f95026631d81df075e05fc07790810af621ac080817f03be03bc075801b0c760ebc84081df02fe08347268e9b1ace198c7a98119013203041fc81e907ca1e140b640eb82fe18ec1d79081041a1bb46b78e9f022611ac0878f5e8123008c02a80eb070900ee0dd803b02fa0ed4045886b01b202441e785a31b09022e218817f041a017c0d780ee807705fc083801f02523ccc00281530076022a094c01f02fe077c0bd80ee820f054c0838129110202440dd83cf1f36361475a8e650cc608540ca8fb0838f0014799410782c2006c083419585ba07ca083c63b0542140459990d916fa133c083842d0b962c82094c129003600ee44081bb001e00ea02bc3a50a6a06f402b83bb038e2ffa094c3b510d604dc045c3b502de06ec01dc091100e00ec04585a31b0502460bf820d025100ee0bf8649076a08347998e951ac2391c3318f390c6a13cc39b824f00760242094c22d02521fec1f6889c817f02fc2cb80fb116a073c0ca40fb8b2e22d407d41c180e6039401184ab039906961bf83c0830f01c42b64113846a044c10a4185879e3eaa0c0cda11b3e0ca46aa40918c82001c33e83ed012104e6342863d027105fe844863d05aa0b741608215063e08b413082650409024632080910cfa1b8c215417785ea05aa0b7c071202d05ae19882c28297008c03b80cd038e14f20a1c411030d000e0018224822b045427540618e260ed403081bd0a6a050c0c082da828706f41d285350a0a2ffa09cc3b50a3101ae1fc806a824309dc3b4411d8c922444364411385ba192411a8403094a2b4a07ec02301f903de038868a81df00140a540df804603da031c00f00c5031e7948095834e0002022c1e3201100d601a80451bc600040038ddf000a0ed404a8de101471a1406f4095806a379c01a80951bba00d40228b851bc5025601a8045026e378a022c001006a376c0638ddd0146017402280ef006a000405180951bbe00143e687cf038612fc6dd40c7806a02546ef800502f6028a04ac0350002376c051805d008a02546ee80c701df36bc54f8de6818f028c01a80951bba00046ed805d008a424419b8de706ca371a04ac0a3006a076400a80951bd1028e08e8035806a028c00080ee8147028c00088d50242044c0638f231e4a005479780851e4e391454f8f2c818f00547978683018e3c92090c1130146000446a8f2502423c9c0428f2f04f21cbc848412183b23c8c21890911e5a0cdc22c829d04fd044e00088d5112103c61898110814700d400080a301df235479440a383e203bc00280a307b6000479383b3075a017a077c0a30002224206fc3ab00bd028e0f8800507b60004051827500be1e0c0b740dd88ee070a051c00507b6000402f86350efe1bca01ac001076a001c01a80a30c760fbc0a59081000e0a847928f4904ea15e45298ed0814700140518685024200d2051c8d5000200d40bb8f26806b001c0008035000a052c3e28f24806b001c01a800101e101f61da86830c9216541a682c6806b000446a8035000e017c32a8f270dae1dfa01ac8d51e460a7c79640138d0a064a000c0010492004c6f188a51bbe00143de811c80030be445282490002001405182c28003092400987bd114a04040008013049200d40e98000806b1ef4223807d04aa229406e80351e9635942698f4c806b11fc4678f530a8a359a009c1390003000412480131bc637740038ddf04aa050a009c0010492004c01a8f37000e3cca050ce9b000e3a5a01ac0130002092401a80a1000e0d0c0a540a1914a3d0201ac013000209243b180351e821d8c01a81c101bd004e2238001049200140098e9b1d2a09540e08d3f1d3211fc1f04013849200143de82f90002004c79b8f3d0586070418f8f35014221fc76740a184aa00140e082f90586001417c86510226080a009c0010492004c23f80a101de095410840ef8862) (ReplayFast.packedGroup 6 0x21424e80230462319c3768e830c9e13c43c04023810a007c1d8886b000e0f3c011404b803e001c46d86ed087e366427890071b55010600880170b3200e201dc0e5001e01c42bb8327008100e60038272803b005c008801d007600a41d8867f0072007c3768ef90a5e3adc2cc8e0904ea40e436082e51f6500ee01c801f0dda361c00f83791f6d00e60c6801f02fe00ec32a88db007100ee00386ed01e600ec135801f016e1a947ef403b803e05fc57c81f5046600e637680671b4d00760088017003a007c00383b1007200a433f818d1f5a3eac1948ef08073004400b801d0072001c090845f009500e60088017003a001c01c80c31f5500e60798010803b00e43258085003e001c1d8817f005219fc180801d04123eb47cf8fa700b6066a00ec03b0c96007201dc00f00520ec433f816f070100e60038039007601446bf85331c010146025800702fe0de40338fd68097001c46a8d20807700e4003803b003e1a941bc80b6807708cc00390371a4100e600383b1005e01c4898803901e635fc7d38231000e159c0a0403990f228042a784a90caa03cc3b780c9073d007600386a50412380200bc01102fe00d401783b1002e01740428079003a44c4085401d82fe00d404280070a0e047a00bc011002e007401c817f006a141c00a81a301ea3d3a01cc17f006a00bc1d88071226204cc086401d802e004400e817f006a12a443c83b10dda00ec28380390dda001c0bf813d01f900ee01a83b100763d4200ec011002e05fc376804b1e7a077c00e404b876200d401dc4a910f200e642e83ad0c0d0076376817f006a21e41fc800701fa3cf436d84110826035c7af86591add005e0bf8011000e00e4008817f006a21e41fc80071e96005c0678f36802f05fc01a887907f2001c1ed81df0822104c7268f531ace08d436d910501410046008803b002e03ac0bf8f4102fe1bb47a4805d1e7e00747248aa502cd007654f8f44802f004400b801d15c22354708401d876a21ac5708324802f0ed4008803b02fe06ec0458f3f02fe027a008c17f0022017401d801d00a21f34848837306720e6c1cc835306a2014c03a81d1002e0664025838a80a70b5c1d9807909fe005c105811080a306ec0bf805d076601ec3e287cd05ae025c0e88017033a0c2c1f583130262014c285811100a2024c3fd84510f56079a04bc7cd05ae01ec1d984ff002e0674185820b01e1008e6cf86ed1b59007601d801d02fe004402e8023012e026c37680e0813723540bf805d0766026c0d7823a8137048410b903905ba07cc70e40978076004400e80230136236c0bf805d076621ac21f80970dda0f3c54b85911b59025e0bf805d012e060204dc023076621ac46d817f00ba10fc1d983b7041a201c109809b0dda13c46a483bf08c20fe420b81be8137031404bc3b30d7a06bc22887ab1b35008e01188d50a4a155c57083cf11b20fe4021822d0efe1fec7134023876621ac06c802280bf08b40d9811480471a5c05c401d82fe004421883b3041a028c002401180760074008805f0045024e0ce8017012e026c07680d480bf007c02f86ed0f8a1f3470d82dd0196024c6cc405f8f8a1f340dd82dd1c2a032c02f809394ea23641328063845a01fa02fc1bb1b21008e008803b003a008c00f86ed1cea007c53a8a9711aa178413284511c3602346cc40238022007401d81ad076a2b8434b88d5028a3862008c03b003a017c0dd87c5003e004457080b680231f3416e821704de0b5c00f817f00c6400c00b80710196024c011886b01ca40f441c862f019a11dc3e385f50a7e009c00884af07d5024e3768dab07ea369a031c1bb0f9a0b74848831f042e09bc7f982d7003e0edc00b8071059a032c031802310721f1c81e80710046039406685f5037642443e6837305ae1f3c080853b1fb21e1c37740639b3a0fd46cd405f8076007402f801f00c6024c00f815101d21bb41fa8e7c81d30fd473b40638076007402f806280ff0f7c10c808c80c7018c00f807f11aa02de1108e1e80ff116454f87ab159a0fd470e406395c21784031801f016e36ac03f8fde816f1bb47eb8d9d00ff003c53a8265011a061c2288189016e0f02031c01f0f560ffc219845108b20efc2788fdb1fba018c19d8d9c80c708cc038801f02fe21ac00780e5011a018c132889504c21d34431405f970a235402f83b5003e36dc4358d3908020efc276833b1cf6010c0eb405f970a007c2f0807f11aa349471682e11c56155c100881707f2017c712407f876a21ac5c2817f041a12442ab8697102e0fe46d48da30c82064c403824e80bf01fc05781d70a5a1484138401d82fe001401a803b01d2007402f8f550dda3d8c341878310da192440380ef154a0b3c13f804f0ae60a0443a86d081df05fc0028e5109e20e541df822d07f20ffc3fd8f5a80bf03a4077801d82fe00141068f4b00be1bb43208f510d061e0c403886d0e6e1c8c16e811d0dca013c196801c81df00ec07480ee820321a481e801107d6125c0d440fd911a3932077c45902fe0ef40d281fd07fe3d4a074c17f007603a40bf8035076a00141068b8500be0eb431a81d709da21ac14b8d6481d30ed401a886b0d2e35aa049ce810dda39e201dc03b012623540bf82fd0069024e01d813702fe00d400f809301c3235404ccae11c59024e46a86ed02fe0d2401a404182ea)))) (q (q (ReplayFast.packedGroup 6 0x2e0028f24801300441d9862f004a009c01083af001e005c00480350006002c00e80231ed2048c3e782c51cb207dc27880ff045a0efc0a3806a80470ecc3178025004e00240108003003a0ebc1d88573004602a47b34023803a00841d886210f2d00761da8021075e0ec41d98f6b1eee3dec14f8f868017000c18f83b50762002c1d98709035600747bb8f7b08fe05c40c7843501621144053401d87660ec41d7831f0e12098c13781ff1ed23dd428d86ed0e7216947c182dd1f020ccc23081050c221b947be4009802e00940108009075e0ec4005800f00760e4c02682bb0046037c1ef804b0aba0a9c140823f011a055400e829080470e841c980e50012002c007802304a60aa40d887a902aa033404685f5038a130408b404d802e00ec1cd839301ca009400483af0016003c15f804f011e008c12987a9049a01343f688330389013e1d0839b072603941d980090762002c06f83df009a215c159903d019a0ce42fa84c90c2212b2026c0e5001e061c081845480970394004800b025e21a201dc03b057e012c189831101bd012e1b9800f0102013c1a8818680770394004800b069e00ec19f88ab009d00ee18b831501bd005e01283b50042003c16182c1061e00ec063804b0006039402d8017009e0d5c1ac8186802f0ed4010804b00060b0c072805b075e3dac160830f0012002c00b886904a6013403f401781ca0ed401083af1ed60b0c004800b001e424411f801700460174066404b876a00841d98f7b07623ddc23f82c1058a0ed4010800b0c620ecc00780a903f215842ba8265086a097c22880ed013900ee16082c505860ecc3178025004e0084005800f009615cc07c87090076018402f800302e60a7410e81f880bf039402d805f10d1016e004800b00b5018601080f90e120ecc3178025004e012c16182dd0c42000c0728009001602ea01dc02101f21c241d9862f004a009c02582c3075e0ec400580351e4a001428d803b1e620bd406080b5091d017e01083b104de1aec7bc405d836a037a025c3b30c5e009401382c10586008479380f900420ecc1d88f75061e0b74004800b0e12146c39c800301ca012c02dc37b06fa0332025c3b300420ebc7b482c510d2013403181f6804b009400883b3076a00840258f7b00b60cdc38d405b87620ecc7ba83b51ef60b0c07c87090006146c46785a508ee1bb47c081c31f05012e0108025002200d41d8804b00a32b847bc404b80220084012800303e20ed40108025002200d401ecae11f0d0096012802100120ebc00583b3001e039481e80cd08ee00f4025817901ee1ec422882af00d20fe40088435077a3da2025c03d07420024012800b01ca03340e5903d075e0ecc00782c1009606840ce814b011e0f1c04e404b875e002c1d9800f031603dc2df83c6807b0024012800b01ca03340e5800f007a0b04432804f033e0d5c0c3403d8012009400580e5019a003c195817904da061a012c03d07420e64136802500420e84145828d03820394432800b001e027486585cd02f202440ae80df03ba207201ec0250042003c01e828b009e0cac0cf861f030d00f631880210012002c317800f05520ab407682a700ca01a404e85c72196057c2ae84cf0b9a01540e4803d051e1b1c043403d899e01540e481fb017a021a012c37b02d50086315862f040e0252001c0211bda000c0258df08043008401e8dee8007000c6f9802500a100f60018df30dda37ec01e8df1004b087c0128dec807b00f40018df30dda37ec3248b07009637b201ec00300b637ca010c63b1bee00f402e885d02860084033405d800601446f9403d803600f46fa863b15560c7468c405b807e37e2029c2370832078451f8774804b01d4012404b809636c484887cd063e079401a8a891bed012e0018df309e2012a028c6ed1bf5012e8038df6806f190c31a909105ae0b240a74025800637cc1d986ed1bf61a1c012812d1b6237d484887cd03ca00d401b824b091637ba01bcd19080a08e429b4025800637cc1d9812d1bea13c406980031be600dc228844b08ee00940938dbd119e37ba01bc003152e37ca019c04b0022000e0038def006634640018db11036144c01b8ad31be900de00185691b61000e0198007030600dc0288df104b600cc68c80071bde37b420080511be2060c6de8003076a205c6fa9105035e017a028c13700a237b2019cdf7001e00cc135803c806705846f680071bde00cc6fa80511be20ffc0018dfb0f3a065c6e4403382c2000c00780531b7a00cc01e40539012014a019cdf704d605846f680031bf60ed408d879d1b920d840198b851be202bc0d7863503ae13ec2cb80fb0a5a015422484250e65014e1da83a5037a01840ed81ef17fd00f601e80348007000c025c8470001000e029804b000637c40038def076a37b43028135210237e2029c04b000637c4028cb851bed000e003804b1bde0ed434380030b1604b41ce85131bea0c346f6404b82fe007c01a4041a102397a01cc17f00b9005600a8f2e805335ec57b8d1880470e6c1578454803b1cdc321855f051a0ab4129806e802f184c1e4815908a206e2008c017003a004446a86ed003e0262008c0170022008c00383dd04e5008e00e801700220ec401c80290cfe05fc1808007003e235471185271c3d007600b801d002201041d8886b005e01c4898801f0096) (ReplayFast.packedGroup 5 0x1c7bc8ae100130014000803502fe011c0048139001d002600284310041000600280d9001200ac0004009800a192400483b5047a000402b8535074a04fc0f54001800200160128019000a008c00b801f026e003432180250c6a00dc0184017804a011c011801700523e444408ea700663b9c3bd80548067165c2758513001216940194029804a00645708004802f011c0118017004a35e439d804900320014135879d1a9a02fc0144017809604dc0128023001a100407385950c6a00dc00b404b826e009400c8005008e00b2011c137004a011c026804b001e014c0118d7080a7011c025800f009a00945c28f9110e235e2026c04700960154012804700b6012e00c800d004a001400f8689045100960238024801b011c0068025800e004402880191e4900360238025001a004409b802c801b0034012c019000900360088817008e3e3c012826b15ee003401940438492000a012c8170022011c7c6400181b20002011c69709223dc2010c8810001003600486971aed0006000800d0042006404a802300222e1440b80431e5a3e340bb80530e6e0b143a781f7045a1cd2011c011000e0172010c019002204dc04a802e801b003404a8020801b211c02540018032003400080230022016c0014023800e003400081370022008402e8f66801b04dc0d3800d00460044016402380223c8a006c00d076a0eb401184ed034e00240108011170a35e414b8024804718d40eb400d80e200340118011004b001c26c80510049008e0dd800d0042003409b801100c2018c0118b85102e3e32011cf6d1cae12ec0048d70801b008c326865d0d9e0a1c00682f104a6034402c804c80c704dc0318ae11d65018e5c288171d8d018609b8061170a205c7ad4061834e3c8a018c73703ae00c421180e705ba02aa02fc17b009d01765c28f7880b70644007403b88b200ea02ac0090005013e376804980320122026c0230ac5012e0bf800e80933cc45708f92808f211c04a40458fae0252017cf23005b2b847b7402784f2120c57b80e3036e02ca012c0c7000e3c92011c02d00010086008800e803b001c7c386ed1f2615cc012801d0046008429f815b1f2100960038f870a5e1bb47c9864f005e1a9c0418f910a7e11dc1fb8513004a3e3401780a51d4e001c7c38cab0a7e0a742478477096a12042d883f307f2009c01dc0091af1009e548823904ce011c024814d008900960038f870cce18d439b825100aa123c3b987d8804714bc75383b10006007439c8f9105ba0d02010c6ed1f260ec42b9802f003a3e441a080dd0a7d00762958002801f006400740178062075a007c0ad1e4d002643580190011)) (q (ReplayFast.packedGroup 4 0x2b8401f86ed003e3e42004c0030026005c37680090091000e00180130dda008400680488007003c011863b001e0ec40098ae103da006c2f880030dda01248408f91003a09fc03980268047004c002c005009d005e0108013800200f2002c00115c23e1c01680050026001c2188ae103da005c00e827e802f2b8400b8e5c802707b42188ae11cba004c00b827e80271e7c00940058862008c00381f1000a010a011c4f115c214bc753801d1dce28fc03982c5024e1f446bc4021843e013a00fc17b0091005e3768aa5009100360f684d10072025403a8127001a2b847c68d791ede005c27a8e5c802f01d40938d79024a0742006c001012a00e47c38f8515560f746ba4009807207b404a86870766001c0178ae1001201d42454009825a3e32002c1ed000e003c002827f001a00bc570879f0012004e3e78ea6801b05ec01f8ae11f21001688b8077154a0b7400483af021215ec31d817b007e35ec0028040801300b45708e5d0a8e00ec54b40078022006404a80511e4900160008f8900da3aa2000c0110002008400240018002001432080128003005c00680470012001409b826b0002003c342808900fa3b7c3ce80488003003402381370002000c00381911ecd005e0068047026e3dba006c00d102e011c0028f8d170a0364007400d808e) (q (ReplayFast.packedGroup 2 0x77c002c0190002004404a8007001e3c8c7968459000a031c3768049154a02d41e040078002001404a8011018e036c4484005812a004476680010022031c04a8f231e5a00141b2800e800b00040638035012a001437687250091001621883b3012a028c00540038026002400780050012003c00180070026) (ReplayFast.packedGroup 1 0x22011c00180010fae0012000c011000200140638045000e0054022805e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34232 : (runProg 6 (evenMask 217) (s34232,get4 s34232 0) p34232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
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
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h57 h70 h73 h85 h89 h118 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34232 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,Z5335,Z924,Z924⟩,⟨Z1822,Z6146,Z1822,Z1822⟩,⟨(R u48 Z2465 48),Z7130,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u70 Z281 70),Z4741,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1184,Z5486,Z1184,Z1184⟩,⟨Z1991,Z6350,Z1991,Z1991⟩,⟨Z2680,(R Z7286 u118 118),Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5002,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1419 32),Z5723,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2170 122),Z6652,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2992 122),(R Z7456 u118 118),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z659,Z5203,Z659,Z659⟩,⟨(R u96 Z1606 96),Z5859,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2328,Z6842,Z2328,Z2328⟩,⟨(R Z3236 u59 59),Z7608,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z979,Z5372,Z979,Z979⟩,⟨Z1859,Z6202,Z1859,Z1859⟩,⟨(R u112 Z2484 112),Z7154,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u70 Z298 70),Z4780,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨(R u32 Z1218 32),Z5540,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z6418,Z2018,Z2018⟩,⟨Z2797,Z7322,Z2797,Z2797⟩⟩,⟨⟨Z522,Z5063,Z522,Z522⟩,⟨(R u21 Z1474 21),Z5751,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u123 Z2218 123),Z6741,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7485,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R u70 Z706 70),Z5231,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1652 96),Z5895,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2344,Z6868,Z2344,Z2344⟩,⟨Z3337,Z7742,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨Z1019,Z5406,Z1019,Z1019⟩,⟨Z1905,Z6256,Z1905,Z1905⟩,⟨(R u113 Z2602 113),Z7198,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z336,Z4858,Z336,Z336⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5573,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2047 48),Z6544,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2831,Z7373,Z2831,Z2831⟩⟩,⟨⟨(R Z561 u73 73),Z5110,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1523 32),Z5783,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),Z6769,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u57 Z3111 57),Z7532,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z747,Z5264,Z747,Z747⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5992,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2377 112),Z7061,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3455,(R Z7777 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z186,Z4240,Z186,Z186⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5454,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1946 u6 6),Z6310,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7250,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z378,Z4902,Z378,Z378⟩,⟨Z1377,Z5669,Z1377,Z1377⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6586,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2866,Z7414,Z2866,Z2866⟩⟩,⟨⟨Z614,Z5147,Z614,Z614⟩,⟨(R u32 Z1573 32),Z5814,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z6796,Z2295,Z2295⟩,⟨(R Z3153 u121 121),(R Z7557 u118 118),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5303,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6106,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2410 48),Z7087,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z933 u81 81),Z5339,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1843,Z6156,Z1843,Z1843⟩,⟨(R u112 Z2472 112),Z7136,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u70 Z285 70),Z4755,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1194,Z5503,Z1194,Z1194⟩,⟨Z2001,Z6368,Z2001,Z2001⟩,⟨(R (R Z2731 u85 85) u118 118),Z7299,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z500,Z5016,Z500,Z500⟩,⟨(R u32 Z1430 32),Z5730,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2177,Z6672,Z2177,Z2177⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7462,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R Z667 u73 73),Z5214,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1628 32),Z5864,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2332,Z6848,Z2332,Z2332⟩,⟨Z3264,Z7614,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z986 u81 81),Z5377,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1865,Z6212,Z1865,Z1865⟩,⟨(R u113 Z2507 113),Z7162,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z309,Z4795,Z309,Z309⟩,⟨(R u96 Z1232 96),Z5547,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,Z6428,Z2022,Z2022⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7328,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5067,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R Z1489 u25 25),Z5760,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u123 Z2225 123),Z6748,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7494,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z724,Z5236,Z724,Z724⟩,⟨(R u96 Z1656 96),Z5938,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),(R Z6874 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3393,(R Z7749 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3883,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1025,Z5411,Z1025,Z1025⟩,⟨Z1919,Z6270,Z1919,Z1919⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7206,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z345,Z4863,Z345,Z345⟩,⟨(R Z1333 u58 58),Z5581,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2061 112),(R Z6550 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2835,Z7384,Z2835,Z2835⟩⟩,⟨⟨Z567,Z5127,Z567,Z567⟩,⟨(R u32 Z1533 32),Z5787,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z6778,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u57 Z3118 57),Z7538,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z763,Z5269,Z763,Z763⟩,⟨Z1753,Z5999,Z1753,Z1753⟩,⟨(R u112 Z2387 112),Z7069,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3462,(R Z7787 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z190,Z4536,Z190,Z190⟩,⟨(R u21 Z1100 21),Z5463,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u70 Z1954 70),Z6318,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2666,Z7257,Z2666,Z2666⟩⟩,⟨⟨Z385,Z4911,Z385,Z385⟩,⟨(R u89 Z1388 89),Z5692,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6602,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2890 u118 118),Z7419,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z621,Z5160,Z621,Z621⟩,⟨(R u32 Z1578 32),Z5828,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2306,Z6800,Z2306,Z2306⟩,⟨Z3158,Z7589,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5308,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z6114,Z1796,Z1796⟩,⟨(R u112 Z2430 112),Z7091,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5359,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1847,Z6174,Z1847,Z1847⟩,⟨(R u112 Z2476 112),(R Z7140 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u70 Z289 70),Z4759,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1198 u85 85),Z5508,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2007,Z6380,Z2007,Z2007⟩,⟨Z2754,Z7306,Z2754,Z2754⟩⟩,⟨⟨(R Z506 u73 73),Z5053,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1444 96),Z5739,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2184,Z6698,Z2184,Z2184⟩,⟨(R u123 Z3032 123),Z7468,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z677,Z5221,Z677,Z677⟩,⟨(R u96 Z1644 96),Z5868,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2336,Z6856,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7623 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,Z5386,Z992,Z992⟩,⟨Z1871,Z6220,Z1871,Z1871⟩,⟨(R u113 Z2516 113),Z7179,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4816,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1241 96),Z5555,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2027,Z6436,Z2027,Z2027⟩,⟨Z2818,Z7356,Z2818,Z2818⟩⟩,⟨⟨Z546,Z5071,Z546,Z546⟩,⟨(R u89 Z1504 89),Z5774,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u123 Z2229 123),Z6755,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7500,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z738,Z5247,Z738,Z738⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5962,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2359 48),Z7040,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3399,Z7755,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z175,Z4032,Z175,Z175⟩,⟨Z1037,Z5415,Z1037,Z1037⟩,⟨Z1924,Z6278,Z1924,Z1924⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z7210 u118 118),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z349,Z4878,Z349,Z349⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5585,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u112 Z2070 112),Z6566,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2839,Z7402,Z2839,Z2839⟩⟩,⟨⟨Z590,Z5139,Z590,Z590⟩,⟨(R u96 Z1547 96),Z5806,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),Z6784,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3139,Z7545,Z3139,Z3139⟩⟩,⟨⟨Z771,Z5283,Z771,Z771⟩,⟨Z1759,Z6008,Z1759,Z1759⟩,⟨(R u48 Z2402 48),Z7075,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3514,Z7799,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4676,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u21 Z1149 21),Z5471,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u70 Z1963 70),Z6326,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2672,Z7266,Z2672,Z2672⟩⟩,⟨⟨Z404,Z4923,Z404,Z404⟩,⟨(R u89 Z1397 89),Z5704,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2145,(R Z6612 u118 118),Z2145,Z2145⟩,⟨(R u122 Z2984 122),Z7446,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5184,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1582 32),Z5835,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,Z6808,Z2312,Z2312⟩,⟨(R Z3184 u58 58),Z7593,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5317,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1812,Z6130,Z1812,Z1812⟩,⟨(R u112 Z2434 112),Z7099,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3763,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z967,Z5368,Z967,Z967⟩,⟨Z1852,Z6184,Z1852,Z1852⟩,⟨(R u112 Z2480 112),(R Z7147 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u70 Z294 70),Z4769,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u32 Z1210 32),Z5534,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2014,Z6400,Z2014,Z2014⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7312,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z510 u73 73),Z5059,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1452 96),Z5746,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,Z6735,Z2202,Z2202⟩,⟨(R u123 Z3042 123),Z7475,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R Z695 u6 6),Z5227,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1648 96),Z5872,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2340,Z6862,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7736 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1005,Z5394,Z1005,Z1005⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6238,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2552 113),Z7188,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,Z4850,Z332,Z332⟩,⟨(R u96 Z1247 96),Z5562,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z6536,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2827,Z7362,Z2827,Z2827⟩⟩,⟨⟨Z557,Z5083,Z557,Z557⟩,⟨(R Z1516 u85 85),Z5778,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u123 Z2235 123),(R Z6759 u118 118),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3105,Z7525,Z3105,Z3105⟩⟩,⟨⟨Z742,Z5260,Z742,Z742⟩,⟨Z1723,Z5974,Z1723,Z1723⟩,⟨(R u48 Z2363 48),Z7049,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3439,Z7765,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z179,Z4200,Z179,Z179⟩,⟨(R u21 Z1044 21),Z5427,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1930,Z6294,Z1930,Z1930⟩,⟨Z2646,Z7219,Z2646,Z2646⟩⟩,⟨⟨Z353,Z4896,Z353,Z353⟩,⟨(R u122 Z1352 122),Z5649,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2083,Z6576,Z2083,Z2083⟩,⟨Z2844,(R Z7406 u118 118),Z2844,Z2844⟩⟩,⟨⟨Z600,Z5143,Z600,Z600⟩,⟨(R u96 Z1557 96),Z5810,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),(R Z6788 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3146,Z7551,Z3146,Z3146⟩⟩,⟨⟨Z775,Z5290,Z775,Z775⟩,⟨Z1763,Z6026,Z1763,Z1763⟩,⟨(R u48 Z2406 48),Z7081,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3572,Z7819,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4732,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1164 21),Z5477,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1978,Z6334,Z1978,Z1978⟩,⟨Z2676,(R Z7273 u118 118),Z2676,Z2676⟩⟩,⟨⟨Z475,Z4933,Z475,Z475⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5712,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2164,Z6632,Z2164,Z2164⟩,⟨(R u122 Z2988 122),Z7452,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z647,Z5192,Z647,Z647⟩,⟨(R u96 Z1602 96),Z5849,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2317,(R Z6813 u118 118),Z2317,Z2317⟩,⟨(R Z3232 u59 59),(R Z7600 u118 118),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5329,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨(R u48 Z2457 48),Z7103,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,Z5336,Z927,Z927⟩,⟨Z1828,Z6148,Z1828,Z1828⟩,⟨(R u48 Z2466 48),Z7131,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u70 Z282 70),Z4746,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1191,Z5487,Z1191,Z1191⟩,⟨Z1993,Z6352,Z1993,Z1993⟩,⟨(R u113 Z2718 113),Z7289,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z497,Z5007,Z497,Z497⟩,⟨(R u32 Z1420 32),Z5724,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2171,(R Z6656 u118 118),Z2171,Z2171⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7457,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z660,Z5208,Z660,Z660⟩,⟨(R u96 Z1607 96),Z5861,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2329,(R Z6843 u118 118),Z2329,Z2329⟩,⟨(R u123 Z3248 123),Z7611,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z983 u81 81),Z5373,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1860,Z6203,Z1860,Z1860⟩,⟨(R u112 Z2485 112),Z7157,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u70 Z299 70),Z4782,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨(R u32 Z1219 32),Z5541,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,Z6420,Z2019,Z2019⟩,⟨Z2807,Z7324,Z2807,Z2807⟩⟩,⟨⟨Z531,Z5064,Z531,Z531⟩,⟨Z1476,Z5757,Z1476,Z1476⟩,⟨Z2219,Z6742,Z2219,Z2219⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7491,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨(R u70 Z714 70),Z5232,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u96 Z1653 96),Z5922,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2345,(R Z6869 u118 118),Z2345,Z2345⟩,⟨Z3339,(R Z7743 u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3880,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1021,Z5408,Z1021,Z1021⟩,⟨Z1906,Z6258,Z1906,Z1906⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7201,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z342,Z4860,Z342,Z342⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5574,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),Z6546,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2832,Z7377,Z2832,Z2832⟩⟩,⟨⟨(R Z562 u73 73),Z5114,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1530 32),Z5784,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),Z6770,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3112 57),Z7533,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z748,Z5265,Z748,Z748⟩,⟨Z1749,Z5994,Z1749,Z1749⟩,⟨(R u112 Z2378 112),Z7062,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3456,Z7778,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z187,Z4296,Z187,Z187⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5455,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1948 u6 6),Z6312,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7251,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z379 u6 6),Z4903,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R Z1381 u25 25),Z5671,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2110,Z6588,Z2110,Z2110⟩,⟨Z2872,Z7415,Z2872,Z2872⟩⟩,⟨⟨Z616,Z5152,Z616,Z616⟩,⟨(R u32 Z1574 32),Z5815,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2302,Z6797,Z2302,Z2302⟩,⟨(R Z3154 u121 121),(R Z7560 u118 118),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5304,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6108,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2411 48),Z7088,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z934 u81 81),Z5342,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1844,Z6166,Z1844,Z1844⟩,⟨(R u112 Z2473 112),Z7137,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u70 Z286 70),Z4756,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R Z1195 u85 85),Z5504,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2002,Z6372,Z2002,Z2002⟩,⟨Z2748,Z7301,Z2748,Z2748⟩⟩,⟨⟨Z501,Z5019,Z501,Z501⟩,⟨(R u32 Z1431 32),Z5731,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2178 122),(R Z6676 u118 118),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7463 u118 118),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R Z669 u73 73),Z5217,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1629 32),Z5865,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2333,Z6850,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7617,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z988 u81 81),Z5378,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1866,(R Z6214 u118 118),Z1866,Z1866⟩,⟨(R u113 Z2509 113),(R Z7163 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z4802,Z310,Z310⟩,⟨(R u96 Z1235 96),Z5548,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2023,(R Z6431 u118 118),Z2023,Z2023⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7331,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5068,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u89 Z1498 89),Z5764,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2226,Z6749,Z2226,Z2226⟩,⟨Z3052,Z7495,Z3052,Z3052⟩⟩,⟨⟨Z735,Z5237,Z735,Z735⟩,⟨(R u96 Z1657 96),Z5951,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2350 48),(R Z6877 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3394,Z7750,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z172,Z3885,Z172,Z172⟩,⟨Z1031,Z5412,Z1031,Z1031⟩,⟨Z1920,Z6272,Z1920,Z1920⟩,⟨(R u113 Z2613 113),Z7207,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z346,Z4871,Z346,Z346⟩,⟨(R u89 Z1336 89),Z5582,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2064 112),(R Z6552 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2836,(R Z7391 u118 118),Z2836,Z2836⟩⟩,⟨⟨Z573,Z5133,Z573,Z573⟩,⟨(R u32 Z1534 32),Z5788,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6779,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z7539,Z3121,Z3121⟩⟩,⟨⟨Z764,Z5272,Z764,Z764⟩,⟨Z1755,Z6000,Z1755,Z1755⟩,⟨(R u112 Z2388 112),Z7072,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3465,(R Z7790 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z191,Z4576,Z191,Z191⟩,⟨(R u21 Z1102 21),Z5464,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1955,Z6320,Z1955,Z1955⟩,⟨Z2668,Z7259,Z2668,Z2668⟩⟩,⟨⟨Z386,Z4916,Z386,Z386⟩,⟨(R u89 Z1389 89),Z5697,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6604,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2892 u118 118),Z7422,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z622,Z5164,Z622,Z622⟩,⟨(R u32 Z1579 32),Z5832,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2308,(R Z6801 u118 118),Z2308,Z2308⟩,⟨Z3167,Z7590,Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5309,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,Z6116,Z1798,Z1798⟩,⟨(R u112 Z2431 112),Z7094,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5360,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1848,Z6178,Z1848,Z1848⟩,⟨(R u112 Z2477 112),Z7141,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u70 Z291 70),Z4760,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1199,Z5511,Z1199,Z1199⟩,⟨Z2009,(R Z6384 u118 118),Z2009,Z2009⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7307,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z507 u73 73),Z5055,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1445 96),Z5743,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z6700,Z2189,Z2189⟩,⟨(R u123 Z3033 123),(R Z7469 u118 118),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z678,Z5222,Z678,Z678⟩,⟨(R u96 Z1645 96),Z5869,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2337,Z6857,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7626 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z993,Z5388,Z993,Z993⟩,⟨Z1873,Z6230,Z1873,Z1873⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7180,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4820,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1242 96),Z5557,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2028,Z6446,Z2028,Z2028⟩,⟨Z2821,(R Z7357 u118 118),Z2821,Z2821⟩⟩,⟨⟨Z547,Z5072,Z547,Z547⟩,⟨(R u89 Z1505 89),Z5775,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2230,Z6756,Z2230,Z2230⟩,⟨(R Z3077 u59 59),Z7522,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z739,Z5253,Z739,Z739⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5964,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2360 48),Z7043,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3433,Z7758,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z176,Z4124,Z176,Z176⟩,⟨Z1039,Z5416,Z1039,Z1039⟩,⟨Z1925,Z6280,Z1925,Z1925⟩,⟨(R u113 Z2617 113),Z7211,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z350,Z4879,Z350,Z350⟩,⟨(R u89 Z1341 89),Z5586,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2071 112),Z6568,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,Z7403,Z2840,Z2840⟩⟩,⟨⟨Z591,Z5140,Z591,Z591⟩,⟨(R u96 Z1548 96),Z5807,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),Z6785,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3140,Z7546,Z3140,Z3140⟩⟩,⟨⟨Z772,Z5284,Z772,Z772⟩,⟨Z1760,(R Z6010 u118 118),Z1760,Z1760⟩,⟨(R u48 Z2403 48),Z7076,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3542,(R Z7803 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4716,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u21 Z1159 21),Z5472,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u70 Z1968 70),Z6328,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2673,Z7268,Z2673,Z2673⟩⟩,⟨⟨Z459,Z4926,Z459,Z459⟩,⟨(R u89 Z1398 89),Z5706,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2154,Z6614,Z2154,Z2154⟩,⟨(R u122 Z2985 122),Z7447,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5185,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1599 96),Z5836,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,Z6810,Z2313,Z2313⟩,⟨(R u122 Z3190 122),Z7596,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5323,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1814,Z6132,Z1814,Z1814⟩,⟨(R u112 Z2435 112),Z7100,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3764,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z968,Z5369,Z968,Z968⟩,⟨Z1853,Z6194,Z1853,Z1853⟩,⟨(R u112 Z2481 112),Z7151,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u70 Z295 70),Z4773,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u32 Z1212 32),Z5537,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2015,Z6410,Z2015,Z2015⟩,⟨Z2787,Z7313,Z2787,Z2787⟩⟩,⟨⟨Z512,Z5060,Z512,Z512⟩,⟨(R u96 Z1456 96),Z5748,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,Z6738,Z2204,Z2204⟩,⟨(R u123 Z3043 123),Z7478,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R Z697 u6 6),Z5228,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1649 96),Z5874,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2341,Z6863,Z2341,Z2341⟩,⟨Z3331,Z7737,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨Z1010,Z5395,Z1010,Z1010⟩,⟨Z1899,Z6242,Z1899,Z1899⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7194,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z333,Z4851,Z333,Z333⟩,⟨(R u89 Z1281 89),Z5563,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2041 48),Z6538,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2828,Z7364,Z2828,Z2828⟩⟩,⟨⟨Z558,Z5097,Z558,Z558⟩,⟨(R u32 Z1520 32),Z5779,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2237,Z6763,Z2237,Z2237⟩,⟨(R u57 Z3106 57),Z7527,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z743,Z5261,Z743,Z743⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z5976,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u48 Z2364 48),Z7054,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3451,Z7769,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z183,Z4212,Z183,Z183⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z5429,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨Z1932,Z6296,Z1932,Z1932⟩,⟨Z2647,Z7221,Z2647,Z2647⟩⟩,⟨⟨Z372,Z4897,Z372,Z372⟩,⟨(R u122 Z1353 122),Z5652,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u57 Z2086 57),Z6578,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2862,Z7407,Z2862,Z2862⟩⟩,⟨⟨Z606,Z5144,Z606,Z606⟩,⟨(R u96 Z1558 96),Z5811,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),Z6789,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3147,(R Z7552 u118 118),Z3147,Z3147⟩⟩,⟨⟨Z777,Z5291,Z777,Z777⟩,⟨Z1765,Z6028,Z1765,Z1765⟩,⟨(R u48 Z2407 48),Z7082,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3579,(R Z7823 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4733,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z5478,Z1167,Z1167⟩,⟨Z1988,Z6336,Z1988,Z1988⟩,⟨Z2677,(R Z7278 u118 118),Z2677,Z2677⟩⟩,⟨⟨Z478,Z4937,Z478,Z478⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5715,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u122 Z2165 122),(R Z6636 u118 118),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z2989 122),Z7453,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z652,Z5193,Z652,Z652⟩,⟨(R u96 Z1603 96),Z5850,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2319,Z6814,Z2319,Z2319⟩,⟨(R Z3233 u59 59),Z7605,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z920,Z5330,Z920,Z920⟩,⟨Z1819,Z6140,Z1819,Z1819⟩,⟨(R u48 Z2458 48),Z7106,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z931 u81 81),Z5337,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1834,(R Z6152 u118 118),Z1834,Z1834⟩,⟨(R u48 Z2467 48),(R Z7132 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u70 Z283 70),Z4751,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1192,Z5499,Z1192,Z1192⟩,⟨Z1994,Z6362,Z1994,Z1994⟩,⟨(R u113 Z2719 113),Z7293,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z498,Z5008,Z498,Z498⟩,⟨(R u32 Z1425 32),Z5727,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2172 122),Z6660,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7460,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R Z665 u73 73),Z5211,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1608 96),Z5862,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2330,Z6844,Z2330,Z2330⟩,⟨(R u123 Z3254 123),Z7612,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z984 u81 81),Z5374,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1863,Z6206,Z1863,Z1863⟩,⟨(R u112 Z2487 112),(R Z7158 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z300,Z4783,Z300,Z300⟩,⟨(R u32 Z1221 32),Z5543,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2020,Z6422,Z2020,Z2020⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7325,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5065,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1482,Z5758,Z1482,Z1482⟩,⟨(R u123 Z2223 123),(R Z6743 u118 118),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7492,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R u70 Z715 70),Z5233,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u96 Z1654 96),Z5930,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2346,Z6870,Z2346,Z2346⟩,⟨Z3341,Z7744,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3881,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1022,Z5409,Z1022,Z1022⟩,⟨Z1911,Z6262,Z1911,Z1911⟩,⟨(R u113 Z2604 113),Z7202,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,Z4861,Z343,Z343⟩,⟨Z1307,Z5576,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z6547,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2833,(R Z7378 u118 118),Z2833,Z2833⟩⟩,⟨⟨(R Z564 u73 73),Z5116,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1531 32),Z5785,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z6771,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,(R Z7534 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z749,Z5266,Z749,Z749⟩,⟨Z1750,Z5996,Z1750,Z1750⟩,⟨(R u112 Z2385 112),(R Z7063 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3458,(R Z7782 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z188,Z4316,Z188,Z188⟩,⟨Z1095,Z5459,Z1095,Z1095⟩,⟨(R Z1950 u6 6),Z6314,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2660,Z7253,Z2660,Z2660⟩⟩,⟨⟨(R u70 Z380 70),Z4904,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R Z1383 u25 25) u59 59),Z5679,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R Z2130 u121 121),Z6598,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2873,Z7416,Z2873,Z2873⟩⟩,⟨⟨Z617,Z5154,Z617,Z617⟩,⟨(R u32 Z1575 32),Z5816,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2304,Z6798,Z2304,Z2304⟩,⟨(R Z3156 u121 121),Z7563,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5305,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6110,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2428 112),Z7089,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3741,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z936,Z5351,Z936,Z936⟩,⟨Z1845,Z6168,Z1845,Z1845⟩,⟨(R u112 Z2474 112),Z7138,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u70 Z287 70),Z4757,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R Z1196 u85 85),Z5505,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2004,Z6376,Z2004,Z2004⟩,⟨Z2749,(R Z7302 u118 118),Z2749,Z2749⟩⟩,⟨⟨Z504,Z5028,Z504,Z504⟩,⟨(R u32 Z1432 32),Z5733,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 Z2179 122),(R Z6686 u118 118),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z2998 122),Z7464,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R Z670 u73 73),Z5218,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1633 32),Z5866,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2334,(R Z6851 u118 118),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7618 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5380,Z989,Z989⟩,⟨Z1869,(R Z6216 u118 118),Z1869,Z1869⟩,⟨(R u113 Z2511 113),(R Z7166 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z320,Z4808,Z320,Z320⟩,⟨(R u96 Z1236 96),Z5550,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2024,(R Z6432 u118 118),Z2024,Z2024⟩,⟨Z2815,Z7353,Z2815,Z2815⟩⟩,⟨⟨Z543,Z5069,Z543,Z543⟩,⟨(R u89 Z1499 89),Z5765,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u123 Z2227 123),Z6750,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R (R Z3073 u58 58) u59 59),(R Z7496 u118 118),(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z736,Z5242,Z736,Z736⟩,⟨(R u96 Z1658 96),Z5958,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2351 48),Z6880,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,Z7753,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z173,Z3886,Z173,Z173⟩,⟨Z1034,Z5413,Z1034,Z1034⟩,⟨Z1922,(R Z6274 u118 118),Z1922,Z1922⟩,⟨(R u113 Z2614 113),Z7208,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,Z4874,Z347,Z347⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5583,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u112 Z2065 112),Z6554,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2837,Z7398,Z2837,Z2837⟩⟩,⟨⟨Z574,Z5137,Z574,Z574⟩,⟨(R u32 Z1535 32),Z5792,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),Z6780,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 Z3124 57),Z7540,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z765,Z5280,Z765,Z765⟩,⟨Z1756,Z6002,Z1756,Z1756⟩,⟨(R u112 Z2389 112),Z7073,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3467,Z7797,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z192,Z4620,Z192,Z192⟩,⟨(R (R Z1143 u85 85) u118 118),Z5469,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u70 Z1957 70),Z6322,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2670,(R Z7260 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u70 Z391 70),Z4921,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5701,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2136,Z6606,Z2136,Z2136⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7444,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z628,Z5173,Z628,Z628⟩,⟨(R u32 Z1580 32),Z5833,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2310,Z6802,Z2310,Z2310⟩,⟨(R Z3180 u58 58),Z7591,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z883,Z5312,Z883,Z883⟩,⟨Z1800,Z6118,Z1800,Z1800⟩,⟨(R u112 Z2432 112),Z7097,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5362,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1850,Z6180,Z1850,Z1850⟩,⟨(R u112 Z2478 112),Z7145,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u70 Z292 70),Z4762,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R Z1200 u85 85),Z5532,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2010,Z6388,Z2010,Z2010⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7310,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z508 u73 73),Z5056,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1450 96),Z5744,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2191,Z6733,Z2191,Z2191⟩,⟨(R u123 Z3034 123),Z7470,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R Z692 u6 6),Z5224,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1646 96),Z5870,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2338,(R Z6858 u118 118),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7734,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,Z5389,Z999,Z999⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6234,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z7182,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4827,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1244 96),Z5560,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z6448,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2822,Z7358,Z2822,Z2822⟩⟩,⟨⟨Z548,Z5077,Z548,Z548⟩,⟨Z1508,Z5776,Z1508,Z1508⟩,⟨(R u123 Z2231 123),Z6757,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R Z3078 u58 58),Z7523,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z740,Z5257,Z740,Z740⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5966,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2361 48),Z7047,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,(R Z7759 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z177,Z4148,Z177,Z177⟩,⟨Z1040,Z5417,Z1040,Z1040⟩,⟨Z1927,Z6290,Z1927,Z1927⟩,⟨Z2628,Z7214,Z2628,Z2628⟩⟩,⟨⟨Z351,Z4889,Z351,Z351⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5597,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u112 Z2073 112),Z6572,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2841,Z7404,Z2841,Z2841⟩⟩,⟨⟨Z593,Z5141,Z593,Z593⟩,⟨(R u96 Z1549 96),Z5808,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),Z6786,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,(R Z7547 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z773,Z5287,Z773,Z773⟩,⟨Z1761,(R Z6012 u118 118),Z1761,Z1761⟩,⟨(R u48 Z2404 48),(R Z7077 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3564,(R Z7808 u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4720,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u21 Z1160 21),Z5473,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1971 u118 118),(R Z6330 u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2674,Z7271,Z2674,Z2674⟩⟩,⟨⟨Z471,Z4927,Z471,Z471⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5707,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R Z2159 u58 58),Z6616,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z2986 122),(R Z7448 u118 118),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5186,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1600 96),Z5837,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,Z6811,Z2314,Z2314⟩,⟨(R Z3208 u118 118),Z7597,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5324,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1815,Z6134,Z1815,Z1815⟩,⟨(R u112 Z2436 112),Z7101,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,Z5370,Z970,Z970⟩,⟨Z1854,Z6198,Z1854,Z1854⟩,⟨(R u112 Z2482 112),Z7152,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u70 Z296 70),Z4774,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u32 Z1215 32),Z5538,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,Z6412,Z2016,Z2016⟩,⟨Z2795,Z7316,Z2795,Z2795⟩⟩,⟨⟨Z518,Z5061,Z518,Z518⟩,⟨(R u96 Z1458 96),Z5749,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2212 u59 59),Z6739,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u123 Z3044 123),(R Z7479 u118 118),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u70 Z702 70),Z5229,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u96 Z1650 96),Z5883,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2342,(R Z6864 u118 118),Z2342,Z2342⟩,⟨Z3333,Z7740,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,⟨Z1014,Z5404,Z1014,Z1014⟩,⟨Z1900,Z6244,Z1900,Z1900⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7196,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z334,Z4854,Z334,Z334⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5564,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),Z6540,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2829,Z7371,Z2829,Z2829⟩⟩,⟨⟨(R Z559 u73 73),Z5104,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1521 32),Z5781,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),Z6764,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,Z7530,Z3108,Z3108⟩⟩,⟨⟨Z744,Z5262,Z744,Z744⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5980,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2375 112),Z7055,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3452,(R Z7771 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z184,Z4224,Z184,Z184⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5430,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1936,Z6298,Z1936,Z1936⟩,⟨Z2648,(R Z7222 u118 118),Z2648,Z2648⟩⟩,⟨⟨(R Z374 u6 6),Z4900,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1360,Z5658,Z1360,Z1360⟩,⟨(R u57 Z2089 57),Z6580,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2864,Z7410,Z2864,Z2864⟩⟩,⟨⟨Z611,Z5145,Z611,Z611⟩,⟨(R u96 Z1559 96),Z5812,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),Z6792,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3151,Z7553,Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5293,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z6102,Z1770,Z1770⟩,⟨(R u48 Z2408 48),Z7085,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3589,(R Z7826 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4734,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1173,Z5480,Z1173,Z1173⟩,⟨Z1989,Z6346,Z1989,Z1989⟩,⟨Z2678,Z7282,Z2678,Z2678⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4981,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u123 Z1404 123),Z5720,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2167,Z6638,Z2167,Z2167⟩,⟨(R u122 Z2990 122),Z7454,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z653,Z5197,Z653,Z653⟩,⟨(R u96 Z1604 96),Z5852,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2326,Z6840,Z2326,Z2326⟩,⟨(R Z3234 u59 59),Z7606,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z922,Z5332,Z922,Z922⟩,⟨Z1820,Z6142,Z1820,Z1820⟩,⟨(R u48 Z2461 48),Z7128,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z932 u81 81),Z5338,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1839,Z6154,Z1839,Z1839⟩,⟨(R u48 Z2471 48),Z7133,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u70 Z284 70),Z4753,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1193,Z5501,Z1193,Z1193⟩,⟨Z1996,Z6364,Z1996,Z1996⟩,⟨(R u113 Z2724 113),Z7298,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z499,Z5014,Z499,Z499⟩,⟨(R u32 Z1426 32),Z5728,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 Z2176 122),Z6670,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7461,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R Z666 u73 73),Z5213,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1627 32),Z5863,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2331,Z6847,Z2331,Z2331⟩,⟨Z3261,(R Z7613 u118 118),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z985 u81 81),Z5376,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1864,Z6210,Z1864,Z1864⟩,⟨(R u113 Z2506 113),Z7159,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z4784,Z308,Z308⟩,⟨(R u96 Z1229 96),Z5545,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z6424,Z2021,Z2021⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7327 u118 118),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5066,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u21 Z1486 21),Z5759,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2224,Z6744,Z2224,Z2224⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7493,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z720,Z5234,Z720,Z720⟩,⟨(R u96 Z1655 96),(R Z5934 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2347,Z6873,Z2347,Z2347⟩,⟨Z3392,Z7748,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3882,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1024,Z5410,Z1024,Z1024⟩,⟨Z1918,Z6264,Z1918,Z1918⟩,⟨(R u113 Z2605 113),Z7205,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z344,Z4862,Z344,Z344⟩,⟨(R (R Z1330 u25 25) u58 58),Z5580,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u112 Z2058 112),Z6548,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2834,(R Z7383 u118 118),Z2834,Z2834⟩⟩,⟨⟨Z565,Z5122,Z565,Z565⟩,⟨(R u32 Z1532 32),Z5786,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z6773,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3117 57),Z7535,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z761,Z5267,Z761,Z761⟩,⟨Z1751,Z5997,Z1751,Z1751⟩,⟨(R u112 Z2386 112),Z7068,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3460,Z7783,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z189,Z4512,Z189,Z189⟩,⟨(R u21 Z1096 21),Z5460,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1951,Z6316,Z1951,Z1951⟩,⟨Z2664,Z7256,Z2664,Z2664⟩⟩,⟨⟨(R u70 Z382 70),Z4910,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R (R Z1386 u25 25) u59 59),Z5686,(R (R Z1386 u25 25) u59 59),(R (R Z1386 u25 25) u59 59)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6600,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2876,(R Z7418 u118 118),Z2876,Z2876⟩⟩,⟨⟨Z618,Z5156,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5823,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2305,Z6799,Z2305,Z2305⟩,⟨(R Z3157 u121 121),Z7588,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5306,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6112,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2429 112),(R Z7090 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3758,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z941,Z5353,Z941,Z941⟩,⟨Z1846,Z6170,Z1846,Z1846⟩,⟨(R u112 Z2475 112),Z7139,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u70 Z288 70),Z4758,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R Z1197 u85 85),Z5506,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2006,Z6378,Z2006,Z2006⟩,⟨Z2750,Z7303,Z2750,Z2750⟩⟩,⟨⟨Z505,Z5042,Z505,Z505⟩,⟨(R u96 Z1440 96),Z5738,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2182 122),(R Z6688 u118 118),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u123 Z3031 123),Z7467,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z671,Z5220,Z671,Z671⟩,⟨(R u32 Z1642 32),Z5867,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,Z6852,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7619,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z991,Z5381,Z991,Z991⟩,⟨Z1870,Z6218,Z1870,Z1870⟩,⟨(R u113 Z2513 113),Z7175,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4811,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1238 96),Z5551,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z6434,Z2025,Z2025⟩,⟨Z2817,Z7355,Z2817,Z2817⟩⟩,⟨⟨Z544,Z5070,Z544,Z544⟩,⟨Z1502,Z5767,Z1502,Z1502⟩,⟨Z2228,Z6751,Z2228,Z2228⟩,⟨(R (R Z3074 u58 58) u59 59),Z7497,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z737,Z5243,Z737,Z737⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5960,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2352 48),Z7039,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,(R Z7754 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z174,Z3984,Z174,Z174⟩,⟨Z1036,Z5414,Z1036,Z1036⟩,⟨Z1923,(R Z6276 u118 118),Z1923,Z1923⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7209,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z348,Z4875,Z348,Z348⟩,⟨(R u89 Z1339 89),Z5584,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2067 112),Z6556,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2838,Z7401,Z2838,Z2838⟩⟩,⟨⟨Z588,Z5138,Z588,Z588⟩,⟨(R u96 Z1546 96),Z5794,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),Z6783,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3133,Z7542,Z3133,Z3133⟩⟩,⟨⟨Z768,Z5281,Z768,Z768⟩,⟨Z1757,Z6006,Z1757,Z1757⟩,⟨(R u112 Z2390 112),Z7074,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3509,(R Z7798 u118 118),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z193,Z4656,Z193,Z193⟩,⟨Z1148,Z5470,Z1148,Z1148⟩,⟨(R u70 Z1959 70),Z6324,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2671,Z7261,Z2671,Z2671⟩⟩,⟨⟨Z398,Z4922,Z398,Z398⟩,⟨(R u123 Z1395 123),Z5702,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2141,Z6608,Z2141,Z2141⟩,⟨(R u122 Z2983 122),Z7445,(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z634,Z5183,Z634,Z634⟩,⟨(R u32 Z1581 32),Z5834,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2311,Z6805,Z2311,Z2311⟩,⟨(R Z3181 u58 58),(R Z7592 u118 118),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z894,Z5313,Z894,Z894⟩,⟨Z1809,Z6120,Z1809,Z1809⟩,⟨(R u112 Z2433 112),Z7098,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3762,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5363,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1851,Z6182,Z1851,Z1851⟩,⟨(R u112 Z2479 112),Z7146,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u70 Z293 70),Z4763,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u32 Z1209 32),Z5533,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2013,Z6398,Z2013,Z2013⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7311,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z509 u73 73),Z5058,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1451 96),Z5745,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2193,Z6734,Z2193,Z2193⟩,⟨(R u123 Z3035 123),(R Z7474 u118 118),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z693 u6 6),Z5225,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u96 Z1647 96),Z5871,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2339,Z6859,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7735,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,⟨Z1001,Z5393,Z1001,Z1001⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6236,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2551 113),Z7187,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z4848,Z331,Z331⟩,⟨(R u96 Z1245 96),Z5561,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z6534,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2823,Z7361,Z2823,Z2823⟩⟩,⟨⟨Z555,Z5078,Z555,Z555⟩,⟨(R u89 Z1511 89),Z5777,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u123 Z2232 123),Z6758,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7524,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z741,Z5258,Z741,Z741⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨(R u48 Z2362 48),(R Z7048 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,(R Z7762 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z178,Z4172,Z178,Z178⟩,⟨Z1041,Z5423,Z1041,Z1041⟩,⟨Z1929,Z6292,Z1929,Z1929⟩,⟨Z2645,Z7217,Z2645,Z2645⟩⟩,⟨⟨Z352,Z4894,Z352,Z352⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5603,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u112 Z2074 112),Z6574,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2843,Z7405,Z2843,Z2843⟩⟩,⟨⟨Z599,Z5142,Z599,Z599⟩,⟨(R u96 Z1556 96),Z5809,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),Z6787,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3145,Z7548,Z3145,Z3145⟩⟩,⟨⟨Z774,Z5288,Z774,Z774⟩,⟨Z1762,Z6016,Z1762,Z1762⟩,⟨(R u48 Z2405 48),Z7078,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3566,(R Z7818 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4724,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u21 Z1161 21),Z5476,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1977,(R Z6332 u118 118),Z1977,Z1977⟩,⟨Z2675,Z7272,Z2675,Z2675⟩⟩,⟨⟨Z472,Z4932,Z472,Z472⟩,⟨(R u89 Z1400 89),Z5708,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2162 u58 58),Z6628,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2987 122),Z7449,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5189,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1601 96),Z5848,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,Z6812,Z2315,Z2315⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5326,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1817,Z6136,Z1817,Z1817⟩,⟨(R u112 Z2437 112),(R Z7102 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,Z5371,Z972,Z972⟩,⟨Z1856,Z6201,Z1856,Z1856⟩,⟨(R u112 Z2483 112),(R Z7153 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u70 Z297 70),Z4779,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R u32 Z1216 32),Z5539,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,Z6416,Z2017,Z2017⟩,⟨Z2796,Z7319,Z2796,Z2796⟩⟩,⟨⟨Z519,Z5062,Z519,Z519⟩,⟨Z1466,Z5750,Z1466,Z1466⟩,⟨Z2217,Z6740,Z2217,Z2217⟩,⟨(R u123 Z3045 123),(R Z7482 u118 118),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R u70 Z705 70),Z5230,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1651 96),Z5887,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2343,Z6865,Z2343,Z2343⟩,⟨Z3335,Z7741,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,⟨Z1018,Z5405,Z1018,Z1018⟩,⟨Z1901,Z6254,Z1901,Z1901⟩,⟨(R u113 Z2558 113),(R Z7197 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z335,Z4857,Z335,Z335⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5565,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),Z6542,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2830,(R Z7372 u118 118),Z2830,Z2830⟩⟩,⟨⟨(R Z560 u73 73),Z5105,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1522 32),Z5782,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),Z6765,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,Z7531,Z3109,Z3109⟩⟩,⟨⟨Z746,Z5263,Z746,Z746⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5990,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2376 112),Z7058,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3454,Z7776,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z185,Z4236,Z185,Z185⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5453,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1941,Z6300,Z1941,Z1941⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7223,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z377 u6 6),Z4901,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1368,Z5668,Z1368,Z1368⟩,⟨(R u57 Z2095 57),(R Z6584 u118 118),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2865,Z7413,Z2865,Z2865⟩⟩,⟨⟨Z612,Z5146,Z612,Z612⟩,⟨(R u96 Z1561 96),Z5813,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2287 112),Z6793,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3152 u121 121),Z7556,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5298,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6104,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2409 48),Z7086,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3591,(R Z7836 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4740,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1181,Z5484,Z1181,Z1181⟩,⟨Z1990,Z6348,Z1990,Z1990⟩,⟨Z2679,(R Z7283 u118 118),Z2679,Z2679⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5001,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u123 Z1406 123),Z5721,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u122 Z2168 122),Z6640,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2991 122),Z7455,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z654,Z5198,Z654,Z654⟩,⟨(R u96 Z1605 96),Z5857,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2327,Z6841,Z2327,Z2327⟩,⟨Z3235,(R Z7607 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z923,Z5334,Z923,Z923⟩,⟨Z1821,Z6144,Z1821,Z1821⟩,⟨(R u48 Z2462 48),Z7129,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34232 ok34232)
