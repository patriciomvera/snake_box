import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s19717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043618178033072422952) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 7453115184498247565320) (lf 1433647) (lf 1433647)) (node (lf 8120901657) (lf 7748542328248197529636) (lf 8120901657) (lf 8120901657)) (lf 3539273)) (node (node (lf 42334217674757) (lf 8855274924974350483510) (lf 42334217674757) (lf 42334217674757)) (node (lf 16711622839) (lf 76969169600524) (lf 16711622839) (lf 16711622839)) (node (lf 2105567) (lf 1098989367538040900) (lf 2105567) (lf 2105567)) (lf 6862891436130552741904)) (node (node (lf 14295670941) (lf 725162012774154252) (lf 14295670941) (lf 14295670941)) (node (lf 96718788214909369626001440) (lf 78072708104206) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1684412239320891446) (lf 7896017195049270280216)) (node (node (lf 34636696838159) (lf 909817293339967524) (lf 34636696838159) (lf 34636696838159)) (node (lf 100949364644900102929465358) (lf 945846087204503578) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3293453) (lf 9150566931048665137180))) (node (node (node (lf 1543577607) (lf 8043618180232095678508) (lf 1543577607) (lf 1543577607)) (node (lf 3288670225) (lf 1098953083653931016) (lf 3288670225) (lf 3288670225)) (node (lf 138003542139091) (lf 134148203773990) (lf 138003542139091) (lf 138003542139091)) (lf 3424597)) (node (node (lf 918828891648401546) (lf 8043681238323460374586) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 137451705696443) (lf 76973196328972) (lf 137451705696443) (lf 137451705696443)) (node (lf 565285) (lf 137447141720132) (lf 565285) (lf 565285)) (lf 9372080975723843518480)) (node (node (lf 100615582834835) (lf 725162012908371982) (lf 100615582834835) (lf 100615582834835)) (node (lf 46734412161093) (lf 82470620053526) (lf 46734412161093) (lf 46734412161093)) (lf 139654890217690) (lf 7822320290746845429784)) (node (node (lf 270353) (lf 137449758998566) (lf 270353) (lf 270353)) (node (lf 7583965201) (lf 111055641018394) (lf 7583965201) (lf 7583965201)) (lf 3195163) (lf 6862963501421172195358))) (node (node (node (lf 40133852274697) (lf 8855274920576303972398) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363464596172608782372) (lf 74774038855688) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6241755165) (lf 7382532146) (lf 6241755165) (lf 6241755165)) (lf 3342703)) (node (node (lf 9346855575561) (lf 9150539933640156676168) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091067) (lf 6051207674188580175886) (lf 16980091067) (lf 16980091067)) (node (lf 69826572574799) (lf 111058594152522) (lf 69826572574799) (lf 69826572574799)) (lf 8043492068447412797464)) (node (node (lf 14563877001) (lf 88520752922646) (lf 14563877001) (lf 14563877001)) (node (lf 14027399305) (lf 82470754369558) (lf 14027399305) (lf 14027399305)) (lf 69827243728991) (lf 9372026936926361485336)) (node (node (lf 98967590600869) (lf 17247862852) (lf 98967590600869) (lf 98967590600869)) (node (lf 12544200349672429731908) (lf 137447141638170) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3424553) (lf 8043618172535514284062))) (node (node (node (lf 122891) (lf 8855419035764380090414) (lf 122891) (lf 122891)) (node (lf 104465954168982) (lf 9224317867551502254088) (lf 104465954168982) (lf 104465954168982)) (node (lf 8523604047) (lf 1126015363751493682) (lf 8523604047) (lf 8523604047)) (lf 3219847)) (node (node (lf 5570224147) (lf 9372026973210245202010) (lf 5570224147) (lf 5570224147)) (node (lf 8523341855) (lf 9002749776382260445198) (lf 8523341855) (lf 8523341855)) (lf 8389566549) (lf 9150341748868272947224)) (node (node (lf 1286173) (lf 17247551514) (lf 1286173) (lf 1286173)) (node (lf 59928551710733) (lf 1125982378402545686) (lf 59928551710733) (lf 59928551710733)) (lf 3219847) (lf 6862963500321660567580)) (node (node (lf 3959808011) (lf 134151224066156) (lf 3959808011) (lf 3959808011)) (node (lf 103367511432038939215151174) (lf 90167201644580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424565) (lf 8855419026968287068190)))) (node (node (node (node (lf 155655) (lf 9150512894450206359592) (lf 155655) (lf 155655)) (node (lf 7449468967) (lf 6051171642093026263048) (lf 7449468967) (lf 7449468967)) (node (lf 14564368585) (lf 945846089083928612) (lf 14564368585) (lf 14564368585)) (lf 3293515)) (node (node (lf 86321394720907) (lf 8043681236124437119030) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416524441) (lf 738667307253137420) (lf 12416524441) (lf 12416524441)) (node (lf 1810593) (lf 115456103563332) (lf 1810593) (lf 1810593)) (lf 6862900443329807499280)) (node (node (lf 116560313417874) (lf 738678858970333196) (lf 116560313417874) (lf 116560313417874)) (node (lf 1564833) (lf 78072573902862) (lf 1564833) (lf 1564833)) (lf 13872528070710259286072) (lf 7600878297068635340824)) (node (node (lf 86441664369572614550798358) (lf 10804936742) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 999913480378728590) (lf 1125990074983677978) (lf 999913480378728590) (lf 999913480378728590)) (lf 3408145) (lf 9372080982320913285148))) (node (node (node (lf 2617368583) (lf 8855355984270085161004) (lf 2617368583) (lf 2617368583)) (node (lf 11879702697) (lf 7453223270889304653832) (lf 11879702697) (lf 11879702697)) (node (lf 138003407855819) (lf 134148203790374) (lf 138003407855819) (lf 138003407855819)) (lf 3318163)) (node (node (lf 43432789811215) (lf 8043708259921224646714) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124077) (lf 945832893065232396) (lf 4094124077) (lf 4094124077)) (node (lf 16712081577) (lf 1098993765584617542) (lf 16712081577) (lf 16712081577)) (lf 8043483061248158040088)) (node (node (lf 118209782161559) (lf 88520215805966) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734143692805) (lf 738672806824542230) (lf 46734143692805) (lf 46734143692805)) (lf 139654822838458) (lf 9371846792941266337816)) (node (node (lf 1319057) (lf 115459526115378) (lf 1319057) (lf 1319057)) (node (lf 16174948553) (lf 134148203773978) (lf 16174948553) (lf 16174948553)) (lf 3375389) (lf 6862972508620426952734))) (node (node (node (lf 110512261177481) (lf 7527172397661583638574) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443154597) (lf 74774039003144) (lf 16443154597) (lf 16443154597)) (node (lf 14832853149) (lf 115454224416818) (lf 14832853149) (lf 14832853149)) (lf 3457393)) (node (node (lf 44531361898505) (lf 8855365009061525962828) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091053) (lf 738668406630465550) (lf 16980091053) (lf 16980091053)) (node (lf 1648386740367253550) (lf 1126015363751706706) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 9371657641756916432920)) (node (node (lf 50031738724379) (lf 141297311399958) (lf 50031738724379) (lf 50031738724379)) (node (lf 1486230763086635018) (lf 82467935895574) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1153061709118423230) (lf 6346391615862070296604)) (node (node (lf 10846928735012546469894) (lf 137449758998596) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14564368595) (lf 137447141720090) (lf 14564368595) (lf 14564368595)) (lf 3260715) (lf 9371783745845017919518))) (node (node (node (lf 614411) (lf 9372080992216517935150) (lf 614411) (lf 614411)) (node (lf 3825655861) (lf 5534662810227242549260) (lf 3825655861) (lf 3825655861)) (node (lf 14967070879) (lf 134148338384946) (lf 14967070879) (lf 14967070879)) (lf 3342715)) (node (node (lf 1237139) (lf 9372081032898448162936) (lf 1237139) (lf 1237139)) (node (lf 17114325179) (lf 78070023503886) (lf 17114325179) (lf 17114325179)) (lf 139104933028053) (lf 6862972505321892069400)) (node (node (lf 10478164982626875817996) (lf 10805411866) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 100344827939109294114897932) (lf 909809596020375574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3285391) (lf 7600842270470639566876)) (node (node (lf 163831125229578) (lf 141304022384748) (lf 163831125229578) (lf 163831125229578)) (node (lf 999917878962176150) (lf 1125990074983792676) (lf 999917878962176150) (lf 999917878962176150)) (lf 3375425) (lf 9372026940224896368670)))) (node (node (node (node (lf 1196170) (lf 7527055302971760164908) (lf 1196170) (lf 1196170)) (node (lf 104465417232526) (lf 639585921796259848) (lf 104465417232526) (lf 104465417232526)) (node (lf 16711884953) (lf 1125990074984349732) (lf 16711884953) (lf 16711884953)) (lf 3490125)) (node (node (lf 112710479093899) (lf 9371873831031705026614) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094124059) (lf 7453223273088327909388) (lf 4094124059) (lf 4094124059)) (node (lf 2105553) (lf 7382859844) (lf 2105553) (lf 2105553)) (lf 6862963493724590800912)) (node (node (lf 47830836387863) (lf 945844441829752844) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105533) (lf 945833994321805326) (lf 2105533) (lf 2105533)) (lf 69827377979483) (lf 9150404799263056248856)) (node (node (lf 999887088878010510) (lf 17247551526) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5436465229) (lf 7382286362) (lf 5436465229) (lf 5436465229)) (lf 3211543) (lf 6715371534432717832222))) (node (node (node (lf 4765048839) (lf 9372026947921477763116) (lf 4765048839) (lf 4765048839)) (node (lf 16174686377) (lf 9224110701968642834440) (lf 16174686377) (lf 16174686377)) (node (lf 1810525) (lf 7382859814) (lf 1810525) (lf 1810525)) (lf 3473761)) (node (node (lf 81605370651179753903570950) (lf 8043735281518988918842) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4094074909) (lf 76973733347340) (lf 4094074909) (lf 4094074909)) (node (lf 8389533805) (lf 134148204118086) (lf 8389533805) (lf 8389533805)) (lf 6641539518842936737816)) (node (node (lf 963870386017198226) (lf 1157536164438687758) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 5704818693) (lf 738672809508896790) (lf 5704818693) (lf 5704818693)) (lf 68727329366077) (lf 8043708241229526974488)) (node (node (lf 29139809902597) (lf 134149076582450) (lf 29139809902597) (lf 29139809902597)) (node (lf 1522263958689046546) (lf 7248330778) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 3490077) (lf 8855220868584682405918))) (node (node (node (lf 109962438246537) (lf 8043681231726390607918) (lf 109962438246537) (lf 109962438246537)) (node (lf 31339772796951) (lf 1125974681821151240) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353181) (lf 945866977925742642) (lf 16980353181) (lf 16980353181)) (lf 3252619)) (node (node (lf 114908697059465) (lf 9372062994310682837068) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228341807) (lf 738668406764765198) (lf 4228341807) (lf 4228341807)) (node (lf 13577380161132188794928) (lf 7919747180) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6862945483724127797272)) (node (node (lf 50029859659787) (lf 141298250317850) (lf 50029859659787) (lf 50029859659787)) (node (lf 113813212455051) (lf 1098960780235522070) (lf 113813212455051) (lf 113813212455051)) (lf 1056893) (lf 8043492070646436053020)) (node (node (lf 1384489) (lf 141304022384710) (lf 1384489) (lf 1384489)) (node (lf 1098999269854716114) (lf 909817289648685092) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3457325) (lf 7896107270340352737310))) (node (node (node (lf 111060205011083) (lf 7822320306140008218676) (lf 111060205011083) (lf 111060205011083)) (node (lf 3825639449) (lf 639588120819515404) (lf 3825639449) (lf 3825639449)) (node (lf 14966972575) (lf 7248330820) (lf 14966972575) (lf 14966972575)) (lf 3473789)) (node (node (lf 12147957907) (lf 1157502079175065608) (lf 12147957907) (lf 12147957907)) (node (lf 12819226783) (lf 1098956382188912654) (lf 12819226783) (lf 12819226783)) (lf 138555110105268) (lf 7822203197156533583896)) (node (node (lf 12684861581) (lf 141303619682330) (lf 12684861581) (lf 12684861581)) (node (lf 990906280989769868) (lf 1098960780235997206) (lf 990906280989769868) (lf 990906280989769868)) (lf 3350935) (lf 7379535384781250838556)) (node (node (lf 7315234829) (lf 137449758998646) (lf 7315234829) (lf 7315234829)) (node (lf 5973401685) (lf 90167201792036) (lf 5973401685) (lf 5973401685)) (lf 3506497) (lf 9150368779262130241576)))) (node (node (node (node (lf 2483134469) (lf 9297942734051098345516) (lf 2483134469) (lf 2483134469)) (node (lf 3288719377) (lf 675614715459846152) (lf 3288719377) (lf 3288719377)) (node (lf 67626072694811) (lf 111055641018406) (lf 67626072694811) (lf 67626072694811)) (lf 3277139)) (node (node (lf 112711552868493) (lf 9372062982216054931510) (lf 112711552868493) (lf 112711552868493)) (node (lf 8254873627) (lf 76970377658380) (lf 8254873627) (lf 8254873627)) (node (lf 892997) (lf 134148204118084) (lf 892997) (lf 892997)) (lf 8855220860888101011472)) (node (node (lf 84023517438318590189256710) (lf 1098966829160628236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450145) (lf 1125977980356444174) (lf 1450145) (lf 1450145)) (lf 1702429936701104186) (lf 7600896311467144855576)) (node (node (lf 1318945) (lf 17247879206) (lf 1318945) (lf 1318945)) (node (lf 7583965261) (lf 115454224252954) (lf 7583965261) (lf 7583965261)) (lf 3408153) (lf 7822176178857304195102))) (node (node (node (lf 40133315338245) (lf 7600878309163263246382) (lf 40133315338245) (lf 40133315338245)) (node (lf 1378133375302656018) (lf 74774172975112) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 6241869853) (lf 4698177586) (lf 6241869853) (lf 6241869853)) (lf 3211631)) (node (node (lf 927828394321764490) (lf 9298140900131284402234) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107741) (lf 7748542315054057996300) (lf 8389107741) (lf 8389107741)) (node (lf 68727060930605) (lf 945866980341727306) (lf 68727060930605) (lf 68727060930605)) (lf 7526983234382605828120)) (node (node (lf 10330573028833030774806) (lf 1157559254183215118) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1468220762757849094) (lf 9224110709665224228886) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 9445872513900345000124) (lf 7896161310237346398232)) (node (node (lf 3020201989) (lf 141304022384690) (lf 3020201989) (lf 3020201989)) (node (lf 117661972979858) (lf 1098989367538040858) (lf 117661972979858) (lf 117661972979858)) (lf 3227943) (lf 8043600158137004769310))) (node (node (node (lf 1812045835) (lf 8855364992568851546158) (lf 1812045835) (lf 1812045835)) (node (lf 65424633258007) (lf 74774173237256) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376087583) (lf 115455969345586) (lf 6376087583) (lf 6376087583)) (lf 3424633)) (node (node (lf 7674638256168252833928) (lf 9372026969911710318676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228309023) (lf 7453223274187839537166) (lf 4228309023) (lf 4228309023)) (lf 68727597867093) (lf 7822176175558769311768)) (node (node (lf 85231410240267290920763402) (lf 10805084186) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 119860459298954) (lf 82470620397590) (lf 119860459298954) (lf 119860459298954)) (lf 2105597) (lf 6420223628153316507676)) (node (node (lf 12416524453) (lf 141300801126474) (lf 12416524453) (lf 12416524453)) (node (lf 47834326425623) (lf 90164517290020) (lf 47834326425623) (lf 47834326425623)) (lf 3277107) (lf 8855364983772758523934))) (node (node (node (lf 42333143965709) (lf 9372026952319524274228) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639513) (lf 7453160222693544607756) (lf 8120639513) (lf 8120639513)) (node (lf 1056861) (lf 137447141326916) (lf 1056861) (lf 1056861)) (lf 3383707)) (node (node (lf 14295670931) (lf 141296371859464) (lf 14295670931) (lf 14295670931)) (node (lf 516153) (lf 78072573739022) (lf 516153) (lf 516153)) (lf 69827109511255) (lf 9371729699350954491928)) (node (node (lf 17044242358287) (lf 90168610930724) (lf 17044242358287) (lf 17044242358287)) (node (lf 61028197556295) (lf 90162503909402) (lf 61028197556295) (lf 61028197556295)) (lf 3514795) (lf 9297996768450533867548)) (node (node (lf 846773498580074636) (lf 630578717172793352) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120901717) (lf 1125990074983940132) (lf 8120901717) (lf 8120901717)) (lf 3211591) (lf 7600878305864728363048))))) (node (node (node (node (node (lf 90117) (lf 7822320299542938452008) (lf 90117) (lf 90117)) (node (lf 3288719399) (lf 7748263089678137262088) (lf 3288719399) (lf 3288719399)) (node (lf 14564384981) (lf 909817291930681380) (lf 14564384981) (lf 14564384981)) (lf 3195211)) (node (node (lf 42334217805837) (lf 9297996782744185028662) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 76970377560076) (lf 12416622761) (lf 12416622761)) (node (lf 1826977) (lf 111058593857604) (lf 1826977) (lf 1826977)) (lf 8043483056850111528976)) (node (node (lf 98966516727954) (lf 1157507577001721868) (lf 98966516727954) (lf 98966516727954)) (node (lf 1564861) (lf 1098956382189158414) (lf 1564861) (lf 1564861)) (lf 1684415537855774774) (lf 6863008534118911098904)) (node (node (lf 52228882882575) (lf 90170758889508) (lf 52228882882575) (lf 52228882882575)) (node (lf 114912858300559) (lf 90167201529882) (lf 114912858300559) (lf 114912858300559)) (lf 3211535) (lf 9298140883638609985564))) (node (node (node (lf 2617319431) (lf 9297996777246626889772) (lf 2617319431) (lf 2617319431)) (node (lf 7583703081) (lf 738665108229881864) (lf 7583703081) (lf 7583703081)) (node (lf 138003542139083) (lf 7919403046) (lf 138003542139083) (lf 138003542139083)) (lf 3359063)) (node (node (lf 918828892453732493) (lf 9150485882748046737466) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 137451705696443) (lf 1098955282677383180) (lf 137451705696443) (lf 137451705696443)) (node (lf 2039977) (lf 111057922768966) (lf 2039977) (lf 2039977)) (lf 5829873772398985314328)) (node (node (lf 118207768879251) (lf 88520215707662) (lf 118207768879251) (lf 118207768879251)) (node (lf 5167980613) (lf 1098960780235325462) (lf 5167980613) (lf 5167980613)) (lf 139654890217658) (lf 8043681219631762702360)) (node (node (lf 1319071) (lf 141304022384678) (lf 1319071) (lf 1319071)) (node (lf 14027448525) (lf 115454224400410) (lf 14027448525) (lf 14027448525)) (lf 3244315) (lf 7379472335485979164702))) (node (node (node (lf 40134926082057) (lf 9150422825756193669166) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136868) (lf 74771488866312) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8389369885) (lf 134148203774002) (lf 8389369885) (lf 8389369885)) (lf 3375473)) (node (node (lf 26939175854093) (lf 9150548940839411433544) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058221) (lf 675618011981463566) (lf 12685058221) (lf 12685058221)) (node (lf 69826572574767) (lf 115456103776338) (lf 69826572574767) (lf 69826572574767)) (lf 8855148807692109463576)) (node (node (lf 7969822190145161576584) (lf 88520752939030) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 118761216090248) (lf 1098960780235423766) (lf 118761216090248) (lf 118761216090248)) (lf 69826975227999) (lf 9372062965723380514840)) (node (node (lf 11544101029) (lf 134151224066116) (lf 11544101029) (lf 11544101029)) (node (lf 12544308438262711230546) (lf 7919747098) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3506473) (lf 8855274911780210950174))) (node (node (node (lf 5033287691) (lf 9371927869829187059758) (lf 5033287691) (lf 5033287691)) (node (lf 12752191671) (lf 1098953083654602760) (lf 12752191671) (lf 12752191671)) (node (lf 8523603999) (lf 134148204101682) (lf 8523603999) (lf 8523603999)) (lf 3244411)) (node (node (lf 3422773267) (lf 9372081016405773746266) (lf 3422773267) (lf 3422773267)) (node (lf 12819325111) (lf 738668412133474318) (lf 12819325111) (lf 12819325111)) (lf 8389566517) (lf 9371702677753190219800)) (node (node (lf 33537051025421) (lf 141300800765978) (lf 33537051025421) (lf 33537051025421)) (node (lf 44535388872717) (lf 82470620413974) (lf 44535388872717) (lf 44535388872717)) (lf 3227907) (lf 7527046286976412385308)) (node (node (lf 163831125229612) (lf 141303619682412) (lf 163831125229612) (lf 163831125229612)) (node (lf 119311441748119) (lf 90167335862308) (lf 119311441748119) (lf 119311441748119)) (lf 3359035) (lf 9150566932148176764958)))) (node (node (node (node (lf 155659) (lf 9372026945722454507560) (lf 155659) (lf 155659)) (node (lf 4228243471) (lf 639585916427550728) (lf 4228243471) (lf 4228243471)) (node (lf 14564368537) (lf 90167336337444) (lf 14564368537) (lf 14564368537)) (lf 3342667)) (node (node (lf 95117487743115) (lf 9150485880549023481910) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622825) (lf 738667308058443788) (lf 16711622825) (lf 16711622825)) (node (lf 1777873) (lf 1098993765584617540) (lf 1777873) (lf 1777873)) (lf 7526983229984559317008)) (node (node (lf 116560313417880) (lf 88520081686540) (lf 116560313417880) (lf 116560313417880)) (node (lf 2105535) (lf 7748542316153569624078) (lf 2105535) (lf 2105535)) (lf 13872528070710125068344) (lf 7822239225953552613400)) (node (node (lf 86441664369572614550765582) (lf 17247387686) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 999913480378728590) (lf 4563714074) (lf 999913480378728590) (lf 999913480378728590)) (lf 3440913) (lf 6346436652957855711262))) (node (node (node (lf 4764852231) (lf 9371864818334892130348) (lf 4764852231) (lf 4764852231)) (node (lf 11879686313) (lf 7748371176069194350600) (lf 11879686313) (lf 11879686313)) (node (lf 999920078253867210) (lf 7919419430) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375457)) (node (node (lf 43433863553039) (lf 8855364999165921312826) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124061) (lf 76973062258700) (lf 4094124061) (lf 4094124061)) (node (lf 16174882985) (lf 1126015363751493702) (lf 16174882985) (lf 16174882985)) (lf 6198817661073102192664)) (node (node (lf 118209782210711) (lf 88520215904270) (lf 118209782210711) (lf 118209782210711)) (node (lf 4899512325) (lf 738672806958759958) (lf 4899512325) (lf 4899512325)) (lf 2072701) (lf 7600977376260437671960)) (node (node (lf 1351717) (lf 17247862834) (lf 1351717) (lf 1351717)) (node (lf 14027399313) (lf 7919403034) (lf 14027399313) (lf 14027399313)) (lf 3391773) (lf 7379481342685233922078))) (node (node (node (lf 110512261243017) (lf 7600959373956556062766) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098981675520925860) (lf 74774173220872) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804045) (lf 7248330802) (lf 14832804045) (lf 14832804045)) (lf 3482023)) (node (node (lf 82209907429036952849072140) (lf 9298086866831360507980) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091037) (lf 78067875921934) (lf 16980091037) (lf 16980091037)) (node (lf 1648379043718479918) (lf 115456640663634) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6420223625954293252120)) (node (node (lf 32437673615379) (lf 1157559254720086038) (lf 32437673615379) (lf 32437673615379)) (node (lf 1486237360156401674) (lf 909809593067388950) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 140754602934462) (lf 6862900449926877265948)) (node (node (lf 1324083581899038726) (lf 17247862854) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14832804051) (lf 90163309232164) (lf 14832804051) (lf 14832804051)) (lf 3309867) (lf 7527172388865490616350))) (node (node (node (lf 9597722763) (lf 7379517383576880857140) (lf 9597722763) (lf 9597722763)) (node (lf 3825655849) (lf 6051171644292049518604) (lf 3825655849) (lf 3825655849)) (node (lf 14967038159) (lf 1126034055449444402) (lf 14967038159) (lf 14967038159)) (lf 3391869)) (node (node (lf 1728659) (lf 17247862817) (lf 1728659) (lf 1728659)) (node (lf 12819292335) (lf 909805195020779534) (lf 12819292335) (lf 12819292335)) (lf 139104933028021) (lf 7379481339386699038744)) (node (node (lf 10478164998020239958042) (lf 17247862810) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 114912724082829) (lf 9224281846451064619030) (lf 114912724082829) (lf 114912724082829)) (lf 3293443) (lf 8855220867485170778140)) (node (node (lf 1417261) (lf 17247944814) (lf 1417261) (lf 1417261)) (node (lf 999917878962176150) (lf 90164651655204) (lf 999917878962176150) (lf 999917878962176150)) (lf 3408193) (lf 9372080983420424912926)))) (node (node (node (node (lf 872488965) (lf 7600842279266732589100) (lf 872488965) (lf 872488965)) (node (lf 12752126127) (lf 9224011622776840503304) (lf 12752126127) (lf 12752126127)) (node (lf 1794139) (lf 4563812390) (lf 1794139) (lf 1794139)) (lf 3359055)) (node (node (lf 112711552835723) (lf 9371900852629469298742) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228341787) (lf 9002749775282748817420) (lf 4228341787) (lf 4228341787)) (node (lf 1712289) (lf 134148204101700) (lf 1712289) (lf 1712289)) (lf 9371720687753653223440)) (node (node (lf 30238650327047) (lf 1157540562351046668) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515697) (lf 1098956382189486094) (lf 1515697) (lf 1515697)) (lf 69827377979451) (lf 9297978751853001097240)) (node (node (lf 999903581619609750) (lf 111061479538726) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5436465225) (lf 134148203528218) (lf 5436465225) (lf 5436465225)) (lf 3277079) (lf 6862945487022662680606))) (node (node (node (lf 1122313) (lf 9372080991117006307372) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 74771354402824) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241869909) (lf 134148204101670) (lf 6241869909) (lf 6241869909)) (lf 3490145)) (node (node (lf 81605370723237347941498886) (lf 9371909862027747311674) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8389107765) (lf 1125976880844406796) (lf 8389107765) (lf 8389107765)) (node (lf 7584194637) (lf 137447141654598) (lf 7584194637) (lf 7584194637)) (lf 6715326495137909162008)) (node (node (lf 963870386419859607) (lf 945844441963970574) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11953868503918762827780) (lf 738672809643114518) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 114852675792889672658288700) (lf 9150512885654113337368)) (node (node (lf 3557105701) (lf 141303619682354) (lf 3557105701) (lf 3557105701)) (node (lf 1522266157712302098) (lf 134148203790362) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 3408159) (lf 7379508364282998194206))) (node (node (node (lf 109962438312073) (lf 9150485876150976970798) (lf 109962438312073) (lf 109962438312073)) (node (lf 31339772698647) (lf 909801896486158344) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 111057922768946) (lf 1826911) (lf 1826911)) (lf 3277175)) (node (node (lf 114908697043081) (lf 9372081008709192351820) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341791) (lf 738668407570071566) (lf 4228341791) (lf 4228341791)) (node (lf 140753663295664) (lf 1126034055449444460) (lf 140753663295664) (lf 140753663295664)) (lf 7379454317788934766616)) (node (node (lf 50031738740763) (lf 10804838426) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410282221707) (lf 82468070260758) (lf 120410282221707) (lf 120410282221707)) (lf 1056889) (lf 8855148809891132719132)) (node (node (lf 22542605918217) (lf 141300801044554) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 90167201546276) (lf 1761367) (lf 1761367)) (lf 3506477) (lf 8043681222930297585694))) (node (node (node (lf 1155085) (lf 7896107282434980642868) (lf 1155085) (lf 1155085)) (node (lf 8120639541) (lf 6051207673089068548108) (lf 8120639541) (lf 8120639541)) (node (lf 778333) (lf 7382548548) (lf 778333) (lf 778333)) (lf 3506557)) (node (node (lf 14295441555) (lf 725162012505718792) (lf 14295441555) (lf 14295441555)) (node (lf 17114325167) (lf 78069889384462) (lf 17114325167) (lf 17114325167)) (lf 136355885252788) (lf 7895990173451506008088)) (node (node (lf 14832345229) (lf 17247944730) (lf 14832345229) (lf 14832345229)) (node (lf 990906280989769868) (lf 82471291813910) (lf 990906280989769868) (lf 990906280989769868)) (lf 3416479) (lf 8043618171436002656284)) (node (node (lf 90673421238059478307602444) (lf 141304022384758) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8120901719) (lf 90167336009764) (lf 8120901719) (lf 8120901719)) (lf 3522881) (lf 7379508369780556333096)))) (node (node (node (node (lf 4630618117) (lf 9371765739143089799212) (lf 4630618117) (lf 4630618117)) (node (lf 3288703017) (lf 738665108095582216) (lf 3288703017) (lf 3288703017)) (node (lf 67626072629275) (lf 115454224400422) (lf 67626072629275) (lf 67626072629275)) (lf 3293523)) (node (node (lf 112711552966797) (lf 9372080996614564446262) (lf 112711552966797) (lf 112711552966797)) (node (lf 94905178124558541550665754) (lf 76973196230668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 892965) (lf 7919747140) (lf 892965) (lf 892965)) (lf 9371765723749927010320)) (node (node (lf 84023517546404981246148614) (lf 1157559254048997388) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2105521) (lf 738672804676976662) (lf 2105521) (lf 2105521)) (lf 1702428837122097210) (lf 7896044216647034552344)) (node (node (lf 270367) (lf 134151224066086) (lf 270367) (lf 270367)) (node (lf 5436448785) (lf 7248166938) (lf 5436448785) (lf 5436448785)) (lf 3424537) (lf 8043537107742221467678))) (node (node (node (lf 22541666164741) (lf 7527109347266800336942) (lf 22541666164741) (lf 22541666164741)) (node (lf 1378133375436873746) (lf 74771354501128) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 6241820749) (lf 111055641018418) (lf 6241820749) (lf 6241820749)) (lf 3244399)) (node (node (lf 927837190414786698) (lf 9371927876426256826426) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107381) (lf 945832894810177548) (lf 12685107381) (lf 12685107381)) (node (lf 62129722466349) (lf 9224317903835385970762) (lf 62129722466349) (lf 62129722466349)) (lf 7600770210677578252312)) (node (node (lf 84628054252200188107210760) (lf 1157562552718147598) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1646665) (lf 82467935797270) (lf 1646665) (lf 1646665)) (lf 1153060609606779068) (lf 8043744270026546003992)) (node (node (lf 3557072901) (lf 10805100612) (lf 3557072901) (lf 3557072901)) (node (lf 119860996235410) (lf 1098993765584617498) (lf 119860996235410) (lf 119860996235410)) (lf 3260711) (lf 9371765731446508404766))) (node (node (node (lf 106507) (lf 9150512897748741242926) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 74774710108168) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054863) (lf 115456103563314) (lf 6376054863) (lf 6376054863)) (lf 3449251)) (node (node (lf 1204243) (lf 9372081013107238862932) (lf 1204243) (lf 1204243)) (node (lf 8523341879) (lf 7748371179367729233934) (lf 8523341879) (lf 8523341879)) (lf 68727597867061) (lf 7895963151853741735960)) (node (node (lf 85232590831888008332066826) (lf 8657600538) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 119860593516682) (lf 82470754615318) (lf 119860593516682) (lf 119860593516682)) (lf 2105593) (lf 6862945485923151052828)) (node (node (lf 11342749833) (lf 1157562556744679498) (lf 11342749833) (lf 11342749833)) (node (lf 65426781003799) (lf 90164651507748) (lf 65426781003799) (lf 65426781003799)) (lf 3309875) (lf 9371873817837565493278))) (node (node (node (lf 42334217707533) (lf 9372080995515052818484) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 675616917301673996) (lf 12416639157) (lf 12416639157)) (node (lf 1056857) (lf 945866977925742660) (lf 1056857) (lf 1056857)) (lf 6715299469142098378768)) (node (node (lf 12147990681) (lf 1125988426656464904) (lf 12147990681) (lf 12147990681)) (node (lf 516145) (lf 78070023749646) (lf 516145) (lf 516145)) (lf 69827109511223) (lf 6715425574329711493144)) (node (node (lf 52228882915351) (lf 90170758561828) (lf 52228882915351) (lf 52228882915351)) (node (lf 43435743043599) (lf 90163309215770) (lf 43435743043599) (lf 43435743043599)) (lf 3547567) (lf 9371783744745506291740)) (node (node (lf 103365905588388) (lf 630578717978099720) (lf 103365905588388) (lf 103365905588388)) (node (lf 5973385241) (lf 909817289648947236) (lf 5973385241) (lf 5973385241)) (lf 3227975) (lf 9371765736944066543656))))) (node (node (node (node (node (lf 155653) (lf 7896107275837910876200) (lf 155653) (lf 155653)) (node (lf 26941189316623) (lf 630578722541502472) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384969) (lf 909817292064899108) (lf 14564384969) (lf 14564384969)) (lf 3244363)) (node (node (lf 81000834017446539126980612) (lf 7822320307239519846454) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416622745) (lf 76973196132364) (lf 12416622745) (lf 12416622745)) (node (lf 1810649) (lf 1126010965704917060) (lf 1810649) (lf 1810649)) (lf 9371648630159615164432)) (node (node (lf 116558702772370) (lf 88520081489932) (lf 116558702772370) (lf 116558702772370)) (node (lf 1564857) (lf 78073244975118) (lf 1564857) (lf 1564857)) (lf 2039929) (lf 7379517368183718068248)) (node (node (lf 52231030431767) (lf 141298250907684) (lf 52231030431767) (lf 52231030431767)) (node (lf 122609439694991) (lf 90167335747610) (lf 122609439694991) (lf 122609439694991)) (lf 3244303) (lf 9371927859933582409756))) (node (node (node (lf 4764803079) (lf 9371783753541599313964) (lf 4764803079) (lf 4764803079)) (node (lf 7583703057) (lf 738665109035188232) (lf 7583703057) (lf 7583703057)) (node (lf 138003676356819) (lf 137447141310502) (lf 138003676356819) (lf 138003676356819)) (lf 3359067)) (node (node (lf 1171471) (lf 8043699252721969889338) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 76970512121868) (lf 1548349) (lf 1548349)) (node (lf 1646761) (lf 1098989367538040902) (lf 1646761) (lf 1646761)) (lf 6862891440528599253016)) (node (node (lf 100615985504407) (lf 141296773840910) (lf 100615985504407) (lf 100615985504407)) (node (lf 42336097181701) (lf 738672804811276310) (lf 42336097181701) (lf 42336097181701)) (lf 1144052860663316666) (lf 9150485864056349065240)) (node (node (lf 1319069) (lf 10805084210) (lf 1319069) (lf 1319069)) (node (lf 14027448521) (lf 7248314394) (lf 14027448521) (lf 14027448521)) (lf 3277083) (lf 7527046288075924013086))) (node (node (node (lf 92919001391241) (lf 9297996778346138517550) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416622757) (lf 909801896486141960) (lf 12416622757) (lf 12416622757)) (node (lf 14832853197) (lf 7919403058) (lf 14832853197) (lf 14832853197)) (lf 3408241)) (node (node (lf 44531361898509) (lf 9372026963314640552008) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058205) (lf 675618013994729486) (lf 12685058205) (lf 12685058205)) (node (lf 62129856700463) (lf 1098993765584830546) (lf 62129856700463) (lf 62129856700463)) (lf 9150296712871999160344)) (node (node (lf 32437673631771) (lf 909815645481811990) (lf 32437673631771) (lf 32437673631771)) (node (lf 1663051) (lf 82471291240470) (lf 1663051) (lf 1663051)) (lf 115457138711704186634616894) (lf 9372080980121890029592)) (node (node (lf 12080971941) (lf 141303619682372) (lf 12080971941) (lf 12080971941)) (node (lf 12544308438262509879364) (lf 134148338384922) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3195179) (lf 9150422816960100646942))) (node (node (node (lf 221195) (lf 9298239972726016966702) (lf 221195) (lf 221195)) (node (lf 104465954168982) (lf 74774710419464) (lf 104465954168982) (lf 104465954168982)) (node (lf 14967070935) (lf 7919730738) (lf 14967070935) (lf 14967070935)) (lf 3277179)) (node (node (lf 5570256915) (lf 9372063014101892137072) (lf 5570256915) (lf 5570256915)) (node (lf 12819325103) (lf 9224110705267177717774) (lf 12819325103) (lf 12819325103)) (lf 68727329169461) (lf 6641611576436974796824)) (node (node (lf 51129237069837) (lf 115459526115354) (lf 51129237069837) (lf 51129237069837)) (node (lf 59928551661581) (lf 1098960780235685910) (lf 59928551661581) (lf 59928551661581)) (lf 3252619) (lf 9371720694350722990108)) (node (node (lf 163830319906826) (lf 17247944812) (lf 163830319906826) (lf 163830319906826)) (node (lf 122609976631447) (lf 1098968476816916516) (lf 122609976631447) (lf 122609976631447)) (lf 3391803) (lf 9298140884738121613342)))) (node (node (node (node (lf 1161938600137375748) (lf 9372080988917983051816) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7449468943) (lf 639585918440816648) (lf 7449468943) (lf 7449468943)) (node (lf 16711885001) (lf 90167873208356) (lf 16711885001) (lf 16711885001)) (lf 3391821)) (node (node (lf 112709673787531) (lf 9371846809433940754486) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622809) (lf 738667309266403340) (lf 16711622809) (lf 16711622809)) (node (lf 2105561) (lf 115456640434244) (lf 2105561) (lf 2105561)) (lf 8043492064049366286352)) (node (node (lf 1237015) (lf 88520081833996) (lf 1237015) (lf 1237015)) (node (lf 1548473) (lf 909805197302775822) (lf 1548473) (lf 1548473)) (lf 1153058410180837560) (lf 7896026202248525037592)) (node (node (lf 105014031999119) (lf 10805084198) (lf 105014031999119) (lf 105014031999119)) (node (lf 122059751022734) (lf 4697931802) (lf 122059751022734) (lf 122059751022734)) (lf 3490065) (lf 6420223629252828135454))) (node (node (node (lf 2617434119) (lf 8855364991469339918380) (lf 2617434119) (lf 2617434119)) (node (lf 11879686289) (lf 738665112927502344) (lf 11879686289) (lf 11879686289)) (node (lf 1126021967399051474) (lf 111057922768934) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3408225)) (node (node (lf 43432789794827) (lf 9298086856935755857978) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107771) (lf 76973196476428) (lf 8389107771) (lf 8389107771)) (node (lf 16711753897) (lf 134148204101702) (lf 16711753897) (lf 16711753897)) (lf 6346391613663047041048)) (node (node (lf 819742003801809042) (lf 88520216051726) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 5704884293) (lf 7453223278585886048278) (lf 5704884293) (lf 5704884293)) (lf 68727732084845) (lf 7822347312344609701912)) (node (node (lf 29140078370853) (lf 17247879218) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728595) (lf 137447141310490) (lf 1728595) (lf 1728595)) (lf 3440925) (lf 7600842271570151194654))) (node (node (node (lf 92369178460297) (lf 7822320302841473335342) (lf 92369178460297) (lf 92369178460297)) (node (lf 1499191) (lf 1098953083654275080) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 134148203790386) (lf 14832803997) (lf 14832803997)) (lf 3506545)) (node (node (lf 82209907429036952849055752) (lf 8855419052257054507084) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564735) (lf 78069889187854) (lf 1564735) (lf 1564735)) (node (lf 1648386740299874350) (lf 9224471030620763357266) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 6641584554839210524696)) (node (node (lf 50029859659795) (lf 141297311465494) (lf 50029859659795) (lf 50029859659795)) (node (lf 1486237360290619402) (lf 945838390623223830) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2105473) (lf 7379409283991684235292)) (node (node (lf 1324087979945549830) (lf 17247944774) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 16443416787) (lf 90164517191716) (lf 16443416787) (lf 16443416787)) (lf 3326251) (lf 7600959365160463040542))) (node (node (node (lf 13624254603) (lf 9371765743541136310324) (lf 13624254603) (lf 13624254603)) (node (lf 3825655833) (lf 639588117464072204) (lf 3825655833) (lf 3825655833)) (node (lf 14967038111) (lf 111055641034820) (lf 14967038111) (lf 14967038111)) (lf 3416479)) (node (node (lf 14161207443) (lf 141303619682337) (lf 14161207443) (lf 14161207443)) (node (lf 12819292319) (lf 78072573640718) (lf 12819292319) (lf 12819292319)) (lf 136905641074869) (lf 7527055291976643887128)) (node (node (lf 85837127663781805736280076) (lf 17247879194) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 121509793849485) (lf 945838392368316438) (lf 121509793849485) (lf 121509793849485)) (lf 3318163) (lf 9371729701549977747484)) (node (node (lf 3020201997) (lf 141304022384750) (lf 3020201997) (lf 3020201997)) (node (lf 122060287959190) (lf 909817289648930852) (lf 122060287959190) (lf 122060287959190)) (lf 3440961) (lf 6641611585233067819048)))) (node (node (node (node (lf 2483101701) (lf 8043564137036567134252) (lf 2483101701) (lf 2483101701)) (node (lf 104465417232526) (lf 6051207670890045292552) (lf 104465417232526) (lf 104465417232526)) (node (lf 67626072694859) (lf 7248166950) (lf 67626072694859) (lf 67626072694859)) (lf 3195219)) (node (node (lf 95118293082253) (lf 9371909859828724056118) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959840795) (lf 738667312621846540) (lf 3959840795) (lf 3959840795)) (node (lf 9445732885817342951584) (lf 7919730756) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6862972500923845558288)) (node (node (lf 47832447049751) (lf 141296640294924) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515681) (lf 78073245302798) (lf 1515681) (lf 1515681)) (lf 68727731871803) (lf 9371765728147973521432)) (node (node (lf 999903581619609742) (lf 141300800765990) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 7583965263) (lf 7919157274) (lf 7583965263) (lf 7583965263)) (lf 3293463) (lf 7379454321087469649950))) (node (node (node (lf 13745036271621) (lf 7379508373079091216430) (lf 13745036271621) (lf 13745036271621)) (node (lf 11289668611578937106450) (lf 74771488620552) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 6241869901) (lf 7919730726) (lf 6241869901) (lf 6241869901)) (lf 3514795)) (node (node (lf 81605370723245044522893318) (lf 8855419042361449857082) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4094009373) (lf 909804095509413900) (lf 4094009373) (lf 4094009373)) (node (lf 7584194605) (lf 1126034055449444422) (lf 7584194605) (lf 7584194605)) (lf 6862900447727854010392)) (node (node (lf 963870386419851410) (lf 141296774512654) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1468216364308684806) (lf 9002749780780306956310) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 114852675792889672121417788) (lf 9298086838244058185752)) (node (node (lf 2751766533) (lf 10805493810) (lf 2751766533) (lf 2751766533)) (node (lf 1522266157846519826) (lf 137447141326874) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 3522847) (lf 8043591150937750011934))) (node (node (node (lf 1138699) (lf 7896134300734210031662) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 945830694041993224) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087639) (lf 111058056986674) (lf 6376087639) (lf 6376087639)) (lf 3309943)) (node (node (lf 7674638256168252850316) (lf 9372026966613175435342) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341883) (lf 738668408778031118) (lf 8523341883) (lf 8523341883)) (node (lf 2007157) (lf 137447141720172) (lf 2007157) (lf 2007157)) (lf 7527028270378879615000)) (node (node (lf 50031738707987) (lf 17247289370) (lf 50031738707987) (lf 50031738707987)) (node (lf 120410416439435) (lf 909809593067536406) (lf 120410416439435) (lf 120410416439435)) (lf 1056881) (lf 9297870667660967264284)) (node (node (lf 10920724719606218129416) (lf 141300801060938) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 48934106488855) (lf 90167872634916) (lf 48934106488855) (lf 48934106488855)) (lf 3195187) (lf 9150485867354883948574))) (node (node (node (lf 42332338626565) (lf 8043681235024925491252) (lf 42332338626565) (lf 42332338626565)) (node (lf 3825541145) (lf 675616912469835788) (lf 3825541145) (lf 3825541145)) (node (lf 778329) (lf 134148203790404) (lf 778329) (lf 778329)) (lf 3539325)) (node (node (lf 12147990675) (lf 88519813054472) (lf 12147990675) (lf 12147990675)) (node (lf 17114325151) (lf 78070023602190) (lf 17114325151) (lf 17114325151)) (lf 138554908508340) (lf 8043564126041450856472)) (node (node (lf 990895282853224588) (lf 137449758998554) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 120960239378572) (lf 82471291830294) (lf 120960239378572) (lf 120960239378572)) (lf 3449251) (lf 8855274910680699322396)) (node (node (lf 97318390243469) (lf 5239505895649074839560) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401625) (lf 1098968476817063972) (lf 5973401625) (lf 5973401625)) (lf 3547567) (lf 7600869298665473605672)))) (node (node (node (node (lf 4630814725) (lf 7527109346167288709164) (lf 4630814725) (lf 4630814725)) (node (lf 3288702993) (lf 74769341038600) (lf 3288702993) (lf 3288702993)) (node (lf 104576584825608357357961242) (lf 7248314406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3342675)) (node (node (lf 774704907479523466) (lf 7822320309438543102010) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12752224443) (lf 76970377756684) (lf 12752224443) (lf 12752224443)) (node (lf 958533) (lf 137447141654596) (lf 958533) (lf 958533)) (lf 8043618164838932889616)) (node (node (lf 84023517546408279781031942) (lf 1125988426924900364) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2105505) (lf 82467935698966) (lf 2105505) (lf 2105505)) (lf 1702429936633724986) (lf 8043618169236979400728)) (node (node (lf 270365) (lf 141303619682342) (lf 270365) (lf 270365)) (node (lf 7583965257) (lf 134148203626522) (lf 7583965257) (lf 7583965257)) (lf 3490073) (lf 9150341752166807830558))) (node (node (node (lf 40134925950981) (lf 7600896323561772761134) (lf 40134925950981) (lf 40134925950981)) (node (lf 1482805) (lf 909801896485994504) (lf 1482805) (lf 1482805)) (node (lf 8389369941) (lf 115454224400434) (lf 8389369941) (lf 8389369941)) (lf 3285391)) (node (node (lf 927837191354310794) (lf 9372026955618059157562) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107373) (lf 9224317869750525509644) (lf 12685107373) (lf 12685107373)) (node (lf 7315497005) (lf 1098989367538319434) (lf 7315497005) (lf 7315497005)) (lf 7822131139562495524888)) (node (node (lf 10330573028833030774792) (lf 88520752676886) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 40136939708425) (lf 909809593067290646) (lf 40136939708425) (lf 40136939708425)) (lf 1153060609204125884) (lf 9150548914451132366872)) (node (node (lf 99517413531813) (lf 115459526115396) (lf 99517413531813) (lf 99517413531813)) (node (lf 119861130453138) (lf 1126015363751493658) (lf 119861130453138) (lf 119861130453138)) (lf 3309863) (lf 7379535385880762466334))) (node (node (node (lf 5033271307) (lf 9298086850338686091310) (lf 5033271307) (lf 5033271307)) (node (lf 65425170161687) (lf 7748542312855034740744) (lf 65425170161687) (lf 65425170161687)) (node (lf 8523604055) (lf 1098993765584617522) (lf 8523604055) (lf 8523604055)) (lf 3506553)) (node (node (lf 1812127763) (lf 9372026971011221946454) (lf 1812127763) (lf 1812127763)) (node (lf 4228243487) (lf 738668411462385678) (lf 4228243487) (lf 4228243487)) (lf 8121131093) (lf 8043537104443686584344)) (node (node (lf 85232590957988797898440714) (lf 17247535130) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 59928551710789) (lf 1098960780235669526) (lf 59928551710789) (lf 59928551710789)) (lf 2105585) (lf 7379454319987958022172)) (node (node (lf 828759099802157192) (lf 115459526328402) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 65427317907479) (lf 909817289648783396) (lf 65427317907479) (lf 65427317907479)) (lf 3326259) (lf 8043735266125826129950))) (node (node (node (lf 24740957888517) (lf 7379535399074901999670) (lf 24740957888517) (lf 24740957888517)) (node (lf 12416639145) (lf 738667307118837772) (lf 12416639145) (lf 12416639145)) (node (lf 106390194915959185433296928) (lf 111057922768964) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 5829873768000938803216)) (node (node (lf 14295474329) (lf 725157614727577612) (lf 14295474329) (lf 14295474329)) (node (lf 1056829) (lf 945833992576860174) (lf 1056829) (lf 1056829)) (lf 66528440148023) (lf 7379508360984463310872)) (node (node (lf 52228882915343) (lf 141298250580004) (lf 52228882915343) (lf 52228882915343)) (node (lf 61028197556239) (lf 90164517175322) (lf 61028197556239) (lf 61028197556239)) (lf 3383707) (lf 8043681221830785957916)) (node (node (lf 103365905588364) (lf 630578719186059272) (lf 103365905588364) (lf 103365905588364)) (node (lf 8120901705) (lf 90167201808420) (lf 8120901705) (lf 8120901705)) (lf 3293511) (lf 7379535391378320605224))))) (node (node (node (node (node (lf 90119) (lf 9150485872852442087464) (lf 90119) (lf 90119)) (node (lf 3154436111) (lf 9224002615577585745928) (lf 3154436111) (lf 3154436111)) (node (lf 14564384921) (lf 945846088949710884) (lf 14564384921) (lf 14564384921)) (lf 3260747)) (node (node (lf 81000834017453136196747268) (lf 7896107283534492270646) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16711622837) (lf 1098955282677186572) (lf 16711622837) (lf 16711622837)) (node (lf 2105565) (lf 115455969345604) (lf 2105565) (lf 2105565)) (lf 6346391609265000529936)) (node (node (lf 116560313385106) (lf 141296639623180) (lf 116560313385106) (lf 116560313385106)) (node (lf 1564849) (lf 1125977980356034574) (lf 1564849) (lf 1564849)) (lf 113643749955258445950812216) (lf 7527091320773662916632)) (node (node (lf 52231030431759) (lf 1125990074983677985) (lf 52231030431759) (lf 52231030431759)) (node (lf 122059751022794) (lf 90167872618522) (lf 122059751022794) (lf 122059751022794)) (lf 3293455) (lf 9372026939125384740892))) (node (node (node (lf 1543626759) (lf 7600977387255553949740) (lf 1543626759) (lf 1543626759)) (node (lf 11879702701) (lf 738665110243147784) (lf 11879702701) (lf 11879702701)) (node (lf 138003676356811) (lf 7248330790) (lf 138003676356811) (lf 138003676356811)) (lf 3539291)) (node (node (lf 25840603766799) (lf 9298077849736501100602) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124085) (lf 909804095509397516) (lf 4094124085) (lf 4094124085)) (node (lf 16712081609) (lf 115455969345606) (lf 16712081609) (lf 16712081609)) (lf 7379400274593406222360)) (node (node (lf 118208171548823) (lf 1157515273717448718) (lf 118208171548823) (lf 118208171548823)) (node (lf 5704851525) (lf 738672805616582678) (lf 5704851525) (lf 5704851525)) (lf 138555311210682) (lf 9298059816646293913624)) (node (node (lf 1319065) (lf 10805100594) (lf 1319065) (lf 1319065)) (node (lf 14027432137) (lf 7382532122) (lf 14027432137) (lf 14027432137)) (lf 3293467) (lf 8043555122140730982430))) (node (node (node (lf 110511187435657) (lf 9371783754641110941742) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685058213) (lf 945830694041976840) (lf 12685058213) (lf 12685058213)) (node (lf 16980353243) (lf 137447141310514) (lf 16980353243) (lf 16980353243)) (lf 3441009)) (node (node (lf 26939175854089) (lf 8043708269816829296716) (lf 26939175854089) (lf 26939175854089)) (node (lf 12684992669) (lf 9224047654872394416142) (lf 12684992669) (lf 12684992669)) (node (lf 69826438094895) (lf 115456640647250) (lf 69826438094895) (lf 69826438094895)) (lf 9297870665461944008728)) (node (node (lf 50029859676187) (lf 88520753250326) (lf 50029859676187) (lf 50029859676187)) (node (lf 50033081294923) (lf 1125982378402299926) (lf 50033081294923) (lf 50033081294923)) (lf 115457138711701987074490430) (lf 6198817663272125448220)) (node (node (lf 12081004709) (lf 7919403041) (lf 12081004709) (lf 12081004709)) (node (lf 12544308438262711230532) (lf 1126034055449444378) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3244331) (lf 9297996769550045495326))) (node (node (node (lf 5033385995) (lf 9372026949020989390894) (lf 5033385995) (lf 5033385995)) (node (lf 1515577) (lf 1125974681821478920) (lf 1515577) (lf 1515577)) (node (lf 14967070927) (lf 137447141638194) (lf 14967070927) (lf 14967070927)) (lf 3309947)) (node (node (lf 5570453523) (lf 9372081028500401651824) (lf 5570453523) (lf 5570453523)) (node (lf 12819325087) (lf 78069889286158) (lf 12819325087) (lf 12819325087)) (lf 7852433461) (lf 6715398552731947221016)) (node (node (lf 10478020867438799962124) (lf 141301337702426) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 100344237589254090412032012) (lf 909809595349286934) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3260675) (lf 6862972507520915324956)) (node (node (lf 163831125213194) (lf 137449758998636) (lf 163831125213194) (lf 163831125213194)) (node (lf 122060287959250) (lf 90167872733220) (lf 122060287959250) (lf 122060287959250)) (lf 3350935) (lf 9371927861033094037534)))) (node (node (node (node (lf 1204363) (lf 6862972516317008347180) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 639585918575034376) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564270233) (lf 9224471005331995918372) (lf 14564270233) (lf 14564270233)) (lf 3457357)) (node (node (lf 95118293049483) (lf 9371864823832450269238) (lf 95118293049483) (lf 95118293049483)) (node (lf 1531963) (lf 738667309400621068) (lf 1531963) (lf 1531963)) (node (lf 1777825) (lf 1126015363751493700) (lf 1777825) (lf 1777825)) (lf 6715371526736136437776)) (node (node (lf 30238650343447) (lf 88520081850380) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548449) (lf 9224281842053018107918) (lf 1548449) (lf 1548449)) (lf 2056315) (lf 8043600154838469885976)) (node (node (lf 855771900802154638) (lf 10805100582) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1712209) (lf 7248068634) (lf 1712209) (lf 1712209)) (lf 3522833) (lf 6641584558137745408030))) (node (node (node (lf 4764917767) (lf 9298140892434703007788) (lf 4764917767) (lf 4764917767)) (node (lf 16174686381) (lf 738665113598590984) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967399051466) (lf 115455969345574) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3440993)) (node (node (lf 43433863667727) (lf 9371873833230728282170) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074925) (lf 1098955282677530636) (lf 4094074925) (lf 4094074925)) (node (lf 136355549610152) (lf 7919730758) (lf 136355549610152) (lf 136355549610152)) (lf 6420178589958019465240)) (node (node (lf 963857191877664914) (lf 141296774201358) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 5167947781) (lf 7748371183765775745046) (lf 5167947781) (lf 5167947781)) (lf 68727329366109) (lf 7896134288639582126104)) (node (node (lf 3020234789) (lf 134151224066098) (lf 3020234789) (lf 3020234789)) (node (lf 50033618231379) (lf 115454224416794) (lf 50033618231379) (lf 50033618231379)) (lf 3473693) (lf 8043564129339985739806))) (node (node (node (lf 109961364504713) (lf 7896107279136445759534) (lf 109961364504713) (lf 109961364504713)) (node (lf 31339772796967) (lf 74774710091784) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832738461) (lf 7919419442) (lf 14832738461) (lf 14832738461)) (lf 3539313)) (node (node (lf 79724190736521) (lf 9372026965513663807564) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341815) (lf 945833992576516110) (lf 4228341815) (lf 4228341815)) (node (lf 13577380161132323012656) (lf 134148204118124) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6715371531134182948888)) (node (node (lf 32437673615371) (lf 90170758299674) (lf 32437673615371) (lf 32437673615371)) (node (lf 120410416455883) (lf 82470620250134) (lf 120410416455883) (lf 120410416455883)) (lf 1056895) (lf 7526983236581629083676)) (node (node (lf 1324087980348203014) (lf 137449758998598) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 16443449557) (lf 90164651409444) (lf 16443449557) (lf 16443449557)) (lf 3440941) (lf 7822320294045380313118))) (node (node (node (lf 13624270987) (lf 8043618184630142189620) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 639588120148426764) (lf 8120639543) (lf 8120639543)) (node (lf 17114587343) (lf 115454224416836) (lf 17114587343) (lf 17114587343)) (lf 3441021)) (node (node (lf 10537345171) (lf 725156514947497992) (lf 10537345171) (lf 10537345171)) (node (lf 17114325175) (lf 78072707858446) (lf 17114325175) (lf 17114325175)) (lf 138555110105300) (lf 7600842268271616311320)) (node (node (lf 10478164998020239958028) (lf 134151224066074) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 120960239378634) (lf 9002956946363166375958) (lf 120960239378634) (lf 120960239378634)) (lf 3326211) (lf 9371765730346996776988)) (node (node (lf 7315234853) (lf 141303619698804) (lf 7315234853) (lf 7315234853)) (node (lf 1777753) (lf 945846087204765732) (lf 1777753) (lf 1777753)) (lf 3473729) (lf 7379481348182792060968)))) (node (node (node (node (lf 4630585349) (lf 8855220876281263800364) (lf 4630585349) (lf 4630585349)) (node (lf 104465417232526) (lf 675614713446580232) (lf 104465417232526) (lf 104465417232526)) (node (lf 50033349713947) (lf 4698177574) (lf 50033349713947) (lf 50033349713947)) (lf 3227987)) (node (node (lf 112710479126669) (lf 9372026953419035902006) (lf 112710479126669) (lf 112710479126669)) (node (lf 8254873651) (lf 9224110704167666089996) (lf 8254873651) (lf 8254873651)) (node (lf 958573) (lf 137447141638212) (lf 958573) (lf 958573)) (lf 7600842263873569800208)) (node (node (lf 84022336846697872777953286) (lf 141296640311308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2105529) (lf 1125977980356378638) (lf 2105529) (lf 2105529)) (lf 69827243499579) (lf 7379535382582227583000)) (node (node (lf 8191210140627843072142) (lf 17247862822) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436465169) (lf 4563812378) (lf 5436465169) (lf 5436465169)) (lf 3326231) (lf 7527028273677414498334))) (node (node (node (lf 22541129293829) (lf 6863008546213539004462) (lf 22541129293829) (lf 22541129293829)) (node (lf 1378131176279400466) (lf 74774038757384) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8389369947) (lf 137447141638182) (lf 8389369947) (lf 8389369947)) (lf 3539297)) (node (node (lf 783713206245908618) (lf 9150566947541339553850) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107757) (lf 1098955282677547020) (lf 8389107757) (lf 8389107757)) (node (lf 68727060930637) (lf 945866979670638666) (lf 68727060930637) (lf 68727060930637)) (lf 7379409281792660979736)) (node (node (lf 1253401) (lf 141296774529038) (lf 1253401) (lf 1253401)) (node (lf 1468220762355195910) (lf 738672810179985430) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 114852675792886373586534460) (lf 9371873814539030609944)) (node (node (lf 3557138469) (lf 17247944754) (lf 3557138469) (lf 3557138469)) (node (lf 120410953392339) (lf 111057922768922) (lf 120410953392339) (lf 120410953392339)) (lf 3211559) (lf 7527091324072197799966))) (node (node (node (lf 1006739467) (lf 8043708253324154880046) (lf 1006739467) (lf 1006739467)) (node (lf 65424633258023) (lf 74774039019528) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523604059) (lf 1098989367538040882) (lf 8523604059) (lf 8523604059)) (lf 3408249)) (node (node (lf 7674638256168252850312) (lf 9372081009808703979598) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309039) (lf 738668408912248846) (lf 4228309039) (lf 4228309039)) (lf 8389599349) (lf 7600815246673852039192)) (node (node (lf 50031738707979) (lf 17247387674) (lf 50031738707979) (lf 50031738707979)) (node (lf 113263389532298) (lf 945838390623371286) (lf 113263389532298) (lf 113263389532298)) (lf 2105599) (lf 9371657643955939688476)) (node (node (lf 11879653541) (lf 1157559258209747018) (lf 11879653541) (lf 11879653541)) (node (lf 65426781003847) (lf 1125990074983694372) (lf 65426781003847) (lf 65426781003847)) (lf 3227955) (lf 9298059819944828796958))) (node (node (node (lf 24740957921293) (lf 9371864822732938641460) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639529) (lf 675616914483101708) (lf 8120639529) (lf 8120639529)) (node (lf 761945) (lf 7919419460) (lf 761945) (lf 761945)) (lf 3359103)) (node (node (lf 14295474323) (lf 88519813398536) (lf 14295474323) (lf 14295474323)) (node (lf 9371806279240076607646) (lf 945833992576712718) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1135043461982617780) (lf 9150368770466037219352)) (node (node (lf 1302559) (lf 141304022384666) (lf 1302559) (lf 1302559)) (node (lf 1695823) (lf 1098960780370280470) (lf 1695823) (lf 1695823)) (lf 3482023) (lf 9150422815860589019164)) (node (node (lf 103915460010125) (lf 6051162634893771505672) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973385289) (lf 90167872880676) (lf 5973385289) (lf 5973385289)) (lf 3293509) (lf 7379517376979811090472)))) (node (node (node (node (lf 1006706695) (lf 7600896322462261133356) (lf 1006706695) (lf 1006706695)) (node (lf 7583703085) (lf 945830694041632776) (lf 7583703085) (lf 7583703085)) (node (lf 104576584825608357357895706) (lf 7382532134) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391829)) (node (node (lf 918820095555379338) (lf 7896107285733515526202) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 137451705696443) (lf 909804095509250060) (lf 137451705696443) (lf 137451705696443)) (node (lf 958501) (lf 1126034055449444420) (lf 958501) (lf 958501)) (lf 9372026932528314974224)) (node (node (lf 87421443301523) (lf 1157562552583929868) (lf 87421443301523) (lf 87421443301523)) (node (lf 9445588753034933305504) (lf 945838390623027222) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139105067032763) (lf 7600959361861928157208)) (node (node (lf 270361) (lf 17247944742) (lf 270361) (lf 270361)) (node (lf 5436416017) (lf 4698177562) (lf 5436416017) (lf 5436416017)) (lf 3522841) (lf 6420241643651337650206))) (node (node (node (lf 22541666230281) (lf 8043618181331607306286) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 945830694041829384) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820701) (lf 7248314418) (lf 6241820701) (lf 6241820701)) (lf 3309935)) (node (node (lf 1187857) (lf 9372062984415078187066) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 76973733675020) (lf 12685107357) (lf 12685107357)) (node (lf 68726792233005) (lf 1126010965705195594) (lf 68726792233005) (lf 68726792233005)) (lf 7895918115857467949080)) (node (node (lf 10268893321) (lf 141297310810134) (lf 10268893321) (lf 10268893321)) (node (lf 12101460473106039078920) (lf 82470620151830) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 69827243729007) (lf 9371909843336049639448)) (node (node (lf 98967590600869) (lf 10805411908) (lf 98967590600869) (lf 98967590600869)) (node (lf 1744981) (lf 134148204101658) (lf 1744981) (lf 1744981)) (lf 3326247) (lf 7527109338470707314718))) (node (node (node (lf 1812062219) (lf 9371873826633658515502) (lf 1812062219) (lf 1812062219)) (node (lf 65424633159703) (lf 945830695786921992) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054815) (lf 115456640434226) (lf 6376054815) (lf 6376054815)) (lf 3539321)) (node (node (lf 3422740499) (lf 9372081014206750490710) (lf 3422740499) (lf 3422740499)) (node (lf 8523341871) (lf 738668411596603406) (lf 8523341871) (lf 8523341871)) (lf 66528305913909) (lf 8855193843688383250456)) (node (node (lf 85232590957989897410068490) (lf 10805100570) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 42336231399437) (lf 82471291486230) (lf 42336231399437) (lf 42336231399437)) (lf 3195139) (lf 8043537106642709839900)) (node (node (lf 3959808045) (lf 17247879276) (lf 3959808045) (lf 3959808045)) (node (lf 65426780905495) (lf 945846087204618276) (lf 65426780905495) (lf 65426780905495)) (lf 3391797) (lf 8043744273325080887326))) (node (node (node (lf 42333143932933) (lf 7600896327959819272246) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416639129) (lf 76968364294156) (lf 12416639129) (lf 12416639129)) (node (lf 1827033) (lf 111058056986692) (lf 1827033) (lf 1827033)) (lf 6715317483540607893520)) (node (node (lf 14295670937) (lf 1157503178955145228) (lf 14295670937) (lf 14295670937)) (node (lf 466993) (lf 78072573886478) (lf 466993) (lf 466993)) (lf 69826975031351) (lf 7600869289869380583448)) (node (node (lf 52231030431771) (lf 909817289648668705) (lf 52231030431771) (lf 52231030431771)) (node (lf 61028197523471) (lf 90164651393050) (lf 61028197523471) (lf 61028197523471)) (lf 3244301) (lf 8855419025868775440412)) (node (node (lf 846773498580074636) (lf 630578719320277000) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5973286937) (lf 90167872897060) (lf 5973286937) (lf 5973286937)) (lf 3342663) (lf 7600896320263237877800))))))
set_option maxRecDepth 524288 in
private def p19717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac424a83ef080a103420486bf0d8a041c35e8273001e03ac26f83dd014210cc360834f08551f4600a8005000600042a685570ab2156c36486c70d8a0acc26d82730486177c2b985eb06020b5416d8159022e16843e7c6610b211f2e2a685570ab2156c36486c70d8a0b7c1598273094b136c4be418f8066005400b81a10192031c01b8035007205e40e4820b021a02940d1818f03220bc4238871f094a1b2c05586d68e3f1bac055871e8f6713ec27f873c84830a9c1348233060225ec12047a38cda177a37cc6f901561cda3a6c6e701561c22105c10d014a069c6a283ef08fe1214246840b081e104420381910f2a1f443e787d50e9a154c07d87b309be09cc10583dd087610f43e587d705960c7c0ba82cd01361e8c157897d84860c044bdc5df0cda17aa1eec553078e187c2b9862d0cae11f41ee8506841708ac11487a31a960abc12185df0ae617ac10583008dd3004c54c45a38ca2168a173c97d12f60c7a15dc4ab0d850726009801703920aec54c42c384560b0c15ec1bd03f10aee0e48179021a00e401a8037018e068405280170026005401982bb0dd202fc0b0800f013e02740d080a505ce0af469e86ab0d6e0c1c18181611ab635861d3810b1abb10241a14d3d9a8a34f4078840f05621eca6a6c1a71a8a123418f42bd9a9a0af26adc1bd03f534f66a280f101e6103c20887b30f9e1f54139843f09be05bc12185ad0cb61782173c0a503460b9c0c746e984ce0c141868d5f053a35641558d3d0d560a0c13e86b10dd21aca173c2e7029235826a9c1bd0586092a15dc16102f2043401a8037018e06840528013002a0aec182830d1abe0a746ac8d3d0d560a0c0814d3d8556099c142828904fe1e3c3c886e984660b3c69e824085771ba40b08179021a00e401a8037017e029400b80150066354c051809d00da0aec1818d5b020a040c12583cd17b22fb45f78295082e0b9c35a856905ca02ac6a54d5b86120c1c0868d4508fe103c0c881dd0f290aee0b08d5f1aba357c0b08d450816103c0848d630292355415d87bc9aa702946a98303060e07ea6a9cd5f1aa6040c35582c3045607ea6a9c1a71a8a1234205840f02121e546a1c2c304560c7a15ecd5f1aaa0af46ad46e98392058401c8035002e00cc6a18d5302c202fc04e806d014605846a686e89ac703fc6a28407077211fc242840f08561f4a6b0c309014a0644178847f08d211c46a286f501561cc26afc1a3031d1ba60868d47048e05e40528d5505ce04346a386e91abb041435b844b074e0dba374c0ff1a8a101c1dc847f090a103c21587d10f9e1f4c1d78c1a85cf0c24052819105ce0bc423f84711a8a1c6405586e89aab0a746aa818f1ab71ad40a187bc9ab31e4c14486b49aaf16c418085790be135560d181a70d69354e1228103051207126a1c1610066029401b8035007204340bc81f71a86072400b8d4c9aa330fc24b8c429a9b0a546094d439a8635341828315048a063c08182890f25350e14e8d43060a351c0de879502861aaa6a7c2e3053935366a381bd0da2050c3fe4d478206351c0844d4b8f56050c3574d498c7a17226a3c40b1a8933f61a48cfd03cd050e0d3840f028535160d381429a87068c173818e9a4b34942db4d418c0a185a69fc6290ccd2a8605a89b18c4617ea331c0b50b72188e32885848c2717e42b086030691151e2a785468b5f19b42d54569800a000c0af85a50ad2181c1a645938c2e11e6328866287c3190c33c861284b733f443241c9839200dc10380030002094e2b281e4839300dc01a8179040e072412d825304aa031c0d08013002a07ac15a83e102de16ac2d785730aee17ac2e8830103e6125c00a84788acb33fc2e2447992f226c4239c249038d0f860bc80350002001401b82070392095412f825304b6164c08c82b50026068406381eb02c202fc00b8003087211040e585b70b7215842b286030c2a161443280b507c20dfc69f8aa087c310e423c83010bd215f4311843f08ee11cc00283b307c134fe04e806d1875164e10380370002164c2b485bb039534f62ef85e10ae615d42f585ad060211e40b741c9800a00040e481171a7716ec69cc63d0b2534ae69583348bfb18a42fe4d37869a33f40f445cd80c2081c0f445718ae2173269ac5cb0adb00342b5c56d0ad534ce1a68cfd19d533c667883349a6315c42df4d2f8b7e0ce4696c5710bfd160e33085829a1f343c0e74d2b8bfa18a42de4d29876a0ce4693c5f91a4b198430a46058ca21812691c2570475348612b83d71a29347e11c8d130765186e314861a9a3b18f430c4d1b8062073268cc20903c9345e07480108a4715642ab85229a2b0ed411d8d138c3618a42ed452399de148a4e6c9eb06f22732688c1cd1a1f16dc2b085d50475343666f85d49a1709544a6423f847e08e2684c55b0ab20f342774d078c7a1762682c34b1a0700343028d018ca2158a67fccdf03952196034834a903315742ac8865103133f62e58cfb8c52182267cc067069933de1bc8cf5869a33ce19c8cf199ce180a05dc06b019e02ea432c55d0ab212ec25f88649033206425b881699df0c2c188829c99db01ac0084ceb80ca07a2674c5cb03d1339e33085f88b8f19442e34ce58412336c671c1cf19c3171466fc6610b6d33761bc8338929308244a44cdb80ca08240f44cd981ca0ed266bc031039d) (ReplayFast.packedGroup 6 0x114207bc10d034202fc05282f508da0b3417782e91a8a122c23f8b7d01ee115454140f79a8a101c208840f0816122c242851f1506256c04f836f069e05cc07b81c88a3f2a0c238c1bd013911b66a2840b091a122c23f81a7089e04246a18a83013a1156036838885eb04346a2840f017e114417982f488a3114405580a90f5511463e680a710950bd60868d450816113c08482f5086308a4218444f801e03c41e0822b1a9a2df40fb8a8285eb04346a28407081e102c1dc82f4886335341238b7c878302740e38a7c85eb2e8c5cf8b8b07b2081c427425d8a8a09462f48300832309740d1810d006a00dc05283c105e2064436580ab04a21b5a0c8c1a3021a0294128819085db19dc2be8643099d06461e082f505e20bb412e80a1007200d400b874d0e3e1be40c8846d095a0f163d98baa8323068c08680a503210946238819082cf1a9c39487170e0a153c15581670b5216ac2be85730bc617ac180826f04a21c9414d850f0a2e144c391872709d6111c29c42e785ce1ca21e0c10d014a357a1b4c54f0aa61d0a1b3c29704750bf62bd863685cf153c38286fd031e1c5a12ec10d014a00cc12e83051abd0b7e28485750cb10aee0b4847d0b5619b4316425d834604346a2847f032103de12e843301ee21cc120888684bb21d412088888393230443888850aa609020b9c8a30aa6227444f88a102b310cc07b41199aae059a07bc455078102860d080c9018e00dc01a817903920284052810d060a357c0b986ab05161b1400080050006005414186b104fa1acc2a9818f02b216842b0859102320fcc3518317061a099c07b817109aa137c26d86bd0d8e113429e418f859e090207bc1a10192031c01b803502f2072405080a5021a0c146af81730d560a2c36282830d621a8c18a830d04ce005c002800300020abc15982a70d5a1b1c0ac82f708a2168435c81750ac2023c2c8811907e603dc35e84df08760f7207bc0f7002105ce1868267002e0054002800300020a14144827f051a1d1c3c8878f0f3a03f43cc84df07f205c415782a70f16056417b85a10f2e158421d859107ba04620b8c5530486177c2b985eb0cae0c0412e850681430b7c0b8830302f200d401980150026005c0d080c9018e00dc01c81c90416063c35181a50d6e1aac08086bd05ce1ab41b386b902e60adc05086c708a205d20b9c3690575028605f8367006600540098017006a00e40d080c9018e00dc0bc81c90416063c35186ab02e20b7c17380a100da05cc08086bd0d7210ec356810d000a000c00082fd05520adc35a81590d8e0ba417285a10d92352c2b080ab0b221aec08c845d07821b04233851f085d0d9e0bc80350066005400b81a10192031c01b80390392082c0c786a302e20c0c16f80f5034a1742173c0f5037a0b9c54642f7834a113c04d817485bf00cc00a8013002e068406480c7006e00d401c81790392082c0c786b7021a05c435882311a9602ac35d830b06061a8c0d286ab017e0bdc35682af09561b0c16f845302ea113422786bd06d21ae217bc171060605e401a8033002a004c00b81a10192031c01b80390392082c0c786a3034a173c35e82f702ea10c4224844f08a21b0435c86c70c1a154427286330a2a14cc33786710aea15dc310860f078a105c1b342f782f200d40c78033002a005c0d080c9018e00dc01c81c90416173c35e86b7021a05c41188d4b01561aec1d2830b0d4606940028003000205cc04d86b908761834319828f0c961b2417b854f049a045c2c885610b42056c22b83c10d7e1014235849487830fc41d7847d0782187e316866d0c3d192e1d2830b059a0bbc23786b3092a090420685530d8918ce16680050006000435a815905c60ba42d086b30d921584134854f0b220c0408c85f107e21174308c5790c6611f2118c2e504621ad2306c43b02e20b340c78033002a004c00b81a10192031c01b8035007205e40e4820b021a0014001800105fa0a9c35a815905c60ba417285a10d661b246a585610156164408c83f108ba13fc23e862b0c5a15f42b986770c1a15141b3841b0ad1173e0b8830302f200d40198015002e068406480c7006e00e40e4820b031e1a8c0d2844d01ee05d4173c08f002108c616682eb05e61acc36481f38a9e09020b8c179006a00cc00a8013002e068406480c7006e00e40e4820b031e1a8c0b882c5034a1aac05280f502021af417386ad03e60c7c11886c30b9e0da435c85d1889e17440ba4369887612ec1b445d1812200422e7c033006a00e408680370d561a8c1628015002e0b9c35682a91aa907ce2ac855b0aba1b1c36286c3087a0adc26c83f909720f1c0f986210cb6173a173c2c5045606f4173417182f200d401980150026005c0d080c9018e00dc01c81c90416063c35185d1058e05c40e38a8c8ba70fbc202840d08121afc36286bd04e6137c21e83dc86d307cc1b485d30c6a18422e8c1a1018e00d40bc81c9006600540098017019200dc01c820b031e1ac43e886a3034a1adc355810d017e0c7c115823104521ab43618d4b055e155405586bb05be114c0ba8431089a113c22886bd0d721b1c27284bf03e614dc2e8864b0ce1114e0d281730fa90b7e2aa82af000a000c000845308de11ac36486bf05be130c3eb81170b2215842d081df02b11f5e13484ff0602151c2f4c5e90cf319e433b47d5874a)) (q (ReplayFast.packedGroup 6 0xbcc17582be81eb029c08681a102ce1bcc37b86f10aa6056407a86f484d302a40c18181021a068405282a504d215342ac855b02020b2c22987330e6a1cb4118c3f904610b2e245855b0aae0b2c386873f0f6625ca165c55b0aae0afe08a87150e2213e45d5426984520b140d2810d063e0bcc17282eb095a0da415f84530e6e1c64384873309f609bc080872d07f209a4398844908ca12541d3872b087611f416f862e857f0b140d28229063e0bcc17282eb095a0da415f83a503e60404165870d0e7a1cfc38d87390e760fe43d982688597045438581590e1d0a96086846702cd08c626c843d039311f430f83c682e70684052817309161acc1188405081a1afc0e486c48463122c35982a50d76114c35f84ad0d8a13f44b982310d7d0a9624586b3054a15342ab855b0aba1b2436286c308c20b6c27d84c105da151a152c48b0d6608a416281a5063e0b3417982e50d921ad423082cb095a1b1427d81010d7a0fe415282690d82112417142698a9e10cc28b847d04d21512165c2c5034a08a418f82f30d92122c35986bf09fe2eaa152c4610a9e0e9c1d486b90d8610ec260847d0a8e09a633c862a82e706840b3846708fe1214202840d08121afc36286bd0aa6056436080f581ea00441aa817284631b142a983a503e61b040ac81010d7907ce0d2830683af00cc00a80170192031c01b80350072064407b81190142068405282310302060c054845103e60fbc2468405081a102425282bf091608a40d281d70e1a1cf439c82690aa6137c0c781710e360a9422a41d7822a1c44385855304e6137c0ac83dd0e1e10ec0eb8706857f1cbc245843083e708a4086851f03e60e94256845309160694165870d0e7a154c0c7871b057e0b9418f85570e7e13ec4b942cb822a1c4416585390aae1c5427c89728a73069418f82f305ca1c5438184f904161c3c183c449060d0b2e1398553054a0b2c18087130bd6136c2b9825d8bbe090a0f9c229034a122c384826903e612b43998553031e1c6415f831f0ab2097439a41f385e60b9439b81f30e31147e08686ff08a6129638081150df6122e175830488a711ac1f64451814e04340d081670dca0e9423383ef090a101420684090de61bdc378855304e6137c0ac83dd0dea10ec376834f06e2026c0e38b7c84bb0acc252420b84e6154c10542318066005400b80c9018e00dc01a8039032203dc08c81a1014a1ac412e8231060b08a4108425d821a068405f81671a961ac43e581a5095a1b14139846707de11fc24284050812174c35f86bd0d8e137c165817507ba114c120c43b05ee1ae2105c2a70a2e09720e4c4fd1755046608681a11a8a050c07d80fd01de0fbc23f84850822101c08c80a70302082c114824106260c140e4826904e6222a189c2eb04c1072618283130392154c46181151115090615f82e51a99072612081c9054e222c26f897c862721f408a889e860b21ac08a887284170684228884d109e20d442984df04e6154c1ee815908762144424834f02e70ee4215411982c2082a07bc0f706260c140c880a1006a00dc06380a5002605cc08c86ab014e084436544718aa6155437084a70dbd046613380a5050a09fc146811908170c4c182821085af0c34182829c8233068408c80a703021fb43ac840b0fe104663a3878f0f3a1e443c682b10aa60b5c08c440b8562154c08c42bb815602a4357417381ee028400b801503b22df207bc1910142043401c8035006e03240d08013006603dc0b986d30f2a1d746a2818307de102c2088803100e10fc2a982ba82e703dc0c880a1021a00d401b80bf002e004c00a803302861aac05380a90d9605cc36b445585ca0c7a0b9c10d02861aac541810d028605cc1d282eb0d9e045436d8405068505ce22a800f02e6027222ac10d02861152236c40908cf0e941a14173844e05ca1e0c5f9066d0c1e233849482cf059c22742e388ca12520ebc467074a0d3c1c44167815602a46a540f781ee06440508039006a031c0d080bf002e004c00a8167001e075c35b80a70dd60b8c28f8b7c85c7003c1e082e305cf0bcc17282eb05cd0b8e114817283af0b8c0eb8167001e028405f801700262a0c18383031ab60272227c6bb014e1bba17ac5eb06010b8e050801700262a0c07b8167017e003c0198d61013d075e0b3800f01ee06440508035017e004c00a81d7089e0b8c04e8a7d120a043417a444f92a211c448341d7802a004c00b80a1017e059c00783c1045605ce4ae8b7d150625640b9416781ee06440508039006a031c0d08013002a075c16683030616113c35b80a70dd60bcc17282eb02ce0b9a22ac3a51aba0412227c0f7089e028400b8013002a00cc5418105081202fc5be81bd01460e9c1a1444f81ee040a218c1150e11075e07b80a1002e00540eb810285eb091c18f8a81045229fc130825505df1acc05386e683af25745be8959048e075c18f42e3837a253c6a1417383ee0c7a07bc1910142043401c80c70192005c00980150066351423f84850916102c2078411080e03dc17780a502e6003c541806d172e0ee45d18389086105ce5be810d034202fc28f8d4701d62e5c5418ba3013e0dbc218834f05ea0b8c0b982970a522eb2218c45105d60bd65cf83d91756096444342ef806604340c880a10072005c00980151a8a103c20580bf014a113c23681090862) (ReplayFast.packedGroup 6 0x7cc2468481062e0c2c1f38263013604c413481dd030904c609f80e9026109f60ed81c483bb15742ad855704f9050e2468491068615742ad8559095e050c0ee427b827609762ae85590aae097413d88e6830b26ac4f283170616061207dc55b0ab203f407d84f684fb09f425b88e5050713f446e427d8ab615642ab88e909fa237a080c55b0ab213c408084ee84f712ec419425d8aba155c12e4269936e342c4cf425d896e12fc41841dd86360c5c0ee41f38aba155c467855911a612c40f98231930a12844e04191863607cc2ab855911a61574467831103fe20ac25c8190843f153432b850a8417124418e831b009203620f9c5570ab623442ac88d309ae082c0f989b28417155c105824910ed082e2ad855711a21564469823d09b6082c27889e2830b06144cb420b8aae1564469855d0962233a0f9c317061626744f7818584c6095c04d417d8b5619b42cc416d8aee192209dc31b062207ea07bc16103d612e403b80a31229026e2ab855d112e04ec446839d0ab622642ac889b02fa206c25c854d043e134432485770c6217bc32385750b3603dc4f184db10da05b438a8279033e026c1fe8101027206143b7417d8aae156c44c813b0ab2226c18d831102fa136c43681fb0aba156c0de84ae82fb155c0b6871501ee157444b85591136124424389e3096e223c0f9817d06e907ce2ab816d0e2a04ec4468033008207cc34d416d8136155c2ad8899027622341fe85591136153418d83110462082c07f80fd10da1dbc15982730a1605b432b81ff0ae606ac12e420b8136155c2ad88990ab2082c44d423181ee026c2ab855d112e156c44c85591136206c25c89e30417136c07f886c81ef026c2ab855d112e156c09d888d073a156444d854d09aa13c407b881b043e12e415b84d10c8a15cc3358537088604043b740f78ab615642ae813b09e212bc26a809b0aae0c6c18b831101ee06f401981ff041605f603985570aba225c2ad8899027622341fe839d0a9a09e428586590aea05b40cf858b0ede025434d8225019905b603985570aba225c2ad8899027622341fe855911361534118816d096e1a6c04c888e813715642ab889b0ab6226444984d90aba225c09d888d0922121c18b8269111e0dd4039827b13c612e440d809901361a6c3b7817d04ee09cc3fd8d5310d909ee2ad855909dd09a625b8321138104ee09d8033091a12441a1426780da004207cc0f9002105b62ac855711360ae4221855d112e0e8411281a10ab622642a6831d02d905f62ac855711360ae4221855d112e0e8411281a10ab622642a6831d09b20fe40b6c50b0cae19642b985750b56162c317816d019611f40be80a501ea1eea0c2c10d0ab2155c44d854d09020c741858443057211f4180818503261eea09dc5570aba225c2ac889b0922121c09d84b9096e206c447837500e6026404d869b0ede068411284430572099c2c485730b5605ba133c07301321a6c0d082668277155c2ad88990aba225c2ac889b0a9a23e413d827d0c8e15d432c82690276224c26c827f87f2142a09dc5570ab6226447c82690aba225c13d827d0c8e15d42e089c10276100438a804b0ff612840ea426984ee09e43fd804b0e2904ee47c85570aba225c13d827d0c8e15d432c859b11d6156c44c855911361534285850909b609a4436813b041509f62ab855d112e15342488487090213441cc83950742223c448869b06ea033c1c6427b844608943fd80490d3509a60868557091a12044e583ed07be2252133c3a10199090611283a109a108c615c84430a1614dc32b82298cda19aa105c0ff0e2907ce248831d0636026406c41d78c5217da0dfc57b0b3d06560a4851512ed064648a81ed1309063e4ef8209132d060e4e8837913d906060738d1482e70ed40b8c00d0c3218f42b341678b7e34b419b4159882a0eca0a1c24909e10466224817481ef08ac0de81dc81eb0c2c2408194814300e401a8037018e03240d08017002a00cc050819101ee03d4133811902ce1aac3698181030602a436b8471074a05c436c846707de1214202840d0db61b8408a81590d9e1b7413d86cd09be0f7421d86d5069e0dc404d814282e30e9418b81a5089a102424a81f308de11ac36e86e30db60454367828104f61b8436684f904161b441868d4e82cf0294205827d02320aec177844f02ce029c08a86eb0de61014233416782320aec227827d05de0a2c141830d04ce068435b86b10d8a059c35e83f909be05c415786ad08ce101435f824107b9059e15d846d089d04660d08285051209fc14681190152059c3f987f7100e154c0c782d70ff9059e146827f05120a14207846710121fd43fc8553031e0b5c3ff4119851a09fc14482850f1e1e443ce8553031e0b5c6ac40f5832200e401a8037006603d408c86ab014e02a436586d70da6043423384050db6045418986ce828706fc5be4119821a35140a184070f2a201405381150fde0c4c3fb40f581ee06440508039006a00dc06380c90342029400b80150066046407a86b7014e060c375816702e615342ac855b0e4e1c9408082310e4105ce1628229034a0c7c1758705172e09545c5416785ce0c1207ac033002a005c06480c7006e00d401c819101ee04640d280a1021a075c162817304d211fc242848d080a103420480f504520c7c17982eb02ce1c341e2873e82cf))) (q (q (ReplayFast.packedGroup 6 0x3cc2ad88e5080203ea063c96306c2241a062c0f3018615642ab855d11ce0ae4221819d01de156c472854d0922121c18d8311023e03fc43c816b0b5a16c42ba85790bc219cc0628537035607fc06340f38186012c08680ef0aba155c248848709020c7418581930fd2051c470842b01e61d0408f8d09123627144eb837106be07ca064c0c3009604342ac85570aba239c15c84430ab623942a6848709020c7418584d907f203f40c987e9028e2384217842b0a1e0eb4299866f0aea032207ec5570ab6157447283f90ab2239c26c80c30572110c0ce80ef0a9a1244243816b0b5a16c42ba85790c4219cc1e3853706e207cc0a18365123503ee0ce8279027a05f40b540c3868a15742ab80c311c2155c2ae830b0902012c086831d03261fa422c81470ab2239c15c8443033a0c440b585a90afa189420f850f0a2a03ea061c5570aba03bc2488487018603f43a0811f12e20dd40a140fd8aae157418584810096043418e81930fd2043c04d831706160992064c6210785030e2ab855d06161204025810d063a064c3f4831102f6051445e80c911b2030c28782a28193155c2ae830b0902012c086831d03261fa4079874102f2047c064806f06a6050c49c40c981920042079c5570aba0c2c240804b021a0c740c987e9091a044446e83b707d503262ab855d06161204025810d063a064c3f48145117a05ec24683110542143c21480c311b203cc3a0811107d62372061c5590aae157447382b908860674077855b11ca1534248831d063613641fc85330cd619bc33985730aea15e42cc862d0c4216c423e83c7050a0d8c0c8834f11aa0e5c1c9869f118a036410580470066202c3a082770279012e0778491090e0dd40f980c9009615cc2d580c2819303bc2ae855706360c4404181fd1061031e1b9825d03e5031626d82730485030e2ab855d0ab2239c15c8443033a05ba025c5570aba06742ad88e50b32012c3a0840104f204e2025c04b062e047c4a5830b04ca026c684824a809703bc2ab855b0aba124418e831b00961a7c06c8045008e12ba025c5570ab61574472804b11ba0fcc31685b30ab2239c221819d01de153406182f904de026c092813f0fd2117c23e818b0192031447840c38cae155c2ae855b11ca012c46e83f3018617ac2ac88e7057206742a6831106160c0408f850709fa026c09287e905a603f2061c2ff0aae156c2ae88e50a9a047c285404b8aae157402588790cae156c472854d0252026c137811f01fe09fc46c404b8bd616cc2cc85590aae157447382b9033a03bc2ad88e50a9a124418e831b09b609cc1598741043e11d41f983f907fa237446c88c501e6030c09381290fd2026c16c83010316029406a869f0096031a061c0ef1296050c1578010809715742ab848d062e0bec11080c31016062c02587e9024e3512063c5570aba156c472821f07fa23141f988dd08ea1664159874104e617ac2d9855911ce0ae40ce80ef0a9a240c09381290fd2026c16c830103160884063880b009623c210fc5570aba156c47282730ab2239c26d821e856709cc0ce840102710a0e0cf8443050907760cf81dc8497155c2ad855d11ca1234240894d07d60a0a0c3c65b0b35048e2f6830082430c7403580f481f70a8445e40ef81de345c2ae8557063a0c6c185806b030e084407a88670fd2029c34f808d011607cc12e8121132d03be2ab855d01de1d0407d855d0aae120418e83170616064c0914219862e0c4412541878ab2155c2ae88e7090e1204188830b00d601b429182a3085e24ec45e851511c1048e3f4810f04c2026a090c55d0aae0c6c18580a5040e0ada07dc0fb06160c6c10940fb927e155c2ae894910cd03c60cf813d019a166c32d858a81df03c4077855d0aae1244243801100d601b407d8787023e061c1b78142823f15642ab855d11ce156c47284d909b6236407f887881df15742ab855b11ca047c077812302421fa43c388dd013613f44b9814519de22f20c3c5570aba0c7407a87e906220c2c4b8814501fb0a7445e40f186360c5c188830b01e2353207dc5590aae1574473855b01f62392078c07301fa004418e85590aae1574473855b11ca15342438481061603ac07980f101de064c46c887909ee1e1c3f4843d09b20acc476828512e216c40a3857911c219cc216850f0a6503f618e85590aae1574473855b11ca1204185806b032e1fa40c3878701f703f407d8091011e23640f9883109b212fc4f14187833601cc2ac85570aba239c2ad88e50a9a0c4422182b9050a16ac2b985eb043220c40c3880b04ee086c18082d905a6026c6a788bc830f155c2ad855d11ca012c02288c50d3e08740c342198ab2155c2ae88e70886066c03982850b5615cc2c4806b00660c6c185808b01261a7c0f9839b019a086415bc21110cd061e2ae85570ab2239c221839f0a9a0ff40ce862d08fa117c46e85eb0b120ae42468317019a032c0198041030e1d041808d4504de04a404d42af8aba155c2488487063a0c6c188837106a601bc1a888e101aa05d407a88d50d3e1e1c3f480a9028e2492152c07306e90a2e31a859c851301bc0084285857205ba13dc0eb077109a62bd8626846315642ab89e30ab623a426e88da83bb04f40be816e8287050c2ac855b09ee092411885590286156c27b824904f607ca0c2c5bb1a0e08da0a1c143079a) (ReplayFast.packedGroup 6 0x130434c80a90f6103ee40b84c11025031e2438311063a05d40b7891702762074048c76100f21a42025c08f06220c2c151831b0186029410a812912c6031c4ea89db00e2274c106804b05322064048883a811f030c052831b0622023c0ef80c6811f082c188830b05460c7406180a501ea0c6c10a8559090e023c0368175042e036407d80c902d2217442b8125107903ee2ac89ed02de03ea064c0d90aba03242608860842f05ac061408f86220c2c151831b0186029410a812913aa01c4047804a8417121c240831b062210bc0efc06d03f907764208767108a03dc34a4167863a029407a8167040e204440a879f101e20640a9896a82cf15644d1816712a906560ef851310b905ae1068207133104a606181290a460c6c052830b042a0d14243848106220a8c217816b032a20f4454820d02f906561a28487090210bc18e80a501ea0df40be87c1015e20fa0b5c345090e1204217831d014a03d42ac855702de08341be816910be217442b81258a260492061c16b00de12440618481070d05ae06181290ab2155c18e8491090e0c6c188830b126201b41a8835501aa23fc0ba89250a4207f449a893b054603140f881678532065c2888822825312442408345070d03f61b081f10321031e24884810715030e06380c30a4601bc4ea848706220c74035817506360c2c15182130097258c4ed8299090e120421785590096265410480fb907e1444422404b8aae012c06c84c5115d030e063855d0ab2155c18e8491090e0c6c188830b042a24dc498806d01aa23fc0ba80fb126a07c406180fd0a420d4c0628129105103f6492855706220c2c49d82a30532203c41284c7103d030e2ae85570186206426384c3105903ee188806d01f5031e07e816b0a46031a09dc91703e2277a063c48706220c74035817509220d141b9848106360c2c151842f018e06540be813b0426032209dc55909220d14243837303e6059c09d419583e6157446688a5118e13040b740c7868a121c240842f06220c740ba855d0aae06540638299083622a445a8773117620842608083122d031e063896a832f2084289882e832b247c1b089e882d7148c0b540fd8a4603f4035816b924a0d14243848106220c2c151842f127605ac14c841b1151064612d81e6831f0d142438481085e21941a4817d019303240c5c4c7098a012a064c55d01b21304420876b0a2e03220bec96d083627b20b7c96d053227b20b5c93706f224ba09dc91f0922121c1b989e906c204ea0b4c55d0aae1f6c3ec84c30f59059e28888ca828703941d9413b83e615742ac88c90253130441384b91195049e06e8179004e048605a800d1a02161207cc19d04ea04f2079c22d01a9035e265834919f618fa055cce103c5029e2aa84ce8133156414384eb0a19025e15c8534812b062420e82690b69023607583cd07750116046804500d615642ab831d09020c2c0b5408d890e12441ba85590aae0c74243831b0622234c0fe883301e6020c0ba87888113059c0e640458aae1564248831b063a011406b80aa809301b404f4047867e163c2fa8600808b155c2ac80ab008a029c01980f90ab2155c2ad88e9063a124418d80d50092011c039880d0e8a09dc0cf8401011a022446d8097106602543c48127027a0ac42ce887b0c6a08642e181ab03a9025e2ab855911a603e402584bb046102262ab8559011a234c2ad88e9080201cc07c848d090e0f4407580110112022c3c4883308820482046c5590aae156c474840100e603e42468487011a026404b801110661e2415a812711b603ac1e84127887e0772090c2b503b9029e02585590aae088c112880d00921a82022c5570ab2029c3a2855b0aba12bc02280ab8d421244240831b061602aa053c0a7026e013c0938d16814f029c090804f024e0042090c5590aae1204185831d032e04843f5412789220c6c18e80d50ab2155c185808d0116234c108825d031e21a2053c5590aae1204185831d032e1fac2ae855b095e076c02286a1014e249c2ac8557027620cc0f78934814f15642ab831b0616029c1088868824303ac09440ab871a085c2ac855711ae012c43484c50ab2155c46b8869015624da080c6350b19032e11283a1019503e668485590aae050c09380730ab6121c24080f9020201b4090808d0f1210ac3f586a102d2238a0b5c01101d603a40c981290fd503e627880f909dd05a602583a1044a06842ac85570a9a12442408439028e05a44b185b10b5618d4336864d0b12133c065837d014a0e2c46b41298ab2155c2ad88e9091a120418b830b07d6099446f809b09fa04544a640f381e607ca093c491090e0dd207fc0ff0f0a1dec0a9875681ff03fc3e481471175047e08f8299052a26e2092c15312ed047e4bb829712ad03160f9825d018903fe0a481450fcd03f618880fb863607f206cc55701b21db2077c29903cd03662ac855710d2218c0ca8846819305244bb40c58aae0c6c188891503fa030e061868501061a4a061c07900f61d92025c31101de121c18e85570aba012c0ba8786809703bc2ac85570aba239c2ad88e509220c7418d831706220c2c025810d018a03646a6869f0e82030c0f9807911e200fc40581431236136c43c80c901e7097448a40c986360c4415e40c3892203bc061848706e503162ab855d0066032446c80c50e82156447384430572)) (q (ReplayFast.packedGroup 6 0x322a0ecc1d9048a071216fc0e305bd0e361a484bb09950e2e14a8202870f005c51140d780d2035c25984bd099607942b88640860b341c0b742c18a521484160825a85030a0411842e583ce077e0ef823885c7126c18282e50932125c034838717ea2f6412b808d082621945be84bd01c60b8a1c3c6071a0e2f641c08b7c85cb126424d82e48703038c14a8d22812b116404a42e585ca2fba1b9c0eb07960eea1b8c41307a60ef21b4c421084a12521b2cc1b040e2bf21b1c49b16f90d761bc861319b90d560738b7a86a735041d94351892e2b82173c41705cd0d1e05685ca85d705c41d842e589360bac1a3849905c9035e03480d6868f0f5c24c8bea85d70c1424d8343041201a41ae8351097a12cc0f285c50b96032430d84cb068e0bac1da435186ba0f5c5f5434389322fca19fc02d02390c8612f802d039d035e1a480d70c1612d42b881e4863b08340f2431b8f9e047218bc25704050b961728b7c86270a545be4311840e00a40e7430b99c60792183c031066d0c1624d830189322f3217fc13f00a50bf600e801514650bee10381e485f307440e142f780560dec679834885e715b42ed8236838308f40e042ef805e0cda176ca15002e2ca2175c0e717b10b9e1a68d4105990b9620b82cd1a82219216bc0e700d20b5a171c295042d0b7e14a823903ce0b6611e81eb038d047e08f833681ef03dc13242cb80560b2a16bc417052a0d3411d82bd0c150b3620b8cd885970dec19c40958336025207cc3fb01f1025e2a88096858b154c28541a18a9e1512066c1a1019904f60cf813c8273067c09c42bf8aa214ca006c5e700190af62f385dc8577179c2cb42b78c52169a159c6290b290abe3148580850f19b42f242858c7a169213fc6510afd09de31b847c84df18b423e42698be20c02006c56f001909962af800c8313066c0c440f3835203ca065c1a1019509062aa82408233069408c41938346064a12ec55d09a5096e2ac853c8497155c2a542318ab61432116c5570a91088e2ac853a843f0c042f682198cb6170210bc23b03be079a10ac30108fa0bf42f9420b860217d42f94203847607a40efcd490bb1001e1eb841503be001c00481f3869a35041da41df87ae10540ef800b1a51077e1eb841519e907760738d20824f017c0934089806202220cac02b19e905f628e8d3f0c1105be2b3800c82d70304059411f99ce175207dc419076503d633181ce815b18a42c340a588323362022c52306220c2c14f804502d6120424880a5071a0c6c108855d0ab6155c08f883d1082210c42380fb008a05ac0be8029039e16dc33085c5015a27441bf89ec815b0c4418582a3063a029407a80ad02de0a641bf8960815b05ac18d830b014a08443d480ad03d1063e2b1800c831718f432941838c7a19920bec99106fe26620bac33902d3339c2e24167806234ac66b40c3818617ea09dc6510c750496681834c81b3073c063c00d0ad616f2062c0310189030e328863b099902a60f681e6813701a4699404b87b200bc09540458a460c6c185821306220a8c02283450096156c2ab848d09020c5c131811f0186036405480c7024a26644c5853f117e026c27e8259116624fc1f380ed002104ae19c8129801a17e4330855e81530c2c18b82630aba15642ab8847108a210441b8511107e0d3c41d84b701510496185831704c615742ac80c7041226b412b8883110212c44ef40d986160c5c1318557024a031c06c89990a7e062c45741258aba156c2ab883d108e210c420883701f713ec26089ea81b30c2c18b82630aba15340638209040626b412b809b110221fc2a08395099e0f841c040c393462744061803101b103de33083c081b325dc4f989b901c6095c68740d58a7e1332064c6610c71031e4f58209133d031669781ce8153265c4f28257135501160548487090210bc188830b054603144ed89d506360c2c109804513b103160638487090210bc188830b0546155c248831b070e03240628213139a20fc423853f02f90326188830b05460c6c0b78299042625cc022c53f0089031e4f4806906220c2c15180c703d2172c31486090aba15642488481070e060c45688ab096e0d22063c977090e1204217855b0aae1244246848106360c2c1c38183042627cc42d885f10ae13e427d815310aa20e43d6812b07d902a605489d504122652054c487090210bc188830b0546124405480c3018e03240c58387018903262ae855913be05f441088b5097222e2062c5590aae22a44578511115902a60348201090e1204217831106160a8c0f580c3018e079c2e586290c1203140c782f70151031603480c9069a05f420d80c4819315742ac8557068e22ec45a88b9098e12dc4ef40c782de0a64062c20912a9030e4f68209134502a62ac81f3114e1444452408f80d233f2025c523009501162ab804510c61454423404b8636030c052830b042a15742ac831d0922121c18882a3011e012c03680d502ea02a41a88355018a031c0b3820d023e0772054c48706220c740368175014a0c6c24880d506160a8c07a82150aba1564054835301ee083406480d901f61a5c3b4883d032a01dc48f40f7890e0c4418e817512da05bc09d87610f42051c41040a9890e0c4418e8175014a0c6c24880d506160a8c07a82150aba156406280c7041a03ec054885910ba1a5c07b87688153) (q (ReplayFast.packedGroup 6 0x1dcc0d4869d03461f040cb8199061e122418c826905ea048c080828b043a08a410c88a10442200401f80f91162061c12d8453094e110c04b81d5116a06ac1d084b9019a208403981fe84430264116816d028a0882116c1a30f820694170822e82db069404c877303461f04187848905620ae4437816d08a508860d3871d03521a740cc8269043a12b4450421d85160ffc286418789aa13a42298443057d05160d4869d0442089440084a9116902660cb81a90346066410e822d028a0aac346809908f611dc1fd83ff08021f743e987e3030e0a04168820b044208943cd84ab0fc10b460d18275095a1e6a140c48f062a068c33a823109aa13a426d41878346069416a822e8133068c1168145034a02643cd8187045f13f407f4187843a09d40d481a3028a1a3415581990a9e0b5425a4099834608b40a2821d032e14240c3826d04f209c43dc87e30f6a12a404c87e082db13ac12d4099834606940a284fd01fe06a434683a10556123c0cc8099050208bc3f2852509aa27c415f86710ce605b43088543063d061e11681450346061c16885050f5d119e25889e6830f08b40a281a903461a342498319030e089412e87e0830f08b40a285090352068c34682ab043a066409181870a1a1f4c23384ad0fc5136e15f87e488cf08b40a281a3043a06a434681990a120aac09181870a1a1f4c25587e1041619d432f830f0912119c12d84d50589119e11682ab028a065c0d181a5061e0c6411787e5012e0afc26d84b90f6a356c233450d808204f2284c1a30aaa154c3f084a90fc5042e27584e9021512d601f8221096a04f2116c1a5045a1e0c244830f044613f4294422d834606943a882d3043a0ab4284878104f21004116852b09fa1492116c1a50346065c241830913ce08b407f81a3034a1d44231855103521a0c0cc850b0efe08941d0820b042a197c29782c48a17124c18c825c8a1314ac10e84fd0a4a065c0d281a90d06141c47d8041007e1df4256875e8a0f06a40d38507095a0132283c1a9034e013a27ec4830612092a0cbc4830612143c116819689af06a40d18689044a1f0a23ac1a3034a1f140a3877688e3068c0d2847088df068c0d281a70d4a051c35a422f828a110c3f2421d834606940d386c1028a1aa20cbc489061e143c11181a90346069424980ff08ea13f434e846f09ae08741128197045e22d226bc1a50ee61224187850f044622e422182b903461f0423182e1034e1c740d4869d0a9e0664283820b0cbe142445a84d7116e129c450839f07fe085226bc489061e143c11188b9034e1c7420084d7058914260cc820b0c9e06a418f869c8a0f068c3e08463034e1c740d4869d0a9e066413a8279100222dc25488b5074212b405388a10c9a0ffc308446f89120c3c28782230346069407f847509fa124c18c825d116a130c237850586320c2410944758346069428b851308e913f60d181a50a2211c623887c689f7082406b42fb80c20bea27cc0e702e513de032800c89df00c4006444d889a07a207ec05b01f9100e305834c8747175c30b8239076608f41df810886d30e8c1b483bd08060eea26fc3b30b26146a26ec1a9034a027a26cc9410932251a269c49d09322782268c9c3092e26fa267c9af093a2692265c1a9034602e2263c4a10932260a25ec1a90346069425e809e898b0194260c959097f12644b444bd869e02e225dc49913b912d60c3812289670ae415f44af860a08ea22ac37701710eae19e845481e7013402983ab01e51296015837b02551016029804d080a0eac240431f844a0e8405340fb81ca03ea0fac1f503ee0c7a24ac3d90761111e22382228833106415f4491882a0ed2246c4290779122e1be834c890f18741d8446b823a0ce415d85fe8807100c2358480889710a41ac40c784aa037c06381cc888b01bc1ac4369888a112c1dd4045808a0da2240c04509290c7e022831e88fb00ac19a447988260ddc1ad447588a61f92238c1470ef1078e17c81e288df21144238511107d11b640e8763028a1e92047c1f1011d119e3a487a702921e82230c255005a343a22fc4790a3511561ef825f0111114e45c81450f05026e20d82990135114603080b2889f339c19a444d868e02d2220c06b03f910f612b80c4886333ec432442b80d234da212c0e71a3d0f060e883c0883f05e405a441d841e00a40e54419845209ba207c0690691103602d81e48817016c14b821688130b1c0fe4407804600b450c431782520cd2171c2e300d2126405f8c1b04122e8c61e80d781c60c5a05fc2e3093201a405f80d706f2305c5cf80e5062e30e2173c5050a0102fe171849900d2082460b83d706f20b9a042c0bf01090fce1bc834887df08241f6c37901ad0f160048ce2862f0a5418b439d805a0e721d4c0e707890e3609d86050b8e01a41be820d071a07921d2cd3503cd0b8e1d282e300d2126460f8ba7075200c463943eb84b2037c11d42f983d60be21f0c24903890f764898911063d0f2e4b38965063d0f1e69a81e4838307440e043c584ae08da1e1c489092606940d4836f013d08be117825c878308f40e243a984ae0e0407182950baa085c66f81eb05f207321d3c49918350e9624c8c40873b071427981d10a0a0734280839b831616ea173c2e717150e660f581c2872f00b40e6433f81c20f6c12f833e872b0f5c1834245892e) (ReplayFast.packedGroup 6 0x318a254c41719f1129e24c8b9a894b0f6c159861b067e05441da449580ca0a54234448787b609640b784f91a72341c08e815307d511ee24c8bd288f3128423bc49917050b7624c84a105b907860f0823a88eb03a45b94471893230b2237c49d181d11ae033805f16150d4e0bc815e83ff105c1a981fe88d300b412a84ae822708ec089815e88cf126424e8bbe83d308340f442f5805a095417a446380d20a5c25742f5852e0bd222bc49d1989114e104809a889b1274589434d80d20d32221c499093a2dc221fc6070c16341c2b881448543126459f41658612122418782a102c9089e24c822684531264114443d81d22dd2137c06104dd0c6e02f802702f20c6c0b7443987820ea21cec249073910de0748b44885b03a459b441983d608b21fac5cb07e9100e1ed820b07d50fee104856d0b7a172c1fd41c181b60702129c24904a611ca200c0fb0743185c1d0861c84a707140f581d104a50ffe10483fb83ca0be40e543f58bb605121f1c41b0695070603281c0878f097c0e643a382f215a21d0c5c7073f0af40a242e785ce13ca1b6c02d052a095467240d9805a095406c41c18ada0702137c02904dd0dae69a85cc86d303a459e423584aa0bca0e0c5db0b9616f406d8295045a08d40f581c103990d260f781e484df15b4137431f841a0f1a18dc28502bd0bde14a8cda85eb082468741ff80ce07fa117c06706f608bc20142b181d60ac20cac37b0329090607480eb16ad08161bb80bc819b090411d40b182f202d4058820501990bc61da82ef823a054c11d42e1852e07a2116c06504590ab607582ac85bf03ac60342dd81d22cc2168cc0701da2cc2160c0e9165904a6017812904390afe67883488573007400d8a90856b07c40f342b181d22d32156c0e9163d0aae10e8d27037d0a2e02b856c850706140e6428181d630f213cc02b15420cd205cc00f01720d6a13bc3df04b2042a093c37f041e049a13ac02f164909c6017837f041a05e4091426f8b960bea136c623016909a6015803115cd0976015805f0ad9096e5d68295188d090618d85d48463033c026422f8056017c006422d852a079a0ccc5ff0c3a0662044c257011108a60748b20844f03a459f422581d22d3a111c3d7066d0886012833d0669051e30a81810f9e053c08e40bb882e019c0a340b9801e033c05d8469017102ee00780ba83270f6401783388177033c05d80b905e2064a10ec3d905dd02760d281a9013908660b0815c842b0f640178d28842314b428d420b9a260ec20b6c36b02d9040e0d381a50205050e20b814283ff105c1a541bf81c212520ccccd908f20ce20cbc29919b506461f183b8830f0ce40bfc479076905ee214844b06d20d6a0b8c41700ce34120b6c36d09010596216803e82c701b4214844b06da0b020a4c0e1005e0f6427b8486828f05c41d9414580ca0b7a09ec0e7074504e603184a48247018422640c7805a031a085c02f08d5035e03280d68203019427d40ff80c60bda07cc00f097903c603481908197089c108409983b6070a01fc03f0981025e1eb843c807f120c184824b0196135404b81a5013200fc0a981a90346052433e850b0ea60e841128555034e1a8c0cb8199061e122407f852905aa088c3aa8437055a0afc33986750c22082c4d089cf07ea0ffc13a826d0111032e24183090496026401f8153034606940a48489061e096c3aa850b0ea6065c2928466812f02640d281a3020100fe0d481a309260c640658689007e0e8412e87c2807f0264237809708ea100413c80f903460694065874b087206a4344819909fa03fc22b8277037e042c28680f10f7a00fc255879282170264237809708ea10040cc81a3034a032c3a5843901f213f407f84570c22193432e827903521a243e182c5092e0902078c1bf0279029e12d8526812f03e40d180cb0132069407880a7012e040622b822e81f3068c0d2854f045d029e0d180cb034a026423783ff0f7a13f407f80f9094e135c0d187c301e206a43448319061212b43c9803f019a040432680a70986084c3d440f9834606a434481a50e96124c244807300f20dd43df40f1834606a434483a1073e1f0c25387bc812f02640d181a501961d2c21c81a90d1211bc0cc861104de09dc33985af037e025c3e184a9094e1e4c3de82750a19025e04c81a3034a032c3a5843908de065c1878493091203c426a825b08e2025c25b87bf054a0a0a078c1a3034a1d2c1878489034e12cc3e3810b04b5032e27e8489061e032c2948222819706a40d28099028e1a042858775074208940d184fd01fe153c065845908de065c0cc84710a4a10dc4f380f108ea09e420082150c2214c432e82c481e306a40d286810a0e23ec020803f0ee212b43ad40cb834a02640a382dd0a0a1d9a04cc09909260c6409181a701321c7407c88b7080209e40a281a50ee606a434e81a30f8206641878319044a0e8411680cb05620ad40b1886f104203c401f8d5b1001032e0b683a1044a0854134816502020a2c0658179027105b6112817f02f609a4145813881f3051404c81a70e3a06940d4869d03461f040cb848f062a05b407c827504e2200443784a909fa22d407f83a108c608c40d3871d034a1dcc0d187c10332135427684eb1162114c21f83fb0831051604c849306321554091c25d116903e604c822d02da05140d3871d034a))))) (q (q (q (ReplayFast.packedGroup 6 0x20c03d867c854700d42698473098d0a7e03784ca80f306a40d181a50f4a1d2403c868684c707c44df423f83f603744ac42118ada33a20b5c11103f60374482411383f600b4017898e80ff05fc1ee40758352069403f80750cfd01f60b5818e806f0e2401b8339061e0c2414f82a300fa044448c891d120a0a5c0fd80df007e044c67582010636176c11f83f5121101f60fd8389061e0ce4184829f007e13142098395138625644e4826300fa08444df439583f6037c262801b093a25bc14a846913350e2619c84ce806f03ac01b4339867200da099c13313490ce60d281a701d60f3408240498092243218dc41303f606a40d182b7046a23f403780b6822707ec01f84130b960adc11a828911f9024e036809280fb037c3338669056e15c415e815d03ce044c03e856c857f0a541384263852a0a5c4ba41fb807613620f2c03b12b224b418d8940837b038406e896482cb0f640c3413382fe26a204fc3b70b99024e0d481a5013a024c04f411180da1372081c30f061210a419b403b867e00ec07681a3034a069c1ca40d7840e035a051c0350145032e1bc82be808301040bf829512b1010614a89648077123c241831503460c240d383e704c604ca01bc48302c900d601d8035127a262406f8993131e00dc494837b067e254c209822f052a0e8a01dc39d001e0c540d18309034e098c0964035873a07ac2418493061200d44a28943006200dc06583891242081c1bd8040806b0e740078035020500de1ce830f0632110201ac3150612098401a803704be26d201bc035073a07ac1878319078211044954035873a07ec0de823d03d6095406f81a70352013402a81c1006a077c47a40358352069c01b868f006a1b3a01bc1a9034e00ec01b867a808301540d481a3034e079437786970f5a1714673847d06720cec0208111009e23ca1e0c2fb076f338418843a988260cfa151c483061e122418482a3085e00fa1cec30f06320f0c0fe4395825e0edc082431b81ba0c6a1b7c49309120dba1a5c90b1202241414a831a81df34d40774093812607ec1a5836981d600420e0c0df03810d2e1a58353891e069424481a70206041412483d0869705fc25d41fb861e0c640fd433f861e0c2419bc29d007d0ca60de84f4860b0a6414b8b7a85d70bac655841b175d0bae20b84151769056e20b815a851700a414542dd84561022164c06d1a2d077e14a81df04590b16072856c839708240e542c1852a172c2ed822d036f06dc11c42ab8702019418240f3827e03ca153c0e7002609ba141c1c7038608f40e8828281130f5c0444243893232fa11ac05f01ba0d4a06ac0c901a9017602e835f069505ae311816a845312645334225845205fc112800300360084133802d150a082424e8253150d08a611284bd044a00740f0422780da29f2094c0e10251089611280e1044e01540bf8010844f031c1e081c0830f17fc30e818683ff03940ff419580c60652112c4a1004211da10ec5550a9e1322105c4991611078624c8bfc83bb081c1014157852a05461038460829f08ac16481fc8293127424c8cac8043039c0a48151093a12642508021002e0774531402182a2039c0f0814f004228d20a8c4a1093a05440ed81c502ae0cc4124803301ce082c61441578492043407384b082a31284032803302a20cc407383a90439054625080e703c2053c5e74147852a1732066c02f07b2039c12a8225028e055c0a880cc844b095401783d901ce05bc27c840308d1053e1ed80e7005a129424385db07d6053c0ab87cf0c2a336210ecc2b17fe296c12a82950969078624a8c2a829f039c016833f029e121a010c02100ca121a0eecbfd09d2295a0e0c02d046905fe0bf81e1045105fe24c81e1044a087412183d703ba05fc1d082cc82ff07040bf81e106d107760f082dc8383087412180db0062095c0ee819f066207020eec21d0062090c0bf81e1044e105c14a81dc844f036c160806507020074182417f82fe0784113417f843a0a9c01883d701b60194260838102fe0ca42ea8ce707290a9e250821d03c210dc21680db087a09ce14a823284b300c41d88d27066d090e0f0849908e908760f0849901d22d8a0f0c1e105d6129a0f0c0db073a0f6424e82eb03c2128410e8b950bb6195412c83eb0a0208dc13982a704861e8c32b82c507fa0fe415541e1873a036c12a821d025216f42ed81e119ad0e7626182eb81b605241ce4129897a00bc1ec812905d5100e69c8153023905fe06d800f001a04ac30e817e828f00bc1ec814719b10e762508499093a100c1df83310966313c62683db17b6309c12f839c8807126462580db195e0ea614a84028417095414a840304762ffc52d85d703b6171c20c81c2833f0f5c0cf83b10c2a187466f82bd04160ea2275c499178113a60ed83e089b7095411b820b047508ce01882090155082e11e8233038a078e0e88d1a833f0f5c1058d22815702ac11e82390baa175c66f85c703c6072a055c1c5038e07440f580ab0395045e0cd819f022d135e2a785510a3108762fe861b043a0c9c0df44c389322ec2260c3d704160e020a4c149097b0cc419582aa829301940a48129864e04a225cc499186d12de24c8c32896b085c1ccc1db073112ce06d8495184d12c65b28495185112be24c8b62895b006c54740ef80ca03ba252c02d094a15b2255c499093a) (ReplayFast.packedGroup 6 0x95414b8d1088131284621438b84aa0e2a202c209198106760ce8b32871700c46978d1a8707128461d4311827e08c2181c20d04210ba61e0821085a7039c27184e709bd097e0f6827a84330e0c1c541e99a4634340e6418984ae102a053c30305d2029a07ac1ef04f5027e10c8108808b082412f4041808201141f283bc80c700a4031820702260c4404f80f5055216f41698cfb0ada0d342078459086a062404a85b301ce07a20f9c0e703e5100e24c8be087fb007400b8a1487f30fe45ac436386c62e921fcc49b16510fa624c8cd487cf2ea424b8ba487c7006c00b89f487bb126466943d18932115a1e5c49916210e6e24c8c5886431264631425b84b60a6414b8b9682a30a5c06f815084bf097c190839b0a050f1e1e380190026289a1e3ca8d002a27f21e1c06100ca2b321e0c06100ca2b3a1ddc06100ca2b221dbc01d002e28aa1d9caf3040e304a1d8c3d309190ea612b829503b90e8e015837f02ea06f21cec257052e027a0cac3d3032904761ec811c825b05dc096439580c2081c67f826485bf0df4106842a839f0b7c0e78bcd17e62fdc0808bd887170e1402041cf839e03ac5c041cf81b6003c5bf8b85170e2de41eb8031030e34c45bd82570412073a16fc17f05bd0e2624c8b3085bf126416f437580fe2fba1b7c29901a90d1e11f8347004f017c013841e86b32b2c0338aea86a7005450c434f803229b21a5c5c703790b8603482e0861f0d2c1878ae68697081c1068c1e8207016c08142ab81c60aaa06cc0df01b10d2606e849482e303940b840bb81ca02ea0adc06702b50d0e03383e285eb037c17a423781ce08da16dc02d078d06460758190821f0074087415d85b60572058c02d01610bbe07182ee867f037c26d419f81ce067a19cc06902490cde61f849b17b10c6e673802506360c1a18ec49b15fd0c6e66f87cf0236010c1cb431982fe304a05bc06501c60a5405b8cea85370a6c0f681ef14dd0c56071829504210c3e1048b008617082456843098686302a180cb5104ae2dda17dc25f18d10b6624d8b4e854b104c67b42a380ca039c01882c50581077603081dc853f01141de426194f629a41308a7483bf038c0ef429d89422d4a14dca6b03e22b7206ac1bd041a03542e2428f804a0cf41bc8316851b0a8459d42878492042213dc20705f600a42b24263804a004c2b6426180c21074670831c839b095c0e6423f80c20d22027c13f009d06762508b5a833701bc01a412d827e04b20adc19d0336056a11ac3d707610856002800304aa0e2a0ffc4091a8d0656209819482d70cbc19881fe820f09241e684f302d6041a109c005000607ee14b82e483f3127466741f580c6122a09ac17707a604d20f4c28705350796036803483c70b6405141bd80c207a20d4c37b08f906461e4819082d305a423e41a7841210320d2c1eb0781068e12681e2834310a41dd418181ca0164009816e82bb11740ae417b881e01a46814173879a09ea0b6c29718f105ae14684111a89057627f81a08267039c6838d1d030608e41d984e50a3504be1bc82090855044e034830a822303940b9410f802e006c4fb40f981f22f92082c295052e2f22081c1ed003234d420640f9893a2f62079c42306b102de2e582b702b9028e073823881430c045e9409d97722eec20a8bc68117128463e404d827e03cc045804c812700b40e78d3b02390246074813f025d020e250849b174901fe24c8c0680f700a4103812280f312645df4035806a05ea03bc03502d901d601a81f4809300d42024045806a0112020c035090100ee1048210806f0af40c34035807600d401b84930912024c1ba403f84be346a01bc3a9006e26f40d381a501d604141e684d0806f12242498035054a00dc01dc36f006900de4868037007e0a3c1d681fb0076123c24181a3034e26ec1f483d90e761f7c0878181134900de01b8041125a03e4676404180da02740f5800103f606a40d1830f0612010447b80a112b2269414e8179052a1a22020c1a9034e01344c681d1040e159417d4037806a0d3c03681fb01c202740f58037125a09bc4c6403780da132a01ac1a9034a010401a8049061e0c2401b8413066d00de0fd804112b200dc496817900760c540d18309134a01dc4c6826104aa01d43db4077808200dc4ac829503c900de0208035047e00dc0fd806f053e111422589bb06ee104c10a89bc806b00d40208077121a26940d481a3034a0c3c184807912b20a7414a809108d901e602082628097020c0ae40418082007400d8017009601dc48488ef006a026203bc1a9034a028a025c0370206010400d801d02222424020801b062a0c3c18c8309022201fc1a9404183f60c3c18c8309054601e4039804b00ae009c25f80dd02f2063c03b85a303f201ec14e803f082608d41a98041026501ee0818036809701e401b82a303f60c541878319061201ec491806f053e016c225895f06ee06f402583ca80f700dc15181fb00f601bc0818933004224aa03dc037054606a40d183190612112c03d8933042602da03dc1fb004201ec1ec89a680f70a8c1ac841300f201640fd80dd022605ca03cc037054601e4482816b03f60c5418783190612019403d88fd00de0a7c225890f06ee012c1ee407b82d600ec19f8413069501e604982a280ef01e40d481a3034a01ec3a780770d1501ee0d481a3034a)) (q (ReplayFast.packedGroup 6 0x1c6053804700e2074c23a4071947612645204047806e008406980d902c6006400e80e30066017c0aa837b00e203d45af817904aa042c1e983d507720f2414f838f036a0e5c2de85fd015a06a402380b082cf127c5ae40f586f603d40d84163814e034a093c26519be095c17981cc81eb038c0b340a781c6017c01480a681b3036400e80d301c6008407a40d981a600dc010807101c6017c10383a901b22da2069c0d3006e0084093801d18760dec03883b316920d1c61f412781a6054c01b802101a601c45a5812718a9054e1bd809180be00a404840d381a6007461c40d38042034c01b4091840e0504048821102a60492069c07109422d4c06e848280e3108468b819100e201041a080d3009d00de01b8163035b06e40dd81de82c7058c01b8199803a2bca0bacd2505b5059e0bc827682c7125401b4155803a11a209ec1610b8e04f207acc3b0752320a01bc03701ea1182088c39b187903d60aa803701ea0084235811100620dec0a0c2070282160c05a814b029a10aa0a0c5c50c0605042e6415581ea008401b811100620dec10383390122054c1744111806231441558cb8806f03d40aa8021006e019c01884170222126c58a4155804203d40aa8162826b093409a416381ca09742ed85cb006208fc1ca8c53045a0a540d6823882ab039420b822e81eb055407a846082ab008407a846b0052081c18a844a828305541a640f581ea0486250831c81eb039402f802903de029e14a836a80b31284636403789362c32010c02100b200dc0f24059804201640cd8037806e073a041c22700362df202cc059006e2df401b847680b30164041803701c60a0202cc083014e00c4071803700b215b42e582f7052a00c42b685cb006e173456f4083804210a401b8083039e0ef41e98a8b15a62f8c0ba81f117c1020e01b8bda804300dc0108374806f00dc04140cd81ce03845934021819a008421640cd893600842508ba4817309541ec80c4812301840148207024101b60308302804300dc03680e5012201bc07a8077019a00040b1816701720bb4010825507b2289c0cc831b05760af430a82f0817302e4676837702fe2ca40a083d904620e2a0b1c06f1a2e058a066c091006e059c0b180cd07122ca20b3c14700d9055e0f08bea81eb0a2c0b3806d00de024401b80f502ad0a2e0b380310122039401b8065052a0aac2b685cb181a079c0f88a9482cf00dc03681470122058e5f580211655051e0378d16825b0d4456e407b86fe0e8c09a807a81e70dfc107816704f20934096406d828e024401b816300da03d40798bf682c70244071803702c60a0612583a902ad092e56a801b14d5058e0488037028e0a540188059058a172c2e6829b0459055e5fb801b1529051e01b8beb014e03ce0bf82668077038c03282950075029e01b8beb006e12b401b809101c62a3c56b828b0b96051a02cc05900be29aa048c03717b200dc201403f87a605dc0484037806e055c03b803f0852121404680f3014e058a10cc4a105b100fe01b8157090200fc1408219003a33b4120836d1911086601884a105563232079c42908fe0234125816280ef01b4079835706b6109c03b40f380da0e1410c807701e50b6624d8c8682af00dc036815701d600d20abc481006e00fc14080e306e6007457e815705b10dce0718031078215b42e582ab05ee332a16cc2c916ad0a0601f803709420a040f28c3c8547127462e425f894206c624d8b58827f128404fc49b187d00fe01b8481007e01b407a8d17013e0a8c00e8b5e81eb00c424982bd0701027e0728031019a09541ec81871a620af41cb81b1046d012607283bf075e027a01fc48101ea00dc0368049003a00fc622404987b203940368031009103d601b806d1a2e0b6201fc1b5007d02e605c8cec809313dc0cc4037809201bc07a803709422a74554803501da2ab41b68a76806f03d4024806f090200c407284a1153a0a5468b8a7704aa0f6401b823a81eb0124240803101ea128409f80db01c6066c61e413f83da016400c856d0b96069c1168c4081eb012424084a1006201bc00c805901ca13bc24982c50b9607b41168c44807f00c42498d31007d01262408031094201245368af300320aac58240498942012454e80e3094d012624084a1094a00c412f847901b6038c06e8c3d1692123451d83e508520dcc09f8049187e074407a44a581ca129454e84a787522ac2252c20701ca00c4081425f83a6097a0bac03106fe05d40d34495836a06e413d449387ae0662088c3d70221123e24d8a488917008c0148a0c8913127c52644878942127c581423f840e08fa137c023141d07be62581ef04dd120e63881ef090509be1378af4890709bc57d448188be126c6258101195d11e61038102835f00a413781af072911d6014839488db1284234c49b18e1118624d8b1088bf1284639445d8852023222bc0eb0335112e24d8c58808303b402042a5811a0a940b9406384ae018a222c0690883082406c42a587a60a9221ec3db092110de095837102491086210837282fb05f41a6423183a208c2212c239084a175c270845e814708f4051441988322e8a179c1b305e5011629f8044885b11dc5be436388f20d8a211ccdf0399107e1e98130883312845c0441184ae0bcc2b6823d0b7a07140e881cc881f2e8424c8bb6818733741bc80c2881b) (ReplayFast.packedGroup 6 0x324034837902520a841048097166d02d630183f28127013c20180b500aa018402d80cb07b203cc5e88ad91522082412a8093019e02e40bb845481e708945688ced1511032e596826714e5013e5948bd9179a0f6412a82f5009e2fe40108bec819304a459340b5893204a4598403386ea00cc1bc806902e20d8c05a84170c06181c3058cdf01920a142b8814d025e0a5416b81f3026a057a05dc0cb064a03ca01ec02b06fe04aa019c00d02e200f45f682ed17ba0d8c14a803300022f441048d0f049a0cac198813107a60962019c00d006600c45e8403d801a02ec201800d02e202ec01e828906dd00f6133813b007a006c1448a7d14d60a541bf81bd0b8a0cac227413b80ca0d4205dc17117b22df414a80bb00020a2456a803f86fe0834091803f074502ee1338a8d017600ac1448ad481770a54032818f0b8e0ad45f8403392fe2604019818f04ca171c66f8bd104120d3c0e58d1904220b3c127821b03aa0aa410f403d8066063c13285c70276337c23d8021041234641a781cb043a084415482cf049e086c14b81d5130e087a006c00d061100e617f80ba801b00e401e836300d200345158a2506b6288a006c01706f2009407a800d01c62f7a02fc37900d20c5c191817a807b00e41bc8bef144e00941b180b5001a180c6738cdf066a00f40e58bcc807300e45f68c0114520d8c1768025002e0b142e58bd1062a2f7201cc28906d60eec01c815d14562b6c1db8b81067a0dfc106847d04f2017c2fd814b0695057601c836b02e205745128a0914360a541bf82b9037a0cac0b4417181ca0d520aec0170776057201cc36b144e2b545be8bd9041a0dfc15c8295037a17146738583007105760c785c702ba2dec5e58021032e2fa20aec18f0b8e11ec010820905ee2e241828210819b03345ef80df165d012e20b80e5004a01a4009818104c605c414285cb009504be034837912f22f2c0188209025e0d3c0e581971a3233dc2668291052609ac10d825102b905f614c817c816726c40594039866a00e42284373805600bc560436f805600c4568436b80560094504407d802601f21adc295082e04ba1abc36d06c50d4e14a8362856b016c15a435180b629f21a7c20919ad09d61bf836e846b00c413a41859a4e08d202fc37f00be0c5a093c185024d0d1e21185c486830a5c12e4339852e0c6a089c2550225078e0f181e6863b093420f431b84aa00b411f431585ee3012181c571073d0bfe196817085fb0af4698843903990be659d803716510a0e104828285e7007400d8a8885e3126463342e1893a1284549428380d20a5c17083c50405041e07581068227037c016828303d6044a176c06900ca103a174cb43092e2cfa12ec02904b90b7624e849919790b6e63e849719010b662388c188583005c00d8a0085772fe400d8a968573038c14a806c85570a5c036429f8932300a14dc2b9154e00645f6428f965a00dc59e428b96aa12645b34281852a2f7213bc497183908665af801d166d083e10c820e84bb081c055419983322b4a125c35305d908fe10b81eb050508e60e786e91465005600a801d002e289200acbd9002a28ea0e1c2fd038508c61f18a6d00262832117c24b003a0d3a113c227141200745064227802a005c56a4219802e006c4fd420f9476004c54e41f9892e327a0fac1f514a2006c50341f58026005c55941ef83de293c00d8a0483df004c00b8ab083a7125c55541cf802e006c4fc4185800a000412b81b5037606140e641c3870e2f320e0c5bd0b960ffa0d8c1b115fe125c58141b1893211320d4c443035106ae2558d5083532d7424b8b58834f326424b8c90834712640fc419585f211d20c8c1c505ba071a0b3c497187d03e607c84a102cd03e659a849d1651011e02380f8825b121c096404d809a070a0b1cc1301c62e2a0adc0e306c5054e24c8ae6821f043c1e3414d81ca056a01bc1ab006d0486032831481eb005c14740d3896e3082068cc130932305204fc4a10117126c60e406797e603545fb400d80ce0394006404b8096079a01bc13f029a11b409f808b006e0d8c06d8067013d03166298499187501c606381b30381013e1bc8209018900de010803706c603d402780d1002a006400e80030002034c09080711489048601b804f003a00641b180f501a233b40208a77153a0db455640d399da2a92068c01d035a30f204fc03102a5013e250812108da0d8c02780e3013d013e0188021006e013c03380ad09363242027c04f01c630ea027c03119da01942b685cb154e07b40d38c7e808310840c8804101a20d0402740cb80620fcc065835d0c060cec1e98cdf01a505560358d1682a715b41604121843203d609080f5029b06b41b1412186c6022c23680e500ce13bc30580b50217126c2508c908117008424d808a81eb03d401b8019003a33b454e40f580420d8c07a838300ca0394277860b016a128462040f5894230e206cc3d707b22d7a069c2ff034604c201bc03706c5011e24f8408806f011c0758036816b0de4254400d801a182c25440b1893232da056c379086d011e0238120814f02340ca817280e312241528a4a808f01c4023801d002a123a038c0a702a6008403880e30705029e03880470042029c0e9805908be017c014820f06fa02b420e40a7814e2962056c5bd015a33ec05a814d03e9029e529837d0121))) (q (q (ReplayFast.packedGroup 6 0x13c24c8c4b006200e45cd405786fe015a03bc10b017e013c24c81ab00ee314a085c0bf009e040624c81ab15f2092405a40bf8202013c61f80bf18890406080804f187606ac03bc47307c2092403b4101809e03fe61c83b315e600c40308253035503d624c83d1198e2c442398257034903ce009803f1745036600d80171405035e02a80108173018402d8a6c812f016c00d84ee811303fc5d3404f812e013c1f081db03a209242398077011202e406b80d9039a16f424c8ca714ae328c073801700d215b206cc02314a6295c05f8a5481af126465740b9809e0f8404b8473049201dc0448c6d18e20b8c63b4077894613cc27883cf00ee053a05bc3a10285022612483e103a202dc05c80890932330c0028cb6817309241f081d1016e02e46658005197102e601882ed04a608242028039178502de01880b7039a16e42dd85c71a0e062c0a28ba304ae067c1eb83bf05cd02de64d8c8307de325204bc04f07c2076c05c81d108e607ac12484a309e60efc05b80d7012d02de1f081d108e607ac06c827b016e067c1e540d9861e0f0c12940d784f6082a05bc499162902260cf83270111025e57d8c7701ae2e7a027c0fd009e02dc04b849d1951025e05b80f502fe025c14480f2812f05fc04b849d176502de6398c7702022e7a04bc209082e0a5417b813d016d013e02780fc800b00c41bc8069038217f467d80050669013e06c83d1034605fc0738031021e013c14482dc809f0824073837900d20fb40898097009e2dcc55f81db06210366086810b01ce00c40378d1701b2061c69882bd05fa0cfc5af410f8036016c1fd410d848a321a085c1a701ce0824119829501ff2e941f6840e81fb06c407d80cb8196119a07dc0cb07cd03d624e8cb081e7127465240e1893a125c63840dd8052008c50840d5832a0a9a067c065019b0a540718031047d032e071829504b902e601480b881930a2450940c384aa102a060c01307ea038c2b640bb882a219205cc03104dd024e14b8092816b071c0e281eb03a209ea049c02f0125016602c82ba81670ff412540ad82160c22054c0eb173100e60b58038814b00040ab405780ae00ac11080c10165026e0c28222812b038421e404b852a012a049c3df023e0faa047c361011d024620a829701f9020e61e80e5172d01fe50f833d174501f62b683a50bb606da036c0fb00920292033c01d00322a9200ac0190029018e02d83a480b3007400c8ab2809f325466880f514c9011e02c8bfa808b1264664404186ee001a01fc06501c634d4116401580b634d400a403381c20472013c4a10001005602d80a8801b0f6c0224003803e000a002c32307e5000e02b807c80030004075800100062fcc0bf8c0880070004001817f00fd000e5f7800101d2013a000c309001a00040028003002a00cc01f820d00d20de4020836302f2009c13c8583064a02d201fcb27007e0d8a020c37300d20de421b80cd06e6032a01dc32f01fd00ce5ec8033077a0f4c16585fb071a2fc200acac115a60d8c1b68ad0800b001408680030002003401d804100d20de41b1803f1796024405d801480832b4c5718ad102020d8a01fc033052a02e41de403b8a1e01a41bc83ad17b22b54015820d00660ef41e983a319ee0d7466e80c305aa0a5421a85fb012a09b2019c41306a60b7a002c001000600341bc800500660dbc03482a5025a00fc182846e8067043401980150386089c00b8a31073a28ba019c36f00d20de402f8033054a04b4106809b06c500ce0348ae517d230445eb814100c500165ec8bf915aa0a5c0334003800200340018235000a33b4034803b006602b4179801b04122a2c539821506c5001611a8ced00d200ec002805f00360a94170403b86c603340718b2680670be45ec8357179900165948bd917f20bd45e64003801a000c0208ced00020de41b1800517d2114c5e5400586c60de40028033013608245ea403385760322002c10100662f5a001c003000200341b18069000a289401282a5008d001603480e3093203d4516400380020034002801100d6043c0208002806714fc20d817c800b2f641b1803b1799000e5ec8bf9179a0a0c12b8bf6800300cc14f8093006600340368289003600040f28035010608bc54582bf14e50006144800500060004067837f041a035406e83050746048c138811504062dea06ecb89057e2fa206acb39163609d410c40cf95822b940cc82f515a101b6049800d05120dcc1dd806d019e008424683d30196033401e8ad081972c9c58d82b9158101b61dd830501aa033403680cb15a503565938b1b1582038c15540cd81ba037c5bd4093806603340008017012628a414d8ced06c62b64140803e81270034144801b04ce08bc5458a7d052a2a5404983a307620aea066c0cd17ba03341b18bd1007700c401d40cd828e0dbc06a80cd019e00845e58b7905722b4206acbe7170e0ae457140cd860a024c0668ad302022b22067cbe917122b9401582b881932f5c01880c8819b2de4568827517a9032e155830b042103265eb803b1711024e1bf80d4806700345f6803316522f641b4806f16fa0afc56a40338126099c546805b17b200cc1448ad516fa083414a8203063a0e8a05cc3d30745024e0498267021d024e5ec8a27004a2f34104812116f900ce0718b7c801b0c241ba8033019a0034027809300d2) (ReplayFast.packedGroup 6 0xe40aa800d002706ac003800500260104083825b008a037c0718b1c8083004c01c814702aa0bb40208a43173e03045524041800e0554006814705da00c41f380e307ea02240f7856c802700e4003801302aa041c0a480070072004c0aa81070095004e003800d00821274027801316ca0d245d9404f800e0034020804b893a001408580cf14420cf45e38bc501262c8a020c039028e052417680050062119c07183f50ada33ec0fa832f06860b0201cc02301fe0014003802901f9008e011810080530f3423983e1011a033419482c7088d008e00380eb000a008c239808d02e60334163846502321124133842e8047127424c80cb1625003612481910199001e003800d004630f40028c8f18de00a40378d1716ae0bd4644402980622bf41b2806104a60432011c00d000e008c0148039051202a403280bf18b500e60068023000e00a40208af6804700e40068007000a008c0378d17051213a406d849d199a2dbc5dd8065067100e60068007007200a46248a3f00822bdc0378d17169a127462e83e103a20eac62f404180c2081c03b4039801a008c01c8499194d00e6003806f1a2e0f441f081d109322db452f83ab198d008e00680f48027006c00b89fe801b001c009802309d209240028039188e02d4579806f1a2e2d24622800d188100e61f081d1049200140738039016a01040aa84070096095c0e685bb1a0e096c11d404b96be1034650404181ce122c5838297061e02aa01cc47303d60014020806f1a2e101c12d80e7015608245ad8c9d01862ab2011c007004605fc14481008047004c1f081db000e05fc009802304ce05fc1f08473045607f4186804e8047004c00382c902fe0a24073847303d6092400280b507c6035c01c802301ba03240c489f48073104458c8a71052e018a009c1ab0072039c0098005008a0a5c64f8497192d01160d4831b00ca0f9a01cc0050026039c0748007051200e424b81b10682325a020c48b01ce02e40208231160e05bc0c782971a0e171c0f1404181ce097414b8ab303ea03545284039993e0d0458140138356001c0bf828901ce001424e849903620d046694007800e04440038005007211cc1f081d103d6092413e8013008201a4022829703ce171466f849914be331c01181cc8083001c0584013991e31ec6468a47052e01a4011834703cd001e002803908e6004c1f081d103d609240ec827d00ea09ec02580c500d20104178849915f23194520806b012a008c6258b4f04a6001c0c682010409010603483e103a211cc0f5827b000a311c6228a3b15e60254011806b1692094c0c682011872010405e404b800a00e4239824904fa07ac025807900d201741f4806d004608a2036c06901ce104424c801714cd0176073847303d60014650825704b6085a025c0e700720014124827d07c20744025817f00da090a025cc85148a320c14b802303d1004e02581110072012c0098081012201a414b849907c20744124827d01b2031c55d824904fa11cc0f5806903ce172c67d81d7055e00141af805d012e021c156816102120efc199807f05d5024623981eb04922aa413e8a47004603ca040c04b007211cc0f58249000a323c55e801b18c209f45308023007e2ef2025c0130072092413e847303d6012c03c820f0122126403480b7150227ec0118080816f0d7c04b8b9a812300e4124827d08e607ac009804b00f2083c0348a3b004602045cb4079882a01a426a829701ce03c40f382170b96172412b8cfb0c36060c1a6849102b2135c1c8845b08760cb41f889c70391012e002804b05e2311a025c0050072092413e8013009602dc275404b800a2acc528809100962eb2009c03908e607ac00280131572314465d805b052e079c2e28cdf07c20744124827d14ba008c0e68cb8802700e423981eb0492001413e8013058201e405d8a9f147a016c0118081081d02ee0bf80ba80db0a5c20783f507420adc03640bb8322042420783bf080101e6124827d000a11cc0f5824300272a9c61d8c85148a016c14b80e70046004c1d2406d85da01b4207403980f20f4401c4079807202ec24e8321016e01e205dc2dd007102de05b83f5082e0cb421840a3893a0f7204ec24703ee071a01cc10d05b6027401c80690356039c14b833904ba06a40aa81b0813b001464b800503f1025e14c841b01e102560ba80948103039407740398356020401c80e107a2329455b835f012e0a5c20a80bb01e2181c0f58d070146071a04bc005196900e604083d101c200c404082dd00722a1c00280310072039c04b835f0c16027443240e1893a02060408c39010231d455280e118dd030601180c081c3016c0738091052e31b420a81330b92079c0f581c7047a1092048c00518f102060028081193e310c6458c8119260244557408182ce074c002803100b6125c6438c7d192e039c20a829705a604cc172860702de020405d404f858607fa002c04f01d60014214808d033603ec070410b8602095417d40fb81fa0402070c04f01d60014214808d033606c407d81aa819b03ac1e68286800b0014066804f02160522066c04f0216038463a408984ae0332002c04f021606ac00281a7041202240718272800b068c00282dc82170f341f08249094613ca014c02d00520ac41448af6817f30f4104807784a60a8a027c077009e044203bc077017e)) (q (ReplayFast.packedGroup 6 0x12e2009c003002e002c012800d00220cf407b849d07a605cc06940078942000e003801300de00ac0018001001a002c187810315320b2416c849f014e034a009c007001a000c000800b006e0c3c12d80311a1e093412b8b0500f6326a003c0030002004c01b80310152002c003825b011a005455840138006307c0548a9901560b641b18379052a023c60e4003800a000c04c827d03d608f40ef8b8a8007001400680030023018402d806500de055453f40038006001403c4003800a28cc0128c1f00160044037830f06fe000c54c80af05b2004c2b88095171500462878005001a002c0aa80b104720272006c01900220034236800516fe014c02e8bea801b00440068021003200b412a80050016006c12d8d0f041202b200dc0270023004400c806b001a006c287807880370d1400580b1010601bc051806107a6007400d8a9b057e29fa00dc01b093200f4618401d97160afc60f401180d6003400c80af0152004403784a1015e2e2c12d8271183d0036006801d00d5003600e801904aa00b400680230052128403180050016118c0234029806e0954002805d0152002c0b680888047001400e804117d5003600c802d04aa0074005800d004615b404885db06ce001465980370611008e002805d00ce2faa00ec029000a000401b801904aa00bc00584a1004601a401a8071003a02a402c401d806e0064005801d035e012c587401d806e00740d68bac809700dc0d7808b162d00d603482970126118a014c07f05b201a400c802f001600a401782d900d200d401782d900d20a9400e800100362a6c05380a9009900d61528c1e805302740504023816e012c63f401980460a2c0148019006a01b402780a5000a02d40378a1714ea015c5a0404f894200d6014801900162cec5628005014a02cc0d74029806a001401480f8806b0ba4014c06d00522cec002825f0001009e00280268053115c03684a10052000200cc019033a00145a040198176006414e8b2a8033008c02780bb000206e40dd81b50426006404b8b6a803300640558261006a02bc24a8b468177001414640b185b2115c0414035806a2b1a027c00b016202ec05e802b0732013a05ec00500dd02ee005800109422cec0d78ac4816302a401180ab14f2103c05d80b1007d02ee0f68033000102c601882d88047008c00282a10046001459d40238046009c036402380da002c59d806900622ca401b8b61052e01f40dc81bb004501b62578b528017056c071800b000a2e2a005c15b001602ec05883cd00d902ee0ad802900db0014036400b81c6103c05d815b000a038c005800902c62e44152849d172502ee0ad800501c62e3205cc039182502de5f680371909022660b808915f501ae0358c16813b0de4092809d0255028660f8499186102761e98413013901e604f801180f2028401480d2801f003c0084013801e004a03dc00f00f501260078048816b003c13340b1801e0682057c00f03c902ae00782888153003c67640a3801e123204ec00f0779020e25c8c2480eb01d4041409780660a3a048c4410071022e22280388113077401c4053869200e2025c2f5007100ce00282d8801f00cc048800f02fe022a007c0330122014c050817f0112025c06d800f1846027460c804b06062e2a04ec033012205fc1d682e31839014e019809102fe305a019c0330087001423680a48067025c0448255000a02440bf80db013a335c68d80330bb608dc11d81b3062500ce0e88201011202441ec809704aa00b40bf80db001e17f41598307032600cc08d833b06ee05dc0578137008602f40298a0c813b022404883d9012e0954016817f01b616f42dd85fd0566186c68383070326045c01981bf076a08dc17783f70726116421984e712b6072204bc09102fe0cdc04880050631025614a8cea812303ac04883a7185d0246002837501220444044825501b600dc250825b06920194049c1b9042d02460028418811303a4044408d8062049a044c08904820224250849905a2001459f408982fe2cec00283f8810f1274069808189d208e203fc0d300f3127413b406d893a034a035c499184d0136014803580ee00d4574826900da01e403b803515d200bc56180ed00d6282c026801080f301dc01a806b03b6282a01ac0eb00ee01e4578803508ba2baa01ac07700f22bc45778035054a2ba203cc077093a2b9a01ac07700aa00d41ac4077800a00dc052407581c6039c5d1406b804a01aa010c0050041015e106805680df054c576406d89420292035c01f15d1018e0028beb006e31e202ec01d0149013e030831e809700bc0b24041800a078201cc039094200142018039827e00145ec400d80d20032011c06903f5004e1bd85ff0c160b2c1b8834c801b016c55a400780ca016c54140058046001c0758005001a33b407f400d800a001c00681aa800b008c0098007000a012c02080388097008c0098007001a00e604c827d07ce07ac11e81de804700e4003802301d633b408040238026001c07580230512003401c8005093a02646358c5715462e740f5835f012d00e60258005000e013c02080eb19da00e2025c007009e004c075804a809f001c0068013013209f40f5823d03be119a020c09d011a111c020404b99da011668b81db009901061e6824909e900e60d881a902a2028a009c0070072041c0094039800e) (q (ReplayFast.packedGroup 4 0x3400180e71919000e005800f000a001c001807c801b002c0068104800f0024018800680231284002400f80aa003a006c0770011002e01c8009813e001600580a5000a30740088033092e034c05a8a9903e2005400480051532016c609801305ca08f413e800d1465005600281f11826005401f8b8a802b01cc002808080270a545c54011801602e400580a5000a3074000800518362e2c14a8069000a125c1fa83a101a60adc0a182cd04920122006c01f015601ba005c0a5000a12740698499000200146178c35000e0f841248c1503b6128c0738a3709e6009419e83bf0135000e0dc81bb05c900060038003001604fc000400b800a001c00180d0800f010c03540038006009c001800d000e000400c800b028e005c05780788017003400180070002004c00c801b0016051c037400b801a0044005802b007a0aac1e98014803728e404c82c9015607ac00b8b9100de00ac01f4019800e000400c802b0026000c16c801b001a01bc0aa8011003a27e450e835f087e0fca00ec09904fa07ac11e849903be2e3a00dca39013209f40f5823d03be2e4200cc013000e000400182d9001a0044005801907a6006c0378155010e063c02f80f704fe28e454d833b0132076c1af805103d6021200dc03b027100660b9807e802f01140e740158146) (ReplayFast.packedGroup 0 0x9000a002c0008011001e001c0018075024d000e00080110016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19717 : (runProg 6 (evenMask 217) (s19717,get4 s19717 0) p19717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h74 h77 h83 h85 h89 h98 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s19717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5368,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z6723,Z1148,Z1148⟩,⟨(R u48 Z2261 48),Z7539,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3660⟩,⟨⟨Z266,Z5659,Z266,Z266⟩,⟨(R u96 Z1446 96),(R (R Z6935 u77 77) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2475 112),(R Z7745 u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4757⟩,⟨⟨(R u74 Z504 74),Z6038,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1642 32),(R (R Z7133 u98 98) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z3023 u51 51) u57 57),Z4985⟩,⟨⟨Z741,Z6371,Z741,Z741⟩,⟨Z2001,(R Z7404 u77 77),Z2001,Z2001⟩,Z3378,Z5184⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5459,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1218 32),(R Z6790 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2327,(R (R Z7594 u83 83) u98 98),Z2327,Z2327⟩,Z3710⟩,⟨⟨(R Z296 u66 66),Z5712,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z6988 u89 89) u119 119),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7768 u98 98) u123 123),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z4903⟩,⟨⟨Z541,Z6106,Z541,Z541⟩,⟨Z1723,(R (R Z7302 u77 77) u118 118),Z1723,Z1723⟩,(R (R Z3152 u117 117) u121 121),Z5014⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6446 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2050 48),(R (R Z7445 u77 77) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3443,Z5211⟩⟩,⟨⟨⟨Z159,Z5538,Z159,Z159⟩,⟨(R Z1328 u10 10),(R (R Z6834 u89 89) u118 118),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2363 48),(R (R (R Z7693 u89 89) u98 98) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3825⟩,⟨⟨Z354,Z5771,Z354,Z354⟩,⟨(R u96 Z1549 96),Z7054,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2795,(R (R Z7813 u119 119) u123 123),Z2795,Z2795⟩,Z4932⟩,⟨⟨(R u74 Z606 74),(R Z6254 u98 98),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u116 Z1863 116),(R (R Z7328 u83 83) u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3223,Z5053⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6552 u98 98) u118 118),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z2158 u10 10),(R (R Z7482 u77 77) u118 118),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3510,Z5263⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5577,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1407 u83 83) u89 89),Z6868,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2409 48),(R Z7717 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3868⟩,⟨⟨(R u1 Z421 1),Z5865,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1582 32),Z7092,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u50 Z2963 50),Z4949⟩,⟨⟨Z671,(R (R Z6316 u77 77) u99 99),Z671,Z671⟩,⟨Z1934,(R Z7361 u98 98),Z1934,Z1934⟩,Z3320,Z5091⟩,⟨⟨(R u21 Z1056 21),(R Z6678 u118 118),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2210,(R (R Z7517 u89 89) u118 118),Z2210,Z2210⟩,Z3566,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5394,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1161 21),Z6734,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2279 112),(R Z7548 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3668⟩,⟨⟨Z275,Z5667,Z275,Z275⟩,⟨(R u96 Z1456 96),(R Z6946 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2480 112),(R (R Z7750 u98 98) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4773⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z6046,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1646 96),(R (R Z7140 u99 99) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z3077 u52 52),Z4994⟩,⟨⟨Z747,(R (R Z6406 u83 83) u89 89),Z747,Z747⟩,⟨(R Z2025 u99 99),(R Z7410 u77 77),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3393,Z5192⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5477,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1232 96),Z6798,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2338,(R (R Z7602 u83 83) u99 99),Z2338,Z2338⟩,Z3756⟩,⟨⟨Z309,Z5727,Z309,Z309⟩,⟨(R u32 Z1521 32),(R Z6994 u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u116 Z2672 116),(R Z7779 u99 99),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4916⟩,⟨⟨Z548,(R Z6118 u83 83),Z548,Z548⟩,⟨Z1727,(R Z7310 u98 98),Z1727,Z1727⟩,(R (R Z3157 u117 117) u121 121),Z5020⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6506 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2073 112),(R (R Z7450 u77 77) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3451,Z5224⟩⟩,⟨⟨⟨Z186,Z5542,Z186,Z186⟩,⟨(R u74 Z1353 74),(R (R Z6843 u98 98) u118 118),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2378 112),(R (R Z7698 u89 89) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3829⟩,⟨⟨Z360,Z5792,Z360,Z360⟩,⟨(R u96 Z1560 96),(R Z7068 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7826 u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z4936⟩,⟨⟨Z628,(R Z6280 u119 119),Z628,Z628⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7343 u89 89) u98 98),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R Z3260 u123 123),Z5058⟩,⟨⟨(R Z957 u17 17),(R Z6566 u98 98),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u74 Z2166 74),(R (R Z7488 u77 77) u123 123),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3522,Z5267⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5586,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1414 32),Z6885,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2431 112),(R (R Z7730 u89 89) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3872⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5872,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1602 96),(R (R Z7098 u83 83) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2984,Z4968⟩,⟨⟨(R Z693 u10 10),(R (R Z6330 u77 77) u118 118),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1950,(R Z7375 u123 123),Z1950,Z1950⟩,Z3324,Z5107⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z6688 u118 118),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z2237 u99 99),(R Z7521 u89 89),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3614,Z5309⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5422,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R (R Z1195 u83 83) u85 85),(R Z6746 u123 123),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2287 112),(R Z7566 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3677⟩,⟨⟨Z282,Z5686,Z282,Z282⟩,⟨(R u21 Z1474 21),Z6951,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2484 112),(R (R (R Z7759 u98 98) u118 118) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4802⟩,⟨⟨Z519,Z6074,Z519,Z519⟩,⟨(R u96 Z1651 96),(R Z7153 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3108,Z4999⟩,⟨⟨(R Z772 u77 77),(R (R Z6416 u83 83) u99 99),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u48 Z2032 48),(R (R (R Z7419 u77 77) u83 83) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3424,Z5196⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5505,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1245 96),Z6805,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2348,(R (R (R Z7623 u83 83) u118 118) u119 119),Z2348,Z2348⟩,Z3761⟩,⟨⟨Z322,Z5733,Z322,Z322⟩,⟨(R u32 Z1531 32),(R (R Z6999 u98 98) u123 123),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u50 Z2745 50),(R (R Z7791 u99 99) u119 119),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z4924⟩,⟨⟨(R Z562 u67 67),Z6140,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u50 Z1732 50),(R Z7315 u118 118),(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z3176,Z5031⟩,⟨⟨Z897,(R Z6523 u89 89),Z897,Z897⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R (R Z7456 u77 77) u99 99) u118 118),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3456,Z5231⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5546,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1363,(R Z6847 u98 98),Z1363,Z1363⟩,⟨(R u112 Z2390 112),(R Z7705 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3854⟩,⟨⟨Z386,Z5815,Z386,Z386⟩,⟨(R u32 Z1574 32),(R Z7082 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2866 u52 52),(R (R (R Z7844 u118 118) u119 119) u123 123),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4941⟩,⟨⟨Z633,(R Z6296 u77 77),Z633,Z633⟩,⟨Z1901,(R Z7350 u89 89),Z1901,Z1901⟩,(R u48 (R u32 Z3280 32) 48),Z5068⟩,⟨⟨Z989,(R Z6600 u99 99),Z989,Z989⟩,⟨(R Z2183 u98 98),(R Z7493 u83 83),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3531,Z5271⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5610,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1425 32),(R Z6899 u123 123),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z7736 u98 98) u99 99) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3877⟩,⟨⟨(R u74 Z488 74),Z5956,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1606 96),(R Z7104 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2994 u114 114) u121 121),Z4972⟩,⟨⟨(R u74 Z714 74),(R Z6340 u77 77),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1972 u98 98),(R Z7389 u118 118),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3328,Z5138⟩,⟨⟨(R u21 Z1105 21),(R Z6710 u123 123),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2243 48),(R (R Z7526 u98 98) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3618,Z5337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5429,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1209 32),(R Z6769 u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2314,(R (R Z7589 u83 83) u98 98),Z2314,Z2314⟩,Z3703⟩,⟨⟨Z289,Z5706,Z289,Z289⟩,⟨(R u21 Z1486 21),(R (R Z6961 u83 83) u98 98),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7763 u98 98) u119 119),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z4822⟩,⟨⟨Z534,Z6090,Z534,Z534⟩,⟨(R u96 Z1655 96),(R Z7172 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z3127 u53 53) u57 57),Z5004⟩,⟨⟨Z777,(R (R Z6436 u83 83) u119 119),Z777,Z777⟩,⟨(R u48 Z2044 48),(R (R Z7437 u77 77) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3433,Z5201⟩⟩,⟨⟨⟨Z154,Z5524,Z154,Z154⟩,⟨(R (R Z1279 u17 17) u57 57),(R (R Z6814 u83 83) u119 119),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2352 48),(R (R (R Z7688 u89 89) u98 98) u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3820⟩,⟨⟨(R Z348 u67 67),Z5745,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1535 32),Z7009,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2749,(R Z7801 u123 123),Z2749,Z2749⟩,Z4928⟩,⟨⟨(R Z588 u10 10),Z6160,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1791 u33 33) u51 51),Z7319,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z3207,Z5036⟩,⟨⟨(R u50 Z902 50),(R Z6532 u89 89),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7465 u77 77),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3501,Z5253⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5562,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1376,(R (R Z6852 u99 99) u119 119),Z1376,Z1376⟩,⟨(R u48 Z2405 48),(R (R Z7713 u89 89) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3860⟩,⟨⟨Z405,Z5849,Z405,Z405⟩,⟨(R u32 Z1578 32),Z7087,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2958,Z4945⟩,⟨⟨Z639,(R (R Z6310 u77 77) u98 98),Z639,Z639⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7357 u98 98) u118 118),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u112 (R u96 Z3306 96) 112),Z5074⟩,⟨⟨(R u116 Z1030 116),(R Z6624 u123 123),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2204,(R (R Z7512 u89 89) u98 98),Z2204,Z2204⟩,Z3559,Z5288⟩⟩,⟨⟨⟨Z262,Z5649,Z262,Z262⟩,⟨(R u32 Z1432 32),Z6924,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2463 48),(R (R Z7740 u98 98) u99 99),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3881⟩,⟨⟨(R u74 Z495 74),(R Z6012 u118 118),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1628 32),(R (R Z7123 u89 89) u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z3005,Z4978⟩,⟨⟨Z735,(R Z6359 u89 89),Z735,Z735⟩,⟨Z1989,(R (R Z7398 u77 77) u83 83),Z1989,Z1989⟩,Z3337,Z5146⟩,⟨⟨(R Z1142 u85 85),(R Z6718 u83 83),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2254 48),(R Z7530 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3644,Z5355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5375,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u21 Z1149 21),Z6724,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2269 112),(R Z7541 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3663⟩,⟨⟨Z267,Z5661,Z267,Z267⟩,⟨(R u96 Z1450 96),(R (R Z6936 u77 77) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2476 112),(R (R Z7746 u98 98) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4763⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z6040,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1643 96),(R Z7134 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z3025 u51 51) u57 57),Z4991⟩,⟨⟨Z742,(R Z6382 u118 118),Z742,Z742⟩,⟨Z2007,(R (R Z7406 u77 77) u118 118),Z2007,Z2007⟩,Z3384,Z5185⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5462,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1219 32),(R Z6793 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2329,(R (R (R Z7595 u83 83) u98 98) u123 123),Z2329,Z2329⟩,Z3716⟩,⟨⟨(R Z299 u66 66),Z5714,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6989 u89 89),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u116 (R u115 Z2663 115) 116),(R (R Z7771 u99 99) u118 118),(R u116 (R u115 Z2663 115) 116),(R u116 (R u115 Z2663 115) 116)⟩,Z4904⟩,⟨⟨Z542,(R Z6110 u77 77),Z542,Z542⟩,⟨(R u50 Z1724 50),(R Z7304 u77 77),(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R (R Z3153 u117 117) u121 121),Z5016⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6448 u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2058 112),(R (R Z7446 u77 77) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3445,Z5212⟩⟩,⟨⟨⟨Z161,Z5539,Z161,Z161⟩,⟨(R Z1333 u10 10),(R (R Z6839 u98 98) u99 99),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2364 48),(R (R Z7694 u89 89) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3826⟩,⟨⟨Z356,Z5776,Z356,Z356⟩,⟨(R u96 Z1556 96),(R Z7055 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2796,(R (R Z7823 u118 118) u119 119),Z2796,Z2796⟩,Z4933⟩,⟨⟨Z616,(R Z6258 u99 99),Z616,Z616⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z7329 u83 83),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,Z3228,Z5055⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6558 u98 98),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z2159 u10 10),(R (R (R Z7484 u77 77) u119 119) u123 123),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3514,Z5264⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5580,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z6875 u118 118),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R u48 Z2411 48),(R (R Z7724 u89 89) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3869⟩,⟨⟨(R u1 Z423 1),Z5868,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1599 96),(R Z7093 u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u50 Z2964 50),Z4951⟩,⟨⟨Z679,(R Z6320 u77 77),Z679,Z679⟩,⟨Z1937,(R (R Z7365 u99 99) u118 118),Z1937,Z1937⟩,Z3321,Z5093⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z6680 u118 118),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2219,(R (R Z7518 u89 89) u119 119),Z2219,Z2219⟩,Z3589,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5414,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u21 Z1162 21),(R Z6735 u83 83),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2281 112),(R (R Z7557 u118 118) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3670⟩,⟨⟨Z276,Z5669,Z276,Z276⟩,⟨(R u96 Z1457 96),(R Z6948 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2481 112),(R Z7751 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4775⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6058 u89 89),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1647 96),Z7145,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z3078 u52 52),Z4995⟩,⟨⟨Z749,(R (R Z6408 u83 83) u89 89),Z749,Z749⟩,⟨(R Z2027 u119 119),(R (R (R Z7413 u77 77) u83 83) u98 98),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3394,Z5193⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5480,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1238 96),Z6799,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2343 u77 77),(R (R (R Z7603 u83 83) u99 99) u123 123),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3758⟩,⟨⟨Z310,Z5728,Z310,Z310⟩,⟨(R u32 Z1522 32),(R (R Z6996 u98 98) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u116 Z2673 116),(R Z7781 u99 99),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4921⟩,⟨⟨Z557,(R Z6126 u89 89),Z557,Z557⟩,⟨(R u50 Z1728 50),(R Z7311 u99 99),(R u50 Z1728 50),(R u50 Z1728 50)⟩,Z3158,Z5021⟩,⟨⟨Z883,(R (R Z6516 u89 89) u118 118),Z883,Z883⟩,⟨(R u112 Z2074 112),(R (R (R Z7451 u77 77) u98 98) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3452,Z5225⟩⟩,⟨⟨⟨Z187,Z5543,Z187,Z187⟩,⟨(R Z1355 u89 89),(R (R Z6844 u98 98) u119 119),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2385 112),(R (R (R Z7700 u89 89) u99 99) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3830⟩,⟨⟨Z377,Z5794,Z377,Z377⟩,⟨(R u96 Z1561 96),(R (R Z7069 u77 77) u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7828 u119 119) u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4938⟩,⟨⟨Z630,Z6284,Z630,Z630⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7345 u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R (R Z3262 u119 119) u123 123),Z5062⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R (R Z6584 u99 99) u118 118),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u74 Z2169 74),(R (R Z7490 u83 83) u89 89),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3524,Z5268⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5588,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1418 32),Z6887,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2432 112),(R Z7731 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3874⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5934 u118 118),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1603 96),(R Z7099 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2985,Z4969⟩,⟨⟨(R Z694 u10 10),(R (R Z6332 u77 77) u118 118),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1954,Z7376,Z1954,Z1954⟩,Z3325,Z5111⟩,⟨⟨Z1095,(R (R Z6696 u119 119) u123 123),Z1095,Z1095⟩,⟨(R Z2238 u123 123),(R (R Z7522 u98 98) u99 99),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3615,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5423,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z6747,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2295,(R (R (R Z7578 u83 83) u89 89) u98 98),Z2295,Z2295⟩,Z3680⟩,⟨⟨Z283,Z5692,Z283,Z283⟩,⟨(R u21 Z1480 21),Z6956,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2485 112),(R (R Z7760 u98 98) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4812⟩,⟨⟨Z529,Z6076,Z529,Z529⟩,⟨(R u96 Z1652 96),(R Z7164 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3109,Z5000⟩,⟨⟨(R Z773 u77 77),(R Z6418 u83 83),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u48 Z2035 48),(R (R Z7420 u77 77) u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3427,Z5197⟩⟩,⟨⟨⟨Z141,Z5508,Z141,Z141⟩,⟨Z1255,(R (R Z6808 u83 83) u98 98),Z1255,Z1255⟩,⟨(R u48 Z2349 48),(R (R Z7624 u83 83) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3762⟩,⟨⟨Z323,Z5742,Z323,Z323⟩,⟨(R u32 Z1532 32),(R Z7000 u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u50 Z2746 50),(R (R Z7793 u99 99) u119 119),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z4925⟩,⟨⟨(R Z563 u67 67),Z6142,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1734 u33 33),(R Z7316 u119 119),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z3181,Z5033⟩,⟨⟨(R u50 Z898 50),(R Z6524 u89 89),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z7458 u77 77) u99 99),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3462,Z5237⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5548,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1368,(R Z6848 u99 99),Z1368,Z1368⟩,⟨Z2401,(R (R Z7707 u89 89) u118 118),Z2401,Z2401⟩,Z3855⟩,⟨⟨Z392,Z5816,Z392,Z392⟩,⟨(R u32 Z1575 32),(R Z7084 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7847 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z4942⟩,⟨⟨Z634,(R (R Z6298 u77 77) u83 83),Z634,Z634⟩,⟨Z1906,(R (R Z7353 u98 98) u99 99),Z1906,Z1906⟩,(R u48 (R u32 Z3283 32) 48),Z5069⟩,⟨⟨Z992,(R Z6612 u118 118),Z992,Z992⟩,⟨Z2189,(R (R Z7496 u83 83) u118 118),Z2189,Z2189⟩,Z3533,Z5272⟩⟩,⟨⟨⟨Z247,Z5611,Z247,Z247⟩,⟨(R u32 Z1426 32),Z6918,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2456 48),(R (R (R Z7737 u98 98) u99 99) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3878⟩,⟨⟨(R u74 Z489 74),Z5966,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1607 96),(R (R Z7118 u89 89) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2996 u114 114) u121 121),Z4973⟩,⟨⟨(R u74 Z715 74),(R (R Z6344 u77 77) u123 123),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1974 u118 118),(R (R Z7390 u118 118) u123 123),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3331,Z5143⟩,⟨⟨Z1121,(R Z6712 u123 123),Z1121,Z1121⟩,⟨(R u48 Z2248 48),(R (R Z7527 u98 98) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3619,Z5342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5453,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1212 32),(R Z6779 u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2315,(R (R Z7590 u83 83) u98 98),Z2315,Z2315⟩,Z3704⟩,⟨⟨Z293,Z5707,Z293,Z293⟩,⟨Z1489,(R (R Z6967 u83 83) u119 119),Z1489,Z1489⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R (R Z7764 u98 98) u119 119) u123 123),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z4848⟩,⟨⟨Z536,Z6092,Z536,Z536⟩,⟨(R u96 Z1656 96),(R Z7293 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z3130 u53 53) u57 57),Z5006⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6438 u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2045 48),(R (R (R Z7439 u77 77) u89 89) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3434,Z5203⟩⟩,⟨⟨⟨Z155,Z5533,Z155,Z155⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z6829 u89 89) u98 98),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2359 48),(R (R Z7689 u89 89) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3821⟩,⟨⟨(R Z349 u67 67),Z5746,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1546 96),(R Z7017 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2750,Z7802,Z2750,Z2750⟩,Z4929⟩,⟨⟨Z590,Z6168,Z590,Z590⟩,⟨Z1818,(R (R Z7322 u83 83) u98 98),Z1818,Z1818⟩,(R Z3208 u118 118),Z5042⟩,⟨⟨(R u50 Z903 50),(R (R Z6534 u98 98) u99 99),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7471 u77 77),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3503,Z5257⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5563,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1377,(R (R Z6854 u99 99) u123 123),Z1377,Z1377⟩,⟨(R u48 Z2406 48),(R (R Z7714 u89 89) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3861⟩,⟨⟨Z406,Z5852,Z406,Z406⟩,⟨(R u32 Z1579 32),Z7088,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2959,Z4946⟩,⟨⟨Z640,(R (R Z6311 u77 77) u98 98),Z640,Z640⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7358 u98 98) u119 119),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u112 (R u96 Z3309 96) 112),Z5077⟩,⟨⟨(R u116 Z1031 116),Z6628,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2205,(R (R Z7513 u89 89) u99 99),Z2205,Z2205⟩,Z3560,Z5291⟩⟩,⟨⟨⟨Z263,Z5652,Z263,Z263⟩,⟨(R u96 Z1440 96),(R Z6928 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2466 48),(R Z7741 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4739⟩,⟨⟨(R u74 Z497 74),Z6026,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1629 32),(R (R Z7128 u98 98) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3006,Z4979⟩,⟨⟨Z737,(R Z6362 u98 98),Z737,Z737⟩,⟨Z1990,(R (R Z7400 u77 77) u89 89),Z1990,Z1990⟩,Z3339,Z5147⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z6720 u89 89),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2255 48),(R Z7531 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3645,Z5362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5376,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1154,(R Z6729 u123 123),Z1154,Z1154⟩,⟨(R u112 Z2273 112),(R Z7542 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3665⟩,⟨⟨Z270,Z5665,Z270,Z270⟩,⟨(R u96 Z1451 96),(R (R Z6942 u77 77) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2477 112),(R Z7747 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4767⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z6042 u77 77),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1644 96),(R (R Z7135 u98 98) u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3052,Z4992⟩,⟨⟨Z743,(R Z6384 u118 118),Z743,Z743⟩,⟨Z2018,(R (R Z7407 u77 77) u119 119),Z2018,Z2018⟩,Z3385,Z5186⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5463,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1221 32),(R Z6795 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2333,(R (R Z7596 u83 83) u98 98),Z2333,Z2333⟩,Z3733⟩,⟨⟨Z300,Z5720,Z300,Z300⟩,⟨Z1519,(R (R Z6992 u98 98) u99 99),Z1519,Z1519⟩,⟨(R u116 (R u115 Z2664 115) 116),(R Z7773 u99 99),(R u116 (R u115 Z2664 115) 116),(R u116 (R u115 Z2664 115) 116)⟩,Z4910⟩,⟨⟨Z544,(R Z6112 u77 77),Z544,Z544⟩,⟨Z1725,(R Z7307 u83 83),Z1725,Z1725⟩,(R Z3155 u117 117),Z5018⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6494 u89 89) u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2061 112),(R (R (R Z7448 u77 77) u98 98) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3446,Z5213⟩⟩,⟨⟨⟨Z184,Z5540,Z184,Z184⟩,⟨(R u74 Z1347 74),(R Z6840 u98 98),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2376 112),(R (R (R Z7695 u89 89) u98 98) u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3827⟩,⟨⟨Z357,Z5785,Z357,Z357⟩,⟨(R u96 Z1557 96),(R Z7058 u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2797,(R Z7824 u118 118),Z2797,Z2797⟩,Z4934⟩,⟨⟨Z621,Z6262,Z621,Z621⟩,⟨Z1871,(R (R Z7330 u83 83) u123 123),Z1871,Z1871⟩,Z3234,Z5056⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6560 u98 98),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z2161 u10 10),(R (R Z7486 u77 77) u123 123),(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3519,Z5265⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5582,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1409 u89 89) u123 123),(R (R Z6876 u118 118) u123 123),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u112 Z2428 112),(R (R (R Z7725 u89 89) u118 118) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3870⟩,⟨⟨(R u1 Z424 1),Z5870,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1600 96),Z7094,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2965,Z4966⟩,⟨⟨Z680,(R Z6322 u77 77),Z680,Z680⟩,⟨Z1943,(R Z7367 u99 99),Z1943,Z1943⟩,Z3322,Z5101⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z6684 u118 118) u123 123),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2228,(R Z7519 u89 89),Z2228,Z2228⟩,Z3591,Z5305⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5417,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u21 Z1164 21),(R Z6738 u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2285 112),(R (R Z7559 u118 118) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3672⟩,⟨⟨Z277,Z5671,Z277,Z277⟩,⟨(R u96 Z1458 96),(R Z6949 u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2482 112),(R (R Z7752 u98 98) u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4779⟩,⟨⟨Z512,(R Z6062 u98 98),Z512,Z512⟩,⟨(R u96 Z1648 96),(R Z7147 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z3101 u123 123),Z4996⟩,⟨⟨Z767,(R (R Z6410 u83 83) u98 98),Z767,Z767⟩,⟨(R (R Z2028 u99 99) u119 119),(R (R (R Z7414 u77 77) u83 83) u99 99),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z3397,Z5194⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5484,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1241 96),(R Z6801 u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2344 u77 77),(R (R Z7607 u83 83) u118 118),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3759⟩,⟨⟨Z315,Z5730,Z315,Z315⟩,⟨(R u32 Z1523 32),(R (R Z6997 u98 98) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u116 Z2674 116),(R (R Z7788 u99 99) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4922⟩,⟨⟨(R Z559 u67 67),(R Z6130 u98 98),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u50 Z1729 50),Z7312,(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z3163,Z5029⟩,⟨⟨Z894,(R (R Z6520 u89 89) u119 119),Z894,Z894⟩,⟨Z2083,(R (R Z7452 u77 77) u98 98),Z2083,Z2083⟩,Z3454,Z5227⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5544,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1360,(R Z6845 u98 98),Z1360,Z1360⟩,⟨(R u112 Z2387 112),(R (R Z7702 u89 89) u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3831⟩,⟨⟨Z379,Z5807,Z379,Z379⟩,⟨Z1572,(R (R Z7072 u77 77) u98 98),Z1572,Z1572⟩,⟨(R (R Z2813 u51 51) u53 53),Z7831,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4939⟩,⟨⟨Z631,(R Z6288 u123 123),Z631,Z631⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7346 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3264,Z5063⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R Z6596 u99 99) u123 123),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u74 Z2172 74),(R (R Z7491 u83 83) u98 98),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3525,Z5269⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5597,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1419 32),(R Z6891 u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2434 112),(R (R Z7733 u98 98) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3875⟩,⟨⟨(R u65 Z447 65),Z5942,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1604 96),(R (R Z7102 u83 83) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2988,Z4970⟩,⟨⟨Z695,(R (R Z6336 u77 77) u119 119),Z695,Z695⟩,⟨Z1959,(R Z7378 u118 118),Z1959,Z1959⟩,Z3326,Z5114⟩,⟨⟨(R u21 Z1101 21),(R Z6700 u119 119),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z7523 u98 98),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,Z3616,Z5327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5426,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z6765,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2312,(R (R (R Z7583 u83 83) u89 89) u118 118),Z2312,Z2312⟩,Z3699⟩,⟨⟨Z287,Z5697,Z287,Z287⟩,⟨(R u21 Z1483 21),(R Z6957 u123 123),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2487 112),(R (R (R Z7761 u98 98) u118 118) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4815⟩,⟨⟨Z531,(R Z6084 u118 118),Z531,Z531⟩,⟨(R u96 Z1653 96),(R (R Z7165 u118 118) u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3115,Z5001⟩,⟨⟨(R Z774 u77 77),(R Z6420 u83 83),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u48 Z2038 48),(R (R (R Z7421 u77 77) u83 83) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3428,Z5198⟩⟩,⟨⟨⟨Z152,Z5511,Z152,Z152⟩,⟨(R Z1275 u17 17),(R (R Z6809 u83 83) u99 99),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u48 Z2350 48),(R (R (R Z7625 u83 83) u118 118) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3763⟩,⟨⟨Z326,Z5743,Z326,Z326⟩,⟨(R u32 Z1533 32),(R Z7001 u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u50 Z2747 50),(R Z7795 u99 99),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z4926⟩,⟨⟨(R Z564 u67 67),(R Z6152 u118 118),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1788 u33 33) u51 51),Z7317,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3182,Z5034⟩,⟨⟨(R u50 Z899 50),(R (R Z6526 u89 89) u123 123),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7460 u77 77) u99 99),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3467,Z5242⟩⟩,⟨⟨⟨Z194,Z5560,Z194,Z194⟩,⟨Z1374,(R Z6849 u99 99),Z1374,Z1374⟩,⟨(R u48 Z2402 48),(R (R Z7708 u89 89) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3856⟩,⟨⟨Z403,Z5834,Z403,Z403⟩,⟨(R u32 Z1576 32),(R Z7085 u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2946,(R (R Z7848 u118 118) u123 123),Z2946,Z2946⟩,Z4943⟩,⟨⟨Z637,(R (R Z6300 u77 77) u83 83),Z637,Z637⟩,⟨Z1912,(R Z7354 u98 98),Z1912,Z1912⟩,(R u48 (R u32 Z3284 32) 48),Z5071⟩,⟨⟨(R Z1015 u52 52),(R Z6616 u119 119),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2198,(R (R Z7499 u83 83) u123 123),Z2198,Z2198⟩,Z3555,Z5274⟩⟩,⟨⟨⟨Z260,Z5612,Z260,Z260⟩,⟨(R u32 Z1430 32),(R Z6919 u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2457 48),(R (R Z7738 u98 98) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3879⟩,⟨⟨(R u74 Z491 74),(R Z5970 u77 77),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1608 96),(R (R Z7119 u89 89) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2997 u114 114) u121 121),Z4974⟩,⟨⟨(R Z721 u77 77),(R Z6346 u77 77),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z7393 u119 119) u123 123),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z3333,Z5144⟩,⟨⟨Z1133,Z6713,Z1133,Z1133⟩,⟨(R u48 Z2249 48),(R Z7528 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3620,Z5344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5455,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1215 32),(R (R Z6780 u77 77) u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2318,(R (R (R Z7592 u83 83) u98 98) u118 118),Z2318,Z2318⟩,Z3706⟩,⟨⟨(R Z294 u66 66),Z5710,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z6982 u89 89) u98 98),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z7765 u98 98) u119 119),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z4854⟩,⟨⟨Z538,Z6098,Z538,Z538⟩,⟨(R u96 Z1657 96),(R (R Z7297 u77 77) u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z3131 u53 53) u57 57),Z5007⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6440 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2047 48),(R (R Z7441 u77 77) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3437,Z5205⟩⟩,⟨⟨⟨Z157,Z5534,Z157,Z157⟩,⟨Z1307,(R Z6831 u89 89),Z1307,Z1307⟩,⟨(R u48 Z2360 48),(R (R Z7690 u89 89) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3823⟩,⟨⟨(R Z352 u67 67),Z5749,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1547 96),Z7021,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u50 Z2753 50),(R Z7809 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z4930⟩,⟨⟨(R Z591 u10 10),(R Z6242 u83 83),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1822,(R Z7324 u83 83),Z1822,Z1822⟩,(R Z3210 u118 118),Z5044⟩,⟨⟨Z920,(R Z6542 u98 98),Z920,Z920⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7473 u77 77),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3505,Z5258⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5564,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1379,Z6856,Z1379,Z1379⟩,⟨(R u48 Z2407 48),(R Z7715 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3863⟩,⟨⟨(R u1 Z417 1),Z5859,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1580 32),(R Z7090 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u50 Z2960 50),Z4947⟩,⟨⟨Z643,(R (R Z6312 u77 77) u98 98),Z643,Z643⟩,⟨Z1930,(R Z7359 u98 98),Z1930,Z1930⟩,(R u112 (R u96 Z3310 96) 112),Z5078⟩,⟨⟨(R Z1036 u83 83),(R Z6634 u118 118),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2208,(R Z7514 u89 89),Z2208,Z2208⟩,Z3561,Z5293⟩⟩,⟨⟨⟨Z264,Z5653,Z264,Z264⟩,⟨(R u96 Z1444 96),(R Z6932 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2471 48),(R (R Z7743 u98 98) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4751⟩,⟨⟨(R u74 Z498 74),Z6030,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1635 32),(R Z7130 u98 98),(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z3009,Z4981⟩,⟨⟨Z739,(R Z6364 u98 98),Z739,Z739⟩,⟨Z1993,(R (R Z7401 u77 77) u98 98),Z1993,Z1993⟩,Z3341,Z5152⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6721 u98 98),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2259 48),(R (R Z7534 u99 99) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3649,Z5363⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5379,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u21 Z1160 21),Z6730,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2275 112),(R Z7547 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3666⟩,⟨⟨Z272,Z5666,Z272,Z272⟩,⟨(R u96 Z1452 96),(R Z6943 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2479 112),(R (R Z7749 u98 98) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4769⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z6044 u77 77),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1645 96),(R Z7136 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3075,Z4993⟩,⟨⟨Z744,Z6397,Z744,Z744⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R Z7409 u77 77) u123 123),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z3388,Z5189⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5473,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1229 96),(R Z6796 u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2335,(R (R (R Z7600 u83 83) u99 99) u118 118),Z2335,Z2335⟩,Z3741⟩,⟨⟨Z308,Z5723,Z308,Z308⟩,⟨(R u32 Z1520 32),(R Z6993 u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u116 Z2671 116),(R (R Z7777 u99 99) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4911⟩,⟨⟨Z545,Z6116,Z545,Z545⟩,⟨(R u50 Z1726 50),(R Z7309 u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R (R Z3156 u117 117) u121 121),Z5019⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6498 u89 89) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2067 112),(R (R (R Z7449 u77 77) u98 98) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3447,Z5217⟩⟩,⟨⟨⟨Z185,Z5541,Z185,Z185⟩,⟨(R u74 Z1350 74),(R Z6841 u98 98),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2377 112),(R (R Z7696 u89 89) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3828⟩,⟨⟨Z359,Z5791,Z359,Z359⟩,⟨(R u96 Z1559 96),Z7067,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2807,(R (R Z7825 u118 118) u123 123),Z2807,Z2807⟩,Z4935⟩,⟨⟨Z622,(R Z6274 u118 118),Z622,Z622⟩,⟨Z1873,(R Z7331 u83 83),Z1873,Z1873⟩,Z3236,Z5057⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6561 u98 98) u123 123),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z2162 u10 10),(R Z7487 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3521,Z5266⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5583,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1413,(R Z6877 u118 118),Z1413,Z1413⟩,⟨(R u112 Z2429 112),(R (R Z7726 u89 89) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3871⟩,⟨⟨(R u1 Z426 1),Z5871,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1601 96),(R (R Z7097 u83 83) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u50 Z2966 50),Z4967⟩,⟨⟨(R Z692 u10 10),(R Z6324 u77 77),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1946,(R Z7372 u118 118),Z1946,Z1946⟩,Z3323,Z5104⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z6686 u118 118),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R Z7520 u89 89) u123 123),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3613,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5420,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R Z6739 u99 99),Z1167,Z1167⟩,⟨(R u112 Z2286 112),Z7565,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3675⟩,⟨⟨Z281,Z5679,Z281,Z281⟩,⟨Z1466,(R Z6950 u99 99),Z1466,Z1466⟩,⟨(R u112 Z2483 112),(R Z7753 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4787⟩,⟨⟨Z518,(R Z6066 u99 99),Z518,Z518⟩,⟨(R u96 Z1650 96),Z7151,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3105,Z4997⟩,⟨⟨(R Z771 u77 77),(R (R Z6414 u83 83) u99 99),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z2030,(R (R (R Z7418 u77 77) u83 83) u118 118),Z2030,Z2030⟩,Z3399,Z5195⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5501,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1242 96),(R Z6804 u123 123),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2345 u77 77),(R (R Z7613 u83 83) u118 118),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3760⟩,⟨⟨Z320,Z5731,Z320,Z320⟩,⟨(R u32 Z1530 32),(R Z6998 u98 98),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R (R Z7789 u99 99) u118 118) u123 123),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4923⟩,⟨⟨(R Z560 u67 67),(R Z6136 u99 99),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u50 Z1731 50),Z7313,(R u50 Z1731 50),(R u50 Z1731 50)⟩,Z3175,Z5030⟩,⟨⟨(R u50 Z896 50),(R Z6522 u89 89),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z2084,(R (R Z7454 u77 77) u99 99),Z2084,Z2084⟩,Z3455,Z5230⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5545,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1362,(R (R Z6846 u98 98) u123 123),Z1362,Z1362⟩,⟨(R u112 Z2389 112),(R (R (R Z7703 u89 89) u99 99) u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3832⟩,⟨⟨Z380,Z5813,Z380,Z380⟩,⟨(R u32 Z1573 32),(R Z7075 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2865 u52 52),(R (R Z7843 u118 118) u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4940⟩,⟨⟨Z632,(R Z6294 u77 77),Z632,Z632⟩,⟨Z1899,(R (R Z7348 u89 89) u118 118),Z1899,Z1899⟩,(R u48 (R u32 Z3274 32) 48),Z5064⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6598 u99 99),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u74 Z2178 74),(R (R Z7492 u83 83) u99 99),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3530,Z5270⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5603,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1420 32),(R Z6896 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2435 112),(R (R Z7734 u98 98) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3876⟩,⟨⟨(R u74 Z486 74),Z5954,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1605 96),(R (R Z7103 u83 83) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2993 u114 114) u121 121),Z4971⟩,⟨⟨(R Z697 u10 10),(R Z6338 u77 77),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1971 u98 98) u118 118),Z7380,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,Z3327,Z5137⟩,⟨⟨(R u21 Z1102 21),(R Z6704 u123 123),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2242,(R Z7524 u98 98),Z2242,Z2242⟩,Z3617,Z5330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5427,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1199 u83 83) u119 119),(R Z6766 u83 83),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2313,(R (R (R Z7588 u83 83) u98 98) u99 99),Z2313,Z2313⟩,Z3701⟩,⟨⟨Z288,Z5704,Z288,Z288⟩,⟨(R u21 Z1484 21),Z6958,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7762 u98 98) u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z4818⟩,⟨⟨Z533,(R Z6088 u119 119),Z533,Z533⟩,⟨(R u96 Z1654 96),(R Z7169 u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3121,Z5002⟩,⟨⟨Z775,(R (R Z6432 u83 83) u118 118),Z775,Z775⟩,⟨(R u48 Z2039 48),(R (R (R Z7434 u77 77) u89 89) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3430,Z5199⟩⟩,⟨⟨⟨Z153,Z5521,Z153,Z153⟩,⟨(R (R Z1278 u17 17) u57 57),(R (R Z6813 u83 83) u118 118),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2351 48),(R (R Z7626 u83 83) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3764⟩,⟨⟨(R Z347 u67 67),Z5744,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1534 32),(R Z7006 u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2748,(R Z7798 u118 118),Z2748,Z2748⟩,Z4927⟩,⟨⟨Z565,(R Z6156 u119 119),Z565,Z565⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7318 u123 123),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z3184,Z5035⟩,⟨⟨(R u50 Z901 50),(R (R Z6528 u89 89) u123 123),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z2110,(R (R Z7463 u77 77) u118 118),Z2110,Z2110⟩,Z3500,Z5249⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5561,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1375,(R (R Z6851 u99 99) u118 118),Z1375,Z1375⟩,⟨(R u48 Z2404 48),(R Z7709 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3859⟩,⟨⟨Z404,Z5837,Z404,Z404⟩,⟨(R u32 Z1577 32),(R Z7086 u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u50 Z2957 50),Z4944⟩,⟨⟨Z638,(R (R Z6308 u77 77) u89 89),Z638,Z638⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7355 u98 98),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u112 (R u96 Z3300 96) 112),Z5072⟩,⟨⟨(R u116 Z1028 116),Z6620,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2203,(R Z7500 u83 83),Z2203,Z2203⟩,Z3557,Z5275⟩⟩,⟨⟨⟨Z261,Z5624,Z261,Z261⟩,⟨(R u32 Z1431 32),(R Z6922 u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z7739 u98 98) u99 99) u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3880⟩,⟨⟨(R u74 Z492 74),(R Z5990 u98 98),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1624,(R Z7121 u89 89),Z1624,Z1624⟩,(R Z2998 u114 114),Z4976⟩,⟨⟨Z724,(R Z6348 u77 77),Z724,Z724⟩,⟨Z1977,(R Z7395 u123 123),Z1977,Z1977⟩,Z3335,Z5145⟩,⟨⟨Z1138,Z6717,Z1138,Z1138⟩,⟨(R u48 Z2253 48),(R (R Z7529 u98 98) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3639,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5456,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1216 32),(R Z6786 u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2319,(R (R (R Z7593 u83 83) u98 98) u119 119),Z2319,Z2319⟩,Z3708⟩,⟨⟨(R Z295 u66 66),Z5711,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6984 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7767 u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z4900⟩,⟨⟨Z539,Z6100,Z539,Z539⟩,⟨(R u96 Z1658 96),(R Z7300 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3141,Z5013⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6444 u83 83) u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2048 48),(R (R (R Z7444 u77 77) u98 98) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3439,Z5208⟩⟩,⟨⟨⟨Z158,Z5537,Z158,Z158⟩,⟨Z1316,(R Z6832 u89 89),Z1316,Z1316⟩,⟨(R u48 Z2361 48),(R (R (R Z7692 u89 89) u98 98) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3824⟩,⟨⟨Z353,Z5751,Z353,Z353⟩,⟨(R u96 Z1548 96),(R (R Z7029 u118 118) u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2754,(R Z7811 u118 118),Z2754,Z2754⟩,Z4931⟩,⟨⟨(R u74 Z593 74),(R Z6244 u83 83),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1844 u52 52),(R (R Z7327 u83 83) u118 118),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3222,Z5046⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6550 u98 98) u118 118),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z2136,(R (R Z7480 u77 77) u118 118),Z2136,Z2136⟩,Z3506,Z5259⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5565,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1380,(R Z6864 u118 118),Z1380,Z1380⟩,⟨(R u48 Z2408 48),(R (R Z7716 u89 89) u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3864⟩,⟨⟨(R u1 Z420 1),Z5862,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1581 32),(R Z7091 u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2962,Z4948⟩,⟨⟨Z644,(R (R Z6314 u77 77) u99 99),Z644,Z644⟩,⟨Z1931,(R (R Z7360 u98 98) u123 123),Z1931,Z1931⟩,Z3319,Z5083⟩,⟨⟨(R u21 Z1044 21),(R (R Z6676 u118 118) u119 119),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2209,(R Z7515 u89 89),Z2209,Z2209⟩,Z3564,Z5298⟩⟩,⟨⟨⟨Z265,Z5655,Z265,Z265⟩,⟨(R u96 Z1445 96),(R (R Z6933 u77 77) u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2473 112),(R (R Z7744 u98 98) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4756⟩,⟨⟨(R u74 Z501 74),Z6032,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1636 32),(R (R Z7132 u98 98) u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z3018,Z4983⟩,⟨⟨Z740,Z6369,Z740,Z740⟩,⟨Z1996,(R (R Z7402 u77 77) u99 99),Z1996,Z1996⟩,Z3375,Z5183⟩,⟨⟨(R Z1147 u118 118),(R Z6722 u99 99),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2260 48),(R (R Z7537 u99 99) u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3651,Z5365⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19717 ok19717)
