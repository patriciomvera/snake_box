import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14847 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 1107993268392067122) (lf 1122313) (lf 1122313)) (lf 114912858267791) (lf 3482023) (lf 108861181181966)) (node (node (lf 990895282853224588) (lf 9224471030620763357266) (lf 990895282853224588) (lf 990895282853224588)) (lf 138003407855771) (lf 127554154201130) (lf 111055640870932)) (node (lf 1071961176731410574) (lf 7852679219) (lf 9002920909869565952008) (lf 10335109146)) (node (lf 1515681) (lf 3260709) (lf 9003056020057410568204) (lf 882796790993469478))) (node (node (node (lf 42334217707533) (lf 1126010965704917042) (lf 42334217707533) (lf 42334217707533)) (lf 7718232147) (lf 7600833256674315042832) (lf 137448483930126)) (node (lf 160532187643941) (lf 6376054863) (lf 630578717978099720) (lf 945864778902454292)) (node (lf 64324987412501) (lf 13798732086666477846614) (lf 8781289767206029213708) (lf 107762474844186)) (node (lf 179225630408775) (lf 3326259) (lf 1071934784021889038) (lf 9076680881059448520742))) (node (node (node (lf 13892722831) (lf 1108016358136594482) (lf 13892722831) (lf 13892722831)) (lf 9003002018649834406084) (lf 88519813251080) (lf 1107970178647539732)) (node (lf 31338833174537) (lf 1712289) (lf 1071931485487005704) (lf 1098993765584617492)) (node (lf 67623924949035) (lf 9445881518900173848766) (lf 7231817308207136849932) (lf 137449289236506)) (node (lf 110514274869385) (lf 3293511) (lf 7305649321597894688782) (lf 130849266090026))) (node (node (node (lf 12215107736) (lf 9076843030437243453514) (lf 12215107736) (lf 12215107736)) (lf 14564384921) (lf 1107974028549603342) (lf 1098969576328445972)) (node (lf 33538124898317) (lf 1621361843598065704) (lf 909801896485994504) (lf 738675004102967322)) (node (lf 4228341815) (lf 3326221) (lf 1098955282677317644) (lf 882795691481907236)) (node (lf 119860593524939) (lf 3514795) (lf 891790796242960398) (lf 14093533226)))) (node (node (node (node (lf 110512261243017) (lf 1044943972181000242) (lf 110512261243017) (lf 110512261243017)) (lf 8781587041621250719886) (lf 3211639) (lf 8781559984283183562766)) (node (node (lf 14966579343) (lf 9224480056511715786868) (lf 14966579343) (lf 14966579343)) (lf 6241869901) (lf 111059332055090) (lf 130849266090004)) (node (lf 7583703057) (lf 8255332435) (lf 9224317867551502254088) (lf 882790193923768346)) (node (lf 1459212463857270853) (lf 3211559) (lf 9003083041655174840332) (lf 882796790993535014))) (node (node (node (lf 1207006484530167821) (lf 1098993765584617522) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 14363033811) (lf 7600842268271616311320) (lf 9076897040647423164430)) (node (lf 12081004709) (lf 14967070927) (lf 9076428662987640897544) (lf 1107994367903711252)) (node (lf 1499191) (lf 2056315) (lf 747674506507747340) (lf 8781541976481743814682)) (node (lf 117661570236615) (lf 3408193) (lf 6051225688587089690638) (lf 9076707902657212792870))) (node (node (node (lf 82209907429036952849055752) (lf 1126035154961088562) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 119311441748167) (lf 1044923633363648520) (lf 90163309215764)) (node (lf 92919941079177) (lf 1958121) (lf 693629112761401352) (lf 1071984262045827092)) (node (lf 104466222637210) (lf 2105597) (lf 84671790792716) (lf 9224470999834437779482)) (node (lf 114912455598217) (lf 3244363) (lf 747675606287958030) (lf 909834881834975274))) (node (node (node (lf 12416393353) (lf 9003083075740035301450) (lf 12416393353) (lf 12416393353)) (lf 1794139) (lf 3355713556) (lf 107756703268884)) (node (lf 96768634421388) (lf 8255266891) (lf 1071931485487251464) (lf 9224110711864247484442)) (node (lf 17114325179) (lf 3326223) (lf 909804095509250060) (lf 1107975676205875236)) (node (lf 121509793849541) (lf 3228003) (lf 9529868302) (lf 1071984262045827114)))) (node (node (node (node (lf 109962438312073) (lf 1107994367903711282) (lf 109962438312073) (lf 109962438312073)) (lf 14027448525) (lf 3219847) (lf 8560235084195285319694)) (node (lf 270353) (lf 6241820701) (lf 891820489163980868) (lf 891820483057057812)) (node (lf 3959873587) (lf 13724936103172250681396) (lf 5682236762817187397644) (lf 1044919782925025306)) (node (lf 116561924391109) (lf 3326247) (lf 78068144308238) (lf 11140481062))) (node (node (node (lf 25840603766799) (lf 1099005860212703282) (lf 25840603766799) (lf 25840603766799)) (lf 46734814781461) (lf 8043618171436002656284) (lf 882790193923571732)) (node (lf 161631833489447) (lf 17114587295) (lf 693629111150739464) (lf 13556596756)) (node (lf 3825655849) (lf 139654890217690) (lf 909804095509004300) (lf 8781596019677272358938)) (node (lf 57729259987013) (lf 3178821) (lf 7231817309306648477710) (lf 9224443984833743274022))) (node (node (node (lf 679957) (lf 130855037943876) (lf 679957) (lf 679957)) (lf 135804116164807) (lf 88520215658510) (lf 91262283989012)) (node (lf 1342130966160048171) (lf 2023663) (lf 7453232278088559411208) (lf 16375513108)) (node (lf 4094074909) (lf 3350935) (lf 9002749775282748817420) (lf 7453232293481722200100)) (node (lf 7969930299079227113608) (lf 3539285) (lf 78068681359374) (lf 1107993268392067114))) (node (node (node (lf 3959660571) (lf 9224471026222716846154) (lf 3959660571) (lf 3959660571)) (lf 121510733439179) (lf 111061479538708) (lf 127550328487956)) (node (lf 34637770743847) (lf 62129856929871) (lf 9002893888271801679880) (lf 91269800181786)) (node (lf 96718788214909369626001440) (lf 3473693) (lf 1107962482066341900) (lf 9224281854147646013476)) (node (lf 44535523139655) (lf 3178857) (lf 1125977980355887118) (lf 1108016358136594474)))) (node (node (node (node (lf 1269903) (lf 13556596786) (lf 1269903) (lf 1269903)) (lf 14027399313) (lf 3383707) (lf 8781695092272004923406)) (node (lf 1319057) (lf 16980353237) (lf 945866983227408458) (lf 1071964470836232212)) (node (lf 1482805) (lf 136355885252788) (lf 7453124193896525578252) (lf 1107970178647736346)) (node (lf 14228750533) (lf 3244331) (lf 909805195020632078) (lf 1125991174495420454))) (node (node (node (lf 1215997190170869775) (lf 16375513138) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 134704738771155) (lf 7600878308063751618604) (lf 1044919782924828692)) (node (lf 26940786663461) (lf 1826977) (lf 891787497707831304) (lf 1126010965704917012)) (node (lf 12416622761) (lf 1153060609606779068) (lf 1071933684510261260) (lf 9224416956638909235226)) (node (lf 57730333745221) (lf 3342661) (lf 9002704740385986658318) (lf 111055640870954))) (node (node (node (lf 1946361877) (lf 9224317901636362715206) (lf 1946361877) (lf 1946361877)) (lf 8120901657) (lf 909805195020738574) (lf 909818389160312852)) (node (lf 26941055131685) (lf 2023591) (lf 945830694041763848) (lf 1126030756914511892)) (node (lf 12685058221) (lf 3178761) (lf 9076545758776975998988) (lf 891802890870800420)) (node (lf 1486246156383649867) (lf 3318163) (lf 9529802766) (lf 1071967769371164714))) (node (node (node (lf 6107389979) (lf 9224416987425234813010) (lf 6107389979) (lf 6107389979)) (lf 138003676356819) (lf 10805788698) (lf 135247849406484)) (node (lf 61026049810447) (lf 13577380161131920359472) (lf 9002902895471056437256) (lf 84665751126042)) (node (lf 1564833) (lf 3522847) (lf 8560235083095773691916) (lf 9224317882944665042980)) (node (lf 61028197523471) (lf 3211631) (lf 8781532962685419290638) (lf 945863679390810162))))) (node (node (node (node (node (lf 1188989886728896521) (lf 1126007667169984562) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 131406606491851) (lf 3539313) (lf 7748542316153569624078)) (node (node (lf 1302559) (lf 9224480037820018114642) (lf 1302559) (lf 1302559)) (lf 8191345281055680184474) (lf 108862456250418) (lf 115454224252948)) (node (lf 1071961176664227982) (lf 8255365235) (lf 9076707886164538376200) (lf 1071941381091835930)) (node (lf 1450145) (lf 3309861) (lf 9076842996352382992396) (lf 909818389160345638))) (node (node (node (lf 42334217805837) (lf 1044950569250865202) (lf 42334217805837) (lf 42334217805837)) (lf 7718264915) (lf 7379481334988652527632) (lf 9003083042754686468110)) (node (lf 160532187676709) (lf 8523604047) (lf 7305541231908302716936) (lf 1044943972181000212)) (node (lf 64324987297813) (lf 13798732086666477846582) (lf 9076437672385918910476) (lf 8781532969282489057306)) (node (lf 179226167279687) (lf 3391797) (lf 1098956382188765198) (lf 8560199068592405823526))) (node (node (node (lf 927837191354318991) (lf 1126030756914511922) (lf 927837191354318991) (lf 927837191354318991)) (lf 1098999269854716114) (lf 882794046778015752) (lf 1125984577425457172)) (node (lf 57727112241161) (lf 9445732885817342951584) (lf 1098953083653881864) (lf 1108000964973576212)) (node (lf 67623924949019) (lf 1056895) (lf 7305604284502109274124) (lf 9076870025646728658970)) (node (lf 114912455614601) (lf 3342663) (lf 7453223274187839537166) (lf 134148203626538))) (node (node (node (lf 14362591384) (lf 130855440597066) (lf 14362591384) (lf 14362591384)) (lf 14564368585) (lf 88521021014036) (lf 1107976775717404692)) (node (lf 11068316686594672459788) (lf 8255299691) (lf 945830694041829384) (lf 738675004639838234)) (node (lf 4228341791) (lf 3211535) (lf 1107962482066276364) (lf 909817289648783396)) (node (lf 1679437) (lf 3539297) (lf 909805195020877838) (lf 1071972167417741354)))) (node (node (node (node (lf 92369178460297) (lf 13288128562) (lf 92369178460297) (lf 92369178460297)) (lf 8781650092016033906830) (lf 3252619) (lf 9002920913168100835342)) (node (lf 8191210140627843104910) (lf 6241869853) (lf 127554154201138) (lf 134148203626516)) (node (lf 11879686313) (lf 8255332403) (lf 9003083039456151584776) (lf 891797393312727066)) (node (lf 178125984563269) (lf 3227943) (lf 9076870017950147264524) (lf 891803990382493734))) (node (node (node (lf 13758734477) (lf 1108000964973576242) (lf 13758734477) (lf 13758734477)) (lf 14631469267) (lf 6862900449926877265948) (lf 9224480000436622770190)) (node (lf 1368103) (lf 14967070879) (lf 639585915219591176) (lf 1126008766681628692)) (node (lf 65424633258023) (lf 69827377979499) (lf 76968632680460) (lf 9076689881661633511450)) (node (lf 1646665) (lf 3506497) (lf 6125012664882062114830) (lf 9224281855247157641254))) (node (node (node (lf 6493974569610265067656) (lf 111063828348996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 14564384979) (lf 88520081440780) (lf 891802890870751252)) (node (lf 128104447402121) (lf 2023657) (lf 84671522357256) (lf 1108013059601661972)) (node (lf 137451705696443) (lf 3219847) (lf 9224065668171392303116) (lf 9224480007033692536858)) (node (lf 119310502109321) (lf 3293515) (lf 747675606824828942) (lf 13153894442))) (node (node (node (lf 972878685320454280) (lf 9076870052035007725642) (lf 972878685320454280) (lf 972878685320454280)) (lf 67626072694859) (lf 10804936724) (lf 108856349114388)) (node (lf 103365905588364) (lf 8255266859) (lf 1098953083654127624) (lf 747682203357724698)) (node (lf 12819292335) (lf 3457297) (lf 945832893065084940) (lf 1125990074983792676)) (node (lf 114912724033677) (lf 3260771) (lf 1071934784022134798) (lf 15972810794)))) (node (node (node (node (lf 1171597) (lf 1126008766681628722) (lf 1171597) (lf 1171597)) (lf 14027448521) (lf 3244411) (lf 115458251046926)) (node (lf 1319071) (lf 14832853205) (lf 1044942876494856260) (lf 909834881834975252)) (node (lf 7717969971) (lf 13724918087124272185396) (lf 6124958620587021942796) (lf 10335174682)) (node (lf 116561924391109) (lf 3522857) (lf 78068681179150) (lf 1071947978161668134))) (node (node (node (lf 43432789811215) (lf 1108013059601662002) (lf 43432789811215) (lf 43432789811215)) (lf 64327135043605) (lf 7379481342685233922078) (lf 891797393312530452)) (node (lf 161631833538599) (lf 106390194915959185433296928) (lf 74769609424904) (lf 1071967769371164692)) (node (lf 3825639465) (lf 1144052860663316666) (lf 945832893064839180) (lf 9224317877447106904090)) (node (lf 40136939708425) (lf 3195205) (lf 8559982882616152113166) (lf 9224480013630762303526))) (node (node (node (lf 417819) (lf 135253084520516) (lf 417819) (lf 417819)) (lf 14430134471) (lf 88520215838734) (lf 91262820859924)) (node (lf 1342130966965354539) (lf 1958087) (lf 74770146476040) (lf 16509747220)) (node (lf 12685107381) (lf 3482023) (lf 747674506776330252) (lf 8781397866791225835556)) (node (lf 8560262142083443769480) (lf 3359067) (lf 882783596853936142) (lf 1044943972181000234))) (node (node (node (lf 6107144219) (lf 9224480033421971603530) (lf 6107144219) (lf 6107144219)) (lf 138003542139091) (lf 115459526115348) (lf 344084)) (node (lf 25841409253391) (lf 13503521126143666798638) (lf 9076680864566774104072) (lf 8781397861293667696666)) (node (lf 1564861) (lf 3522845) (lf 1125976880844259340) (lf 8560235096289913225252)) (node (lf 61028197556295) (lf 3211625) (lf 7748515294555805351950) (lf 1126034055449444394)))) (node (node (node (node (lf 1663119) (lf 1071967769371164722) (lf 1663119) (lf 1663119)) (lf 1728595) (lf 3506559) (lf 9076842997451894620174)) (node (lf 1351717) (lf 14832803997) (lf 1044946175029739594) (lf 1107993268392067092)) (node (lf 33538661834789) (lf 2023543) (lf 7748272099076415275020) (lf 1125984577425653786)) (node (lf 1630279) (lf 3309867) (lf 945833992576466958) (lf 107763280150566))) (node (node (node (lf 1216014782356914191) (lf 16509747250) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 121510330785989) (lf 7600959373956556062766) (lf 10334978068)) (node (lf 31338833174565) (lf 1810649) (lf 909801896485748744) (lf 1044950569250865172)) (node (lf 12416622745) (lf 1153060609204125884) (lf 1098955282677137420) (lf 130852219371546)) (node (lf 57729259970569) (lf 3162439) (lf 9076491716680959082510) (lf 115454224252970))) (node (node (node (lf 3556974613) (lf 134153707094086) (lf 3556974613) (lf 3556974613)) (lf 14564384981) (lf 909815644944941070) (lf 945847186716147732)) (node (lf 26941055131661) (lf 1630375) (lf 1071931485487185928) (lf 1108019656671526932)) (node (lf 12685058205) (lf 3293449) (lf 9224119711366920847372) (lf 909817289648717860)) (node (lf 1486246157188956235) (lf 3375457) (lf 1071934784022069262) (lf 1098989367538040874))) (node (node (node (lf 981886983952629915) (lf 130855977467986) (lf 981886983952629915) (lf 981886983952629915)) (lf 122610245066907) (lf 10804936746) (lf 137447141097492)) (node (lf 61026049777679) (lf 7986913395) (lf 9076689871766028861448) (lf 882790193923702810)) (node (lf 1548465) (lf 3178789) (lf 115458116829196) (lf 9076870031144286797860)) (node (lf 100949364644900102929432590) (lf 3244399) (lf 9002893891570336563214) (lf 13153894450))))) (node (node (node (node (node (lf 1188989886728962057) (lf 909835981346619442) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 122609439662223) (lf 3178869) (lf 8560199055398266290190)) (node (node (lf 10551960982613844549658) (lf 137454926381166) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 9224371956933029609626) (lf 111055640870945) (lf 127550328553492)) (node (lf 3288703017) (lf 7986896979) (lf 115457848393736) (lf 1107970178647670810)) (node (lf 9445588753034933305504) (lf 3326245) (lf 130851279847436) (lf 11140415526))) (node (node (node (lf 1207006483456327693) (lf 14093533234) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 120410953392339) (lf 7600842263873569800208) (lf 9076870019049658892302)) (node (lf 11544101029) (lf 6375989279) (lf 7748263089678137262088) (lf 13288128532)) (node (lf 93091568025198314593337364) (lf 13798705064518622036022) (lf 693631310173995020) (lf 7453376403172240179226)) (node (lf 179226167328839) (lf 3391803) (lf 1107963581577723918) (lf 8781559997477323096102))) (node (node (node (lf 9346855575561) (lf 1108019656671526962) (lf 9346855575561) (lf 9346855575561)) (lf 1098999269854716100) (lf 891801246032773128) (lf 747687700647411732)) (node (lf 57727112224777) (lf 942187) (lf 1125974681820758024) (lf 1126015363751493652)) (node (lf 67623924883483) (lf 1056881) (lf 7748326142271943819276) (lf 9224443978236673507354)) (node (lf 119310502125705) (lf 3162443) (lf 90169483231246) (lf 135247849472042))) (node (node (node (lf 14362787992) (lf 134153975529546) (lf 14362787992) (lf 14362787992)) (lf 14564368537) (lf 10804871188) (lf 1125991174495322132)) (node (lf 103915460010125) (lf 7449960523) (lf 1044909887320375304) (lf 90170288537626)) (node (lf 4228309023) (lf 3244303) (lf 882782497342373900) (lf 945846087204618276)) (node (lf 42336231399437) (lf 3162467) (lf 945833992576712718) (lf 1108000964973576234)))) (node (node (node (node (lf 109961364504713) (lf 1071965570347876402) (lf 109961364504713) (lf 109961364504713)) (lf 7583965257) (lf 3277175) (lf 9076707889463073259534)) (node (lf 270367) (lf 6241820749) (lf 1318962) (lf 135247849472020)) (node (lf 3691421747) (lf 7718199347) (lf 9076897037348888281096) (lf 909811792090644506)) (node (lf 178126521434181) (lf 3260711) (lf 693632409685622798) (lf 909818389160411174))) (node (node (node (lf 918828892453732493) (lf 1126015363751493682) (lf 918828892453732493) (lf 918828892453732493)) (lf 14631485651) (lf 8043492070646436053020) (lf 84665214124052)) (node (lf 1324087980348211239) (lf 14967038159) (lf 639585917232857096) (lf 945866977925742612)) (node (lf 16577388711) (lf 69827243499579) (lf 76969169551372) (lf 8560235090792355086362)) (node (lf 44535120453701) (lf 3522881) (lf 693632410759413774) (lf 8781596026274342125606))) (node (node (node (lf 221205) (lf 9003056050843736145988) (lf 221205) (lf 221205)) (lf 122609976631495) (lf 76969169657868) (lf 945846087204503572)) (node (lf 128104447385737) (lf 1908935) (lf 9224065665972369047560) (lf 1126027458379579412)) (node (lf 4094124085) (lf 3252619) (lf 738667308058443788) (lf 747687700915863588)) (node (lf 128106595131529) (lf 3342667) (lf 7453232281387094294542) (lf 1071964470836232234))) (node (node (node (lf 1269787) (lf 9224444004624952574026) (lf 1269787) (lf 1269787)) (lf 67626072629275) (lf 8657453076) (lf 111055640805396)) (node (lf 103365704188044) (lf 7181262891) (lf 1107960283043086344) (lf 747682203894595610)) (node (lf 12819292319) (lf 3490065) (lf 9395650572) (lf 111061680865316)) (node (lf 990906280989769868) (lf 3309923) (lf 1098956382189010958) (lf 16778215466)))) (node (node (node (node (lf 1269901) (lf 945866977925742642) (lf 1269901) (lf 1269901)) (lf 14027448465) (lf 3342715) (lf 8781596013080202592270)) (node (lf 1319069) (lf 14832853197) (lf 909835987185123398) (lf 945863679390810132)) (node (lf 7718002739) (lf 139104664330421) (lf 639588116256112652) (lf 1071941381091901466)) (node (lf 13691846853) (lf 3162411) (lf 882783596853755918) (lf 1098969576328544294))) (node (node (node (lf 43433863553039) (lf 1126027458379579442) (lf 43433863553039) (lf 43433863553039)) (lf 102762974726248130400632852) (lf 8043618172535514284062) (lf 909811792090447892)) (node (lf 12282306727) (lf 1827033) (lf 74770146295816) (lf 1098989367538040852)) (node (lf 12416639157) (lf 138555311210682) (lf 1044912086343385100) (lf 127553684439066)) (node (lf 57729259986953) (lf 3227973) (lf 84671925010446) (lf 107756703334442))) (node (node (node (lf 679963) (lf 137452107808836) (lf 679963) (lf 679963)) (lf 16577650899) (lf 88520215904270) (lf 882796790993436692)) (node (lf 1342130966965370923) (lf 1958055) (lf 882780298319052808) (lf 16778215444)) (node (lf 12685107373) (lf 3514795) (lf 91268860657676) (lf 9076545771971115532324)) (node (lf 8560262142083443753096) (lf 3473755) (lf 909805195020812302) (lf 1044946171204288554))) (node (node (node (lf 3959676955) (lf 127557442535506) (lf 3959676955) (lf 3959676955)) (lf 121510733439131) (lf 2105364) (lf 130849266024468)) (node (lf 61026049810471) (lf 13503584176538449985582) (lf 7453376393276635529224) (lf 9076545766473557393434)) (node (lf 1564857) (lf 3408159) (lf 107761535320076) (lf 115459727441956)) (node (lf 43435743043599) (lf 3309929) (lf 8560172033800502018062) (lf 1126035154961088554)))) (node (node (node (node (lf 1663131) (lf 1098989367538040882) (lf 1663131) (lf 1663131)) (lf 6107603027) (lf 7600761199080276983824) (lf 9224416950041839468558)) (node (lf 29140078370853) (lf 6376087631) (lf 1108000965712068690) (lf 1126007667169984532)) (node (lf 29140480991253) (lf 66528440148023) (lf 8559928838321111941132) (lf 7305793443383040573466)) (node (lf 1468220762757857351) (lf 3326251) (lf 1044913185855012878) (lf 8781532975879558823974))) (node (node (node (lf 1216014783430656015) (lf 16778215474) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 134705007206611) (lf 88519813005320) (lf 1071941381091704852)) (node (lf 22542605918217) (lf 1810593) (lf 945830694041583624) (lf 14093533204)) (node (lf 12416524441) (lf 69827243729007) (lf 1125976880844013580) (lf 134150754304026)) (node (lf 114912455614661) (lf 3211591) (lf 9224065669270903930894) (lf 127550328553514))) (node (node (node (lf 3557007381) (lf 115462277578826) (lf 3557007381) (lf 3557007381)) (lf 14564384969) (lf 909805198712061966) (lf 11140382740)) (node (lf 33538124898341) (lf 1621361844068098088) (lf 1098953083654062088) (lf 1126034055449444372)) (node (lf 16980091061) (lf 3326217) (lf 76969169731596) (lf 11006197796)) (node (lf 1486246157188972619) (lf 3473761) (lf 1098956382188945422) (lf 1107996566926999594))) (node (node (node (lf 15944730714125) (lf 9076870056433054236754) (lf 15944730714125) (lf 15944730714125)) (lf 138003407855819) (lf 108862456250410) (lf 107756703334420)) (node (lf 855780697969049742) (lf 8255348851) (lf 9224263824355973709832) (lf 891797393312661530)) (node (lf 1548449) (lf 3195173) (lf 9076743917160580661260) (lf 9224443983734231646244)) (node (lf 114912858300615) (lf 3285391) (lf 9076680867865308987406) (lf 1071964470836232242))))) (node (node (node (node (node (lf 110511187435657) (lf 945864778902454322) (lf 110511187435657) (lf 110511187435657)) (lf 8191291231262545068174) (lf 3277173) (lf 111060204470286)) (node (node (lf 10671579279) (lf 9224480053213180903534) (lf 10671579279) (lf 10671579279)) (lf 6241869909) (lf 111061479538738) (lf 409620)) (node (lf 3288702993) (lf 7986896947) (lf 9076743914961557405704) (lf 1125984577425588250)) (node (lf 1613893) (lf 3162407) (lf 137448349712396) (lf 1071947978161602598))) (node (node (node (lf 1207006484530069517) (lf 1071972167417741362) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 119861130461395) (lf 7600959357463881646096) (lf 9224443971639603740686)) (node (lf 12080971941) (lf 14967070935) (lf 9002641686692668473352) (lf 1071965570347876372)) (node (lf 134153036562613) (lf 66528440393833) (lf 738667307118788620) (lf 7748524308352129875994)) (node (lf 13893181639) (lf 3350935) (lf 1125977980355641358) (lf 9002920926362240368678))) (node (node (node (lf 82209907429036952849072136) (lf 1126034055449444402) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1761367) (lf 909815644542287880) (lf 90162772344852)) (node (lf 89464347826477860678582280) (lf 23757471850) (lf 693629112224530440) (lf 15570108436)) (node (lf 94905178124558541550665754) (lf 2105599) (lf 8559982881516640485388) (lf 9076897047244492931098)) (node (lf 128107132035269) (lf 3195211) (lf 8781388847497343172622) (lf 137447141163050))) (node (node (node (lf 14362787998) (lf 137452510462026) (lf 14362787998) (lf 14362787998)) (lf 14564270233) (lf 17247322132) (lf 3355787284)) (node (lf 103365905588388) (lf 7449960491) (lf 9127215112) (lf 9076536759274302636058)) (node (lf 8523341879) (lf 3293455) (lf 891789696731332620) (lf 11006263332)) (node (lf 114912724082885) (lf 3195235) (lf 1044913185855258638) (lf 1126015363751493674)))) (node (node (node (node (lf 109962438246537) (lf 1098987168514752562) (lf 109962438246537) (lf 109962438246537)) (lf 7583965201) (lf 3187075) (lf 9224281842053018107918)) (node (lf 270365) (lf 8389369941) (lf 2105394) (lf 137447141163028)) (node (lf 7717953587) (lf 2007157) (lf 639588114242846732) (lf 945840589646479386)) (node (lf 178126521466949) (lf 3309863) (lf 747675606019375118) (lf 945847186716246054))) (node (node (node (lf 1171471) (lf 15570108466) (lf 1171471) (lf 1171471)) (lf 1744981) (lf 7600842270470639566876) (lf 84665750994964)) (node (lf 161631296618535) (lf 17114587351) (lf 9076437670186895654920) (lf 1044946171204288532)) (node (lf 1107989974287311014) (lf 114248139087094465260372026) (lf 891789696731086860) (lf 115459056353306)) (node (lf 48933166964805) (lf 3547567) (lf 693632411296284686) (lf 9076743931454231822374))) (node (node (node (lf 417813) (lf 9076843027138708570180) (lf 417813) (lf 417813)) (lf 14967038163) (lf 76974471397388) (lf 11006148628)) (node (lf 8560118009301034123400) (lf 1908903) (lf 747672308289945608) (lf 15972810772)) (node (lf 4094124077) (lf 3318163) (lf 7748371178268217606156) (lf 747687701452734500)) (node (lf 8560262142083443769540) (lf 3457359) (lf 7748380186566983991310) (lf 1098986069003108394))) (node (node (node (lf 2080612379) (lf 9076897073632771997770) (lf 2080612379) (lf 2080612379)) (lf 104576584825608357357961242) (lf 108862456250388) (lf 115454224187412)) (node (lf 1433647) (lf 1957999) (lf 1125974681821003784) (lf 7305658335394219212826)) (node (lf 17114325151) (lf 3522833) (lf 1098955282677383180) (lf 9076707901557701165092)) (node (lf 1695823) (lf 3342691) (lf 1107963581577969678) (lf 1099009158747635754)))) (node (node (node (node (lf 1663117) (lf 1044946171204288562) (lf 1663117) (lf 1663117)) (lf 14027432137) (lf 3416479) (lf 9224317870850037137422)) (node (lf 1319065) (lf 14832804045) (lf 1044943976006484038) (lf 13153894420)) (node (lf 11289920815357227335731) (lf 138555110105300) (lf 7231763265011608305676) (lf 1098962979258777626)) (node (lf 14228717765) (lf 3195179) (lf 891790796242714638) (lf 1107976775717503014))) (node (node (node (lf 43433863667727) (lf 15972810802) (lf 43433863667727) (lf 43433863667727)) (lf 119311307530437) (lf 7600959365160463040542) (lf 945840589646282772)) (node (lf 1384489) (lf 1827025) (lf 882780298318872584) (lf 1107996566926999572)) (node (lf 12416639129) (lf 139654822838458) (lf 9395404812) (lf 8781695098869074690074)) (node (lf 57729796874309) (lf 3293509) (lf 8781343811501069385742) (lf 108856349179946))) (node (node (node (lf 679987) (lf 9003083072441500418116) (lf 679987) (lf 679987)) (lf 5973385289) (lf 882794047180668942) (lf 891803990382395412)) (node (lf 1417261) (lf 2023623) (lf 909801896485928968) (lf 1108016358136594452)) (node (lf 16980091067) (lf 3547567) (lf 9002758782482003574796) (lf 90163309264932)) (node (lf 1663051) (lf 3539291) (lf 945833992576647182) (lf 13556596778))) (node (node (node (lf 6107160603) (lf 9076843034835289964626) (lf 6107160603) (lf 6107160603)) (lf 122610245066955) (lf 88521021210650) (lf 134148203560980)) (node (lf 34637770743823) (lf 13577380161132323012656) (lf 7748524298456525225992) (lf 9224119719063502241818)) (node (lf 1564849) (lf 3490079) (lf 9224281840953506480140) (lf 8781596025174830497828)) (node (lf 61028197556239) (lf 3342697) (lf 107761669537806) (lf 909834881834975282)))) (node (node (node (node (lf 111061010333836) (lf 1107996566926999602) (lf 111061010333836) (lf 111061010333836)) (lf 6107619411) (lf 7379409277394614468624) (lf 135249460641806)) (node (lf 160531650773029) (lf 6376087583) (lf 630578715964833800) (lf 909835981346619412)) (node (lf 64324987412517) (lf 69826975031351) (lf 78074720927756) (lf 8560172040397571784730)) (node (lf 1468220762757857351) (lf 3506477) (lf 9529622542) (lf 9002893904764476096550))) (node (node (node (lf 1216014783430770703) (lf 1099009158747635762) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 134704470319301) (lf 88519813185544) (lf 1098962979258581012)) (node (lf 57727112241189) (lf 1777825) (lf 9126969352) (lf 1071972167417741332)) (node (lf 32439015923739) (lf 115457138711704186097745982) (lf 693631311784656908) (lf 135250265948186)) (node (lf 119310502125765) (lf 3227975) (lf 738668407570071566) (lf 409642))) (node (node (node (lf 5704687637) (lf 9003056054142271029322) (lf 5704687637) (lf 5704687637)) (lf 16711885015) (lf 1044923633766301710) (lf 1071947978161569812)) (node (lf 24741897609229) (lf 1621357445551554600) (lf 891787497708077064) (lf 1126035154961088532)) (node (lf 16980091053) (lf 3293453) (lf 945832893065019404) (lf 1071946878649974820)) (node (lf 120410416455883) (lf 3490145) (lf 882783596854001678) (lf 1126010965704917034))) (node (node (node (lf 85837127663781805736280084) (lf 9224444009022999085138) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 120410684874907) (lf 115459526115370) (lf 108856349179924)) (node (lf 1071953480082833550) (lf 7852679251) (lf 111059801817096) (lf 945840589646413850)) (node (lf 1515697) (lf 3227941) (lf 9224317869750525509644) (lf 91262820892710)) (node (lf 131405666967755) (lf 3457393) (lf 9224254820455253835790) (lf 1098986069003108402))))))
set_option maxRecDepth 524288 in
private def p14847 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6c42134321864e0c824abc27f1135255617380d092a70e640d0439d873a0352192c2fb0649254607d80ae881b03d405743eb87620632191c323081a0faa4a7c2ed117d25361f383dd05c100d607a8034920722740a288a101a90dee06f837a857706c415d48e391c6068215dc9030341090e15d82b504ca0984121428585260a12004c009027a01aa16ec32705b9252e0f981d89293013c34c48ff81e623fa4a3c12b016125161238943845e08a24a0c28104590fce06b83f2927f177c02985b082ff05ec0bf8126927b0a0444d4135827604d404580608b6716cc02985e6815b04ac0564311864e0c42456c0d101ae22b405248ff91fe029406b80349277014433f4939809e1a5249bc89d058e0f241cc8356871b10341c6493583ea0762499c3c903b5033e09c80ce916f22dc1e6493184d2226a19dc269045a091c20c4337845e08aa0abc3370662055c19d492f82ba0cea1abc1f506ad24b60278532869b0d341bf435786ae0682495c24f045924a644e82c707920edc0ed892784d208ac492c22f031d248e11f8196811b0a7c0464921850208aa48fc2471209247613982790585246e12e822882e70cd419d81730681246611d822a922f08fc114421d913a0b1c1e483b70439245616381f511e9244e0f988be9223014433e490f86ce0e6a474c361077122de1a880d0912b02f404f488391d21062415c0f901a1106e1088194833b06ac0ce441983e606921bbc05700a2194a0b8c37702e1105e13481dc882303cc059440f80a214b2203c8e90345101645881d8880306ac117819687ff227407988a101a108760c7821d03b50d5607980d0867f0d5419f43fd836a068a1fdc0510d110fce05b80a486270c9c18943f183ea22dc0ec43e18366068a1ecc0510c910ebe062809e874f057c19d415582aa03aa1aac35508350d5e0ec83438356078c0ca42f783ea0692159c2f707fe0aca046c08d06ad01fe047807e867f0d0c19f40498122012217bc34505ed0dce1d7837286ef0f841bb43a1874e0e821b0c3a706c10d761d3835c86bf0f641af435b87b20d6a1e7c401079d0e9620b83a487a710641e943ed87fa101a1eec41107e50f6e2078404875b103c1f842c787da0b1a159c3dd05650eae1ed82b282e30eac0b84349867a0b8c17a4085811a0212023c091008d0be61a282f880970264025434785da076a035c09700d50cee1a4833a86830d1c1a0408b8126022a19cc34906710ea60b882b307520eb2105c2e905d61f5a104c20904162124186888284170c24185882a84130c141838303105905de163889507f5040e10582b7041103fe07f81770205243617281d892170684484c3bd06f90dee1bd809e87cb0f9416348a7869e077413488a70459241e17288a8914f091c453490584d208b245ac8b503b9239647281a09207238c0c54369874e0da21c5c38b01650d9e1ec8366864b0c9c1924901818602c2206c3fd081923fe05b838891fb226446f48fb834a23e61de839691ef07d4477443781460dee163843706f5102e20583fa865f0b8c181833d065d0ece44783b2913f0ec40c7441385d209b40ee432f865e227c20948f58732069220ac08700cd0e761ce832f074e10521f5c3eb058d23ce17581450606228a478c8c901610fe620883f891df235405948ed919202ca1f7c3ef058d0f9e1f382c6914b06c40c54427858e22940d043798062109a10bc217052a0b0a040c09501010d5e042826f06ae0de20c9c1ed032510ee21d818c86db0f841b648eb84a6018a0eac2cd03a90dae0a280d286a70d4c1b5435786ae0f5a204c411081107360e6819486df0d5c1b748e9914a0b1a45fc2c7117e076221dc43b013d0ffe1a983fe87270d5c1c948e7834623960c688e3915e0eea17cc109041e0be245ec89901a5225e46d80b088770e0c1dbc3d9076d0ec616383b1086f103c1f2443383ca22f21f1c0af00060e1c1acc40f06b10f7e09180a2848708a414141df84c6090a019c21305520f7c01982c303be098c0cc43df85260a540cc4035858e225c068403384260f7c1614031806200d40198432806310dc018843a87bf06fc10343a986ae0f8a1aac35507be0aca1d1c1710746105c1d4446782ee05cc075446585da19ca0c2c46508ce06121b1c36308220f1a1c4c2c7071202ba470c03f06ca0efa1e0c88f078d0e2e01f838b06cb102c1b2439987b20f021a6c34d0731237e07980d491bb028446dc8c3070d0d461a8839c91b30bb40ee88bb9176035246bc0b307230d441c848d5872206941a883c291a710441b148d184a6019a454c8a9058d0f2620583c8870b0d441c248cf81462336461839491170b9c44548cb81ea0342464c2c707130e2420883e6918f03ec05948c583620682461c40f06f523061a781da917f22541e448a987da0f2c0ee43e987d222a245ec1db1162062a45dc39b07970f641e5434f87960b1c1a783ec917307cc0ee88b7834a22d61de83c69167076c0c788b1878a22be20783b0915b02dc05748ab825202ca1a5c39706960e24057407d80fa00a2454c2fb058d229e16381a5114b0f9c1dec41107790e661cc80d291470b1c44b80d49143102c1cc489f869a22761f482c69137094c116488b9116226616388978732225620583e8912702cc448c397111f10441c4488d81ea0b9c06a488b81ea0352119c233031d) (q (ReplayFast.packedGroup 6 0x6040bc825501de075c10381f5048e0264006817d03060054015804f087a112c0c2804505da008c1f840ef832e107400e80ee883b05f40bc822513b10a0e027845081df013c238409580ae013c23940238132025421080230839039e18188c6806f110c01b84908057039c23b80fd059e03bc4ba82830056116c223849b092612541fa805709310a0e23b80e7059e25d4229843f0902124c22a402b82fa060c1768283012e024c031824708ee039c07e82cf01de25d415f82b905820fd410381d308de00ac491824480570afc4ba82c1059e0fd40e980970126018c12382450056065a122c2bf0582074c221803108c2117c22b8307080d00ae15f82bd048a00ac0ca446f809e11ba22ac47d07ea015c23f444185da0342077c0d70126025c23d848708aa0bb40318247088203bc0688397077a122c17b8482891705f40c1849688831154073847712ea11040be8183059e122c2498483092f0fd41414493857e0ae4160819b036a081c0e9803088ef0604049817d030605e404b806100c604bc12a8283850603aa1fbc32707ed110e01b8493036a110a235c35508932244208402b82fa060c01580ea85070ae415e80150505039e0be818301cd10b6173882a884703cc4ac42838506276a0e7c22500dd032e00580cb039d00c604c80930061107e07980ae86e30dc41bcc05308590dc6235804d08ed00de1b884490366125a018c03106f2108c01b841e86f30264049837893b705f40bc806f002a05224ecc14900dd275e0d888e693ab0794459426184c20994114416d82da01924e9c255128102060ad80808537056c14d423d847a08aa1a4c3f906912746149825b054e0b0a10bc217032d076e0f281da842f066410b822a939f0aa416149af809e194246bc0f301f61f021a2c0f511ae2692048c34501210f463f583d0910f221c4d7432185f60c821b5c2eb06d52206186888092db0bac4b649cd803a1baa0afc10b02be03aa4e5c3b3037527260958410938f189c172860e938b0b941748842887702fc21d48c7867a0e72442c2ed05ca1f020b7c16f06811f5e09588c687a30f443eb455583ca1552105c9c304161fb2431c86310cf0ba4172888490c7219c171886293870bac17688668287050c3f649c181f203523d7c307061a1eba4dfc12b10f922b607a88ac8fcf1f9c18587ba910f0c1c1858886937b1f1418187c682d305a41a049bb835606a24dcc68f06061a3236fc30706161b7a4dbc667060e19e24dac5ef060617c23cbc79906061e5a4d9c71913630c0c38d49af90820c0c421415382a6049a1e8c2e710c50dce1b983d0840b081410082c2935b0b940fb88a88fd70b9417687ea93070b9416348b58612204a222c0bf01ea1112458c1f5116a0bda452c8b1114914ee05f8982888b11144b04403935a0f921c9c11d0a75031e0638393080526b645788a491030c04185888091c706cc47149ab90460c2c43c497b906e0b9c3df48e391c625ea4d4c5e50616185a4d3c309061a17c24c8c2a90509181e4c88606934b0b9c1f74999932e2664304499785ca265a4d1c26d118126862cb804f0bc12676114899d0459267e02785989317262c2d1811d0bd9267614982449337013c255499985ce17524cbc2ed0bb522360a2888c932b06cc0c6499385da07724c8c2ed0bb10e361c68324931f16641768590931b06cc473498b823e048c2c945a980a616a24c4c247080d18861748620930f06c41f549338c420ba430343b592660ed24c2c14101a52596028859285670bb447f409181220aca1b1c2e506c50e76175839c86230bec188431385f60c4a133c2ed03b100261338008863b0c7417041bb8376063223cc1f901f623ba01ac2e70069118e1718964886b223c08880b288630954116410184a208b207ec18302f203f416a81008567042410782b2885b013c231442b847e08aa037c093012a01ec0378478819b0334052407383ee03e445b406f80e601e4037407380de024c04a842d00e610aa216c07700df01bc0388093012a01d4216406f812610d404a806f0861260e06f809e880f06c420348eb8276236e132806a85e703e417382f286c707dc07d8362869b0b141a642b585ce0b1a0eac2b5056e07540d4444591b6027a1fac093012e23aa1b8c1bb036211120bdc1bb064e06341fa82e081db0a4c153837081d303a40bd80ec918b07e4462494b85ca252a1fac3b707e926064c0880d901a07dc0fc8804901b206c0fa880c930317ac2f081f30bc5085e1538216880b0794202818e85370a6c0404139815204e4052497f8376062a4bec0c9014a0564053497b8366062a12ec27d0459085e12e821692f307dc0ee497783ee0d8e0ee8363007d25d604c80970192002a18ec88f077a068c18e80b092e7095411443f781860b841fb80b0923b09f41154295852a0a5c115447588ea247210bc475042d00ce23a8032858711d416148f991f206820bbc17705e90d361a680a292e3035c45e4371844a0a0a1a9c35306e109ae13588c092df030c057496d828a03524b5c141114525a618182c692cf079445f496586920c0c0bb448f9192231a23ac475009e123a008c0c900210f6e1ed83e492c7050406a48bb917607624b0c0bf015d257e06480a492bb037c1ef495b85f60b1a45bc2ed116d256605f809f11b602ba1fbc39107ed22de45b81d8884f) (ReplayFast.packedGroup 6 0x122e0f98966871705041c54483809e18b223ec0530e0d11ee06f8498881b1f7407a886a87170c2c206437581be15b204ec09d11e10ce6175890286331c3418bc04d0d010ab637c8277809a199a03ec07d0d1d080e026868e8287080c13b81430e0109de0a0813f0e81080e3df883d028a1c4a0dec2530352226c0de82ab08f608a20ffc253012907860f081ff040509c613880fb01f21e0a138c5cd01ea1752124c271123107f611d827701960ab411641bf80d60aac44d4191846e06fc0c84095812a019a0acc319062e057419c40eb82fe05640754153815204e40a941e984b611ea05ec0bd049207f423e8277045502f6126824903d202f413b81e082ab15ec06f87748217042c0aa417382ae05a40b9421383d208ec1a5821303290d6e169835a83d307a4241435b84a205a2156c2a7055a07820b1c1c90329051e4b9825506b502ce245894a810b0bb407980b30822008c1c5814f071e058c1e5899304ce0a7c1448085011a0dd402b814686270c341894311809a1a0a13bc2770621147e26384eb8e5e134e02686bc898f014402b80550c5d130e028868689671c8402987fa893703cc4b7449981ea224c22a417785ca05da1fec0bf01e60e22178c2f112120ff224bc2611339125611788e6888707e447d828e881b0bac47e43f785d604ac0a0802287eb245c215824704d222c21d5c27d02010a961528084867f2324208432b83ee03e446c4323864e0bec1914325828a0d22190c0c30819080e10180ca863b243c01e431385fe0c24423431184e2032a148c1b501860f7418e408f811e0a441d542f1818a028216ec2e511710ac61758442848b0ba412242a3803a0fda147c2e71381097e18383f482df0ac40b7420d85ce22b20b3c2fb064a0c4c19382dd06220c84170820d051e059c12b81a507ca0bc4151832b067d09064d28351085902be07981f5015e0f0413341df84be032a09bc5c50a3e037c2ec40b583be02d409b422580a61492076c0530b5902d612d822501da02d41204393892a19ca0efc22503bd0756026868c824304841c981d50a99125632780df0a6d03be077822c82d30abc0b4449380a218ba13dc47f04f6032a248c64f009e1d9a1a5c27d03c104861c98121023e149a1a4c2e3138203e41a48396865b03cc1a5835485eb0cb417a448f8a5a1236026853e82db05b403143938aa20e4c2b7448b878e0ef420c4201840206f40d44487819603bc495448383ce032a1bcc0bf06f1120613e889a88ff08b4115847d849a11ee11d80ca87b70bec1ed831288ef12cc02684c688eb134c239c04f096511c6474818e88df0b944bc43a585ca25da0a3c3a5028d11860fa81a088bf10b40fc88f888b70bec193894c88af037c220445581ea2552229c1f705ca07940ec445185d2268a225c12b12010ebe0da890b075d04360588961021e2372058c0bf07ce0f9444788c3021a02c2224c05300ae013c31b444786ce00f2048c1b1071e0e64462809088870c2c4b5443f84aa097221ec04f00a618ea210c725002e150a20ec30706021d1a086c10d01410b7e16f82c68837037c4c2441586160c04438440583ea229a1fbc0190c0d0fd6185830111110e7609583f6870f013c3524379912e02821adc22f045a09a445942df87320edc0d1824712860632150c0df11790a3602780570d4109660f98953130502461c7838707320d6c1db83ad0342068c00180050316063417082df05420964146809086e303e44514347809e1a7a17cc04f0d2d0b0e16b86c28583013c0298630857f095412986a8857b013c02b86bc818f031c17c42b980a60aa60268652852b0c24186871a85070b141f8422784a6089a045c2ab011509ae126889b0556018a122c30904d502ce05988910881085e029804d0c91084e10980ca84230144271420784c6246a0b6c16d01150816027864283db015c33741d5824614b20e9c04f0d8107463fd81e51031073e0e78573027e152a0e7c145028214fa0e3c6e5034f152406f8700832f013c358419385520752019c2a9052608dc07e80cb0066106a035c06300ce099403541858cba013c3c84183845e091c4eb418185c6123a0bec303067a051407a839c823b047427581230969047608f811d098505ee10881c7032905e61148991045905ae11f800b801608a20a5c8d5015d0526061817a8017002c10b41378016274207ec00b040903be00584748067002c01940cb80160b0a05ec1bd016b079c0ca4099858a101204bc087082a0256031806b826e01aa021c16b0085024e00581c104a606a4049819711360a541088237139d024e0d3819480df09444a0406185da22ea01bc1e5068d00c605e80a08017002c246402b81be0d32011c44911bd002e005809507ea11ba005c371001602541fa82b90302026404982c102f2025c00e8019040e018c030824704aa04bc011800d059e03f416a8037048a00c44cc4023857e0264160809701960742005c095030202640498179012e008c030800b00c6095405a812e80470254049809701de008c11280628047008c15f809507ea0b040e98181012605f40bc809700de05240a5802b128103be16082bd06f2005400e81ed033100ae0308255059e04ba011c0950126025c0318023050605f416082bd02f20064009801b0292073c0c9402386e200bc04a83f505720b0404b809300c6))) (q (ReplayFast.packedGroup 6 0x2c2050c45908ba180c3028281128202fc21582471316182c05082550c1905de04285b903fa1b0402b804f02ee166c20cc94104aa16920bbc0bd021a02142dc8057009e07f4360806f08320c1c05e859905da05dc24144198baa181c2eb841912820b2418082471106176a20cc5d7083217721c6c12b071a2722235c04f0d4d106611f892084af013c3614251809e19aa086c5b9017a07f4360808504ae267c037810d00ae17cc4a0824704a20c1c12a85fc84a30bb412880b10be9094617682c707320b2420c85f8821b01bc12b80bd03fa1b042dc8085133e005402b810d060e094428d89d30a45094606f8115021e0d32086c2ed00ae013c16380b102360e6428d851d12820b2412384190a4101be0868257017a07f436085b9010a267c128846b00de0bb402780b10b3909462dc8085009e0b342cb411b85da0fbc1638361070a0edc1e5811a80df0c1c027859b00de1692086c0570b71021612b80bd0b72065c17680f30b7207f43608329021a015c0278725010a1af435d89410d46094436546bd8b720bb4392804f03fa1b0415e8941059a0954354437392822484123822f13ae1aba12bc5b90223013c339410d817e0432042c1f5010a0bb407981130222228a11ac3070fc9046e06f81e5006e028c014818f03160a1c08f811b00fe095c1b982348d4f19ac49e866e8b7317a405e81fd0d82206426188250b722504129880a8ceb0144342411d823a028a2dcc1f5065220943df894101e60bb412382f711620fc447783bf05120d942dc464d92ca17922dcc721007d16d649d88068b63205402886808a83178416985ea8a4b07dc4864511848e250c4ca448385921682045c89b04a609e4114816d00d6236c0ba808a88d7013c2cb41fd809a07f444b4327809e1642170c7c305c20c9c3e2445385f62042210c053062d0f8e17d87fe878b0b2433a434f85921a9a0fec05303f90d2e12383c5045222bc49242ad809a1aba0fec0bd03fa0c5c0fa807904ed07f602a80bd055a0abc44d826905a6013434286890d0202fc0fe846e855f013433f42ad809a0b3433f425b81f60b941c4407981e601e4469803f00ea01dc46c407985da0e5c1e388df00f2264a10bc305061a17ba0fec3c112a107a622982e5069d02f60f4801d017a1b920f4c0bd042d07860da80c307c5071e027864c817b006c00b80bc82f7227c0a5c8250247013c35e40bd803a071c3a4889f055a02f41ee8123113e1d240e382ad017a052c0278524829709f406f8739045a08ac123825b055e1c7c23582c910561c8a091c89f09d502f6387827d017a16c4288822d045610ac11d81e904b616342dc81e102461d7a05ec27d03ae03cc2da8541045a08ac0f48247017a096c210834b03fa07bc0bd8483029516d613e80df0e7211ac116822b048e096c4158709047607a41a581fd03c205ec39b446b84fa226c116822b08d61c72156c749038e0ab4224827d045a08ac37d846b84960aba0e3c01d038d0a6620487ba838f0a643a4889f0dfa1bfc0e3872f04fa08b41158247045e275c398846b0b691cc6173873b05921cd2235c46b02260ffa37fc7490e251bf63a487008533007414c4409809e19ba14cc6fd113e1d24459840905a612042a2873101be0a64087803488131d2420488b28dfb227c3a486ff09021bf2459c749113e1c3c240870a915b1c2c1698714914f014402b8666913f015c00e874909251d7e14c85b68b8f014433345c18b820b4c2e347598eb20b4c3af489780a6164a444c04d0d0921c6026852c852f013433e41e983ce0a5c0f4482b83f223ec22a42af849e084a0f4c27d085609740f48157855e055a3bac25d123a091c117898c8ecf014c02685928e93014c269c04d0d0d015602a84d28a9303d41738388849b208c2b585e50e721eea0b9c91d04ba09f4080824d02e50d6e027859a85330b9c06f8549014505ce0b98299066a0d6c198474780a6202a39cc0df08451cae0f989068e531cac16b82d10e511cae3a182d30e551c9e39882d30e4d1bbe37786f305b61ca220bc1b1082d0ed64d983b506161d2a1bcc10f02260de2377c2d505a61bba399c89b04a609a411488a9045e07bc4dd83ea8a8f08dc243434583de06a219dc2e506750c7e11f854682ef03d40f98345058e05dc1cc831f08311c96183812b067d0df61be86f48e430594046470d81be00d22ecc1b3082d0a5614a85d88d831c4c20ec04f0c75059e0b3841d0e311976182830d0e31193e0f984190c6f247c4c942f585d20fbc1a883e707f203e414789ad03ee0bd219dc1f3058e22a41cc833a882f068447283bf045e0f2420b822a8c6b1ce418587108c6318d431887488c6b0bf4180871a899b133418584c88c630c2c38b462f8e0e0c2c37c45d98e660c2c38742bb83e60aea2e2c0f504c915be0f988e28aa3013c31c454b809e12c22a4c8cd1195151e115822904d2091c16e4483817e151a204c04f0c650fb60f2889e87bb013c2c6411789061be204ec09d022d0ed618389b087030794494437d860e1bb20b3c30705f61c5a050c0a106fa0e0446183bd07ba10241f681668767272c480426384c61c32132c1bb076625ba131c04f0c69060e1168183045508f6139823c82c7058c0f44189876a0622006c26504c600322a1c1f511b1077e15381de83a7015c0e94527809e191a24cc04f0b41) (q (ReplayFast.packedGroup 6 0x5f40ea874301da1d2a0eac9c907ee0e444d2874482fb1c1c38284bd0e0505ce37a86f70dd611bc37940e785ae014c0ea815f05b6014c13b82d301ce235c479805302be080a073c7930f320514073415b82b6049a0afc00f0756057c169817282bf003c13e801705a6025412e891d021a0c54053815f0151003e0be800f0303267c2f1417d85ae0604007817c810b021440f421b86060c1c410418185a6003c138821b012a060440d88210f720c0c2a483f304810ce606b80a48303218c09587250f721f7c3ec83070301086e007821b033611b40078053127a098a0bec17d103d09c616d800f040b1e340eec04f0cb105a6183816882fb013c35b416985f62072080c1690d010256169809481f7014c10240ed85c60dc204ac19b03ba09c416d80ed012a17ac4218793003a0b5c45688870f82235c19c409581da0b6c13881dd01f616fc2e5801705ae145404a870d0ba103ee07682db04e2077407d876b0e9e007416b86e30ed21d5c498817c81f703b416d827103ba0d8c1c780fb05c6125c2898303099e11f413f81008a270e2405f801d059a1c4224bc49706060b5c267c2cd002e20cc2b887390f89125e171889d1142223413b447d85ae1c621c7c36305c6007416b86ed0f2e1dfc07c890286c71e6400b85730f8e1ce4166883481db0b6c13881dd033603b41b185c10efa1d4c16b877b07ee1d621b1c363071e11f4029801d092d12f60958180892f0b5c37083f70dcd11f616b874d0eaa11be0a080e781f224c4073438f803a014c37440ed85b609c40ee80ed071e189c18580170bb6148417581e6871f0e3c237801d00a60b5c38183f70e8511be029801d0de50e3e029801d0e8903b616d827103ba0e3c237830b003a005c23e803301d911f62e485ab0a26037c4d2835106d511be00e80530b790e3e16d8271071e0074171830b05ae11bc1b8c14106e111be171830b07de0e4423780530fae1c12237c05313990e3e16d827103ba007416b847d05ce014c37b87250e950d8e00e85a8867f05042d6427185b6077400782710ec6170c3a8877105ae1dbc1fb875a84e30b6c0ee800f067e0d8c16d81dd001e09c42e6860f0c121464185870d0ba909c6007836305b607741c782710f4a0b5c43583f70fb109c616b82e30616003c1f7839104e203ec3eb8961059a2182138c00f05c609c21c7c7ab10da15dc16b8873060e1c343ef4363801e0d8c11e876286c70b6c0ee800f047a0cfe3c688211036178c17180fb05ae207c1818389017e0b3440b427186161e943c1827112d508f600a843c83bb12040ee82531282007a0eec2db002e003c0cd80150d82014c25e878c81170c1c19f400f85ae003a019c1411115003e169800f0066094c44d8941132e09a413c816d04c203bc04581c3035207bc0ee83cb047a0cf62f48323860e187a11ec00f05a6265c1634033806605ac0078095001e08f42ef8293809e165211ec00f05a6156c399421591260a4a04ac6a7136900ce01983a5001e0b4c2ad80950e6617e42ff85fd0bbe17ec19e812b06460b342fa40cb871e0e6c106400f85ae0b4c0eb83d1001e0b4c04a80cb08de2102065c0950b1e003c0cd805304a6226c4a0826906c61ca2007c2d30b1e025424b825311362504114823d04d209e4045823906c6032c0e181a903de08540ee800f078e02dc4478947106d125e2c784cf0b1e094c44d894104f2125c0b6458f85ae0b4c04a80330b1e271435e889b04d20d8c44387328d7b11bc3fe458f8b1e0b4c0198095129211be498836381f611bc1b183c70106223c45588d08b1f0b4c44d8269009e1b7c4d6858f0e6500ce1298093045a00cc005455b83ae156a353c307061618aa2c7c2e90db1156e17489c687b31f0c17e87c6874b097c2ee437d81f20e920dfc2530452226c1428093037d0aa62ac83030ab5025616d809485430ba433d41e782820a8204ac09503ce094c4a082a90dd9025616b805303ce066c129889b128209a42d586ef06fa26b2019c033046e06f404a41e785ae079c17ac5cb009e163a0f3c1e70f321e5c1ec82f50efd079e02781e705a6226c13489ad0cbd0f8e1f188008cab0bb43df438187021452301c307060218a22f9c2ed05d21f1a2eec5dd05fa0bec42445dd908a0c0c42345b9907a0bf441c44cf84a6024c4a0808a88ff1e2404984ce854f1e24109c04f0ca9079e183830b0f65042611b8212818f042406341bf84a606fa0ccc1e703310a4e175896283270a9c0c9406f813601ba05ac293016909ee17482e50f6109b61368145065d09d613d827508fd0d260a081f706910f6616982db0f25071e03783d8808301bc0e3400d801a01040d441c7838e1d922b2c2e513a9134e0098564864f134c00c86c086230c9c18886c08a8f1b0402686888a47226c13982530402151a25ec327017a11b618b86c1102a24f4402446985ae1f121d1c2ed05ca1f4c16987e8824b049423684690745120e182883288bb02fc1bd445987f6209a037c06f003207f221ac04f0d59052e193814a86f3013c25e4335864e2092198c3e7086a228a193c0570985087e1f388a9077a087c0d24299914e0a6208dc04f023507f63a486c082ef108436041698ad2257440e410d866205a419a40a18e8e1b02042c30110dd01be2dc80bd03fa1b04086808500de05dc02b832701420bb4027859d06f2) (ReplayFast.packedGroup 6 0x17c4211883482f30c1416b876882ef1534037857281b7001c0068035059a003c3608015003202fc04582cd0cea0bb41f280511186036c29d864881b715341fe8514817f09343b2408b800e1d5c3dd80db0f7a174418480bf04b60b4c3e04041811600d400680ad00821fec0bb8015003215b42f481e505a6021c41b4177801a003c24941498b8e02b2097c00d001e1be2056c0071049023e0f2821c8117003401a800f0d82022c04780ad03ca09140e3811b80a21a3a06dc75700de1f1a056c911011d022e045808f802a001c3b2856b0f76023c1668822811f037c003844505a6209a01ac03505b60dda045c015081d01ce06f81e500e5018e182883a808300343df4035800e2094006c057000e10d402b800c804b01043eb400d800e003400c8448801b00940068035011e0bb416981c1032a078c00382d7015602b430a8063011621f2056c0870c2501061e08524806b015c00680070082023c17680ad05a6001c00786c1003200540aa803507fe1852056c0070355023e0038408801b015c01281c1001e1b0416d819505ae0b4c00c800703c60032012c05702ee001c0a4812f001e046c166823d011e02b4012872d10f2006430883f705ae21da012c00705da009418582950046006430b402585da001c0cd80251132050416988df11161c9c00c8614815b15142bf80190716146a047c2cd02f2023c0038874811f0ca400382ed004a023c00c8613004704540898022811f001c397402583ca0bb40008007033622641f783e51182253c1b08391115e0a7416b818b031e0acc0db81b9050e09bc1eb83d507a60dbc1e781fb01ea115406b80db014a011c05b8025015a12740474179800e15ea08dc17705da001c0a4812f001e05e40c481a90326046c16687728237001c08d81ab85ae08220c9c00703261de4185814111160b4c3bb419385da001c06f8193088a0b4c43f41a9800e153c2bf8193059a15e20c9c30b01610626003804082f3003c00a86c082ef015c003814902ee00540c480190bae157c3f381788323013c362418982ee015c0cd846a82f3001c0f482d30fc505de00384488293015c044412f85b6015c003804f0cb503f606f82408127037c0694089800e24e2043c5250796032a006c5cf0f5a0034034c1f705ca22fa032c0f312d9018e4df87ac80ab0b9443d400f800e0152006c7af0f1d001e007801b00d2001c1318421000f075c0068187000e021a006c1d7001a0b5c12982d3012601a403289c50112245c2ee80630d8222741e4820308a2104c0f181ef032206f2044c09301f90196034806480c7094c03181ff00d6090c11340698032003a032c09300ca003416b825305a60b0448b82cd04be219c02980690e0a1d0c019874a80d30f9c447854b08961542021c0f50429001e007825305ae0194055801903ae003444d822902f20a140d4808904d623440348007008604ba049c00f01260b5c00c82d3001a0524384880110061ff413687b48293003c00c809305810196007801300ca0b6c12981d7045208bc116826905a60b5c006827113aa0aa4399406583ae00341298065010e08040df40fd83ae021e0068253001e226c1148193050a021c03540658126000416d821308fd003600782530452148c117894109020b3416b82d301fa01940bb81ab001a05244308503081a09920a4c00f04a60b4c1668481045208bc07e80651282148c0bb81890356098c00681bb00a60ab40a484e08377217c43485c50a0106ae12989410902062403282cd01fa003c16982d705b608a4117852302ee1e8c3d487a50f4e0bec15a83b7037600342684189801e094c16b82cd0902250416d8229045e148c07e806502ee1f6c3ea87830fba052400684d682ef098c02987f680cb03f40078065002600340c482ed02ee094c114822f045a09a416682d705a627540d5873305f6160c25485c50b1506ae2c485810b8a129a0bbc253045208bc116826905b60b5c4ea873302ee155a0c4c253001e004c07e800d00ca08a4117822d04d20b6c16682d705a6066c0c481ab05ca0e8c3f887ef0292136a0d5c0fd001e094c1148065002608bc116826905ae2754399856305f615820c4c7870aca154a0bbc2fb0ab1019607e800f04a608a4291822d04d20b3416b82d3031205dc176800d133a081c13081a900ca07bc0948993078e0f2444781ab07d2213c48084f2835713c4426832110ad05de129800f05a60b5c114852301fa08b413487d10f9a1f3c17281768313094c00782d305ae0b6c114852301fa08b4134879d0f421e7c3c082e702ef0bec4ce88a9040e0d12006c00f04a608a4291899d038a003207ec253128212040bb8253045a08a400785230026120416983d1045e09a407e82750ff503f61298941001e004c1168273045208e424380fd0352070c291848105a60f440d5822f04d20b6c16682d703120b04029873f09961cd409583b283131e6c2aa818884eb27542b64201801e08a4100823704e909c613d87a505c61eaa0eac2ed05d620820bec351088105ce027867a812b0c1c17d87c2801f003c169809504a6255c12e82d702e616ec2de85af0b6e226c134833f065d05ce04a876682bf0bec2f640e790aa118c429409585ae039c16d815f001e0b4c04a819b12ae0ed40b9871b0dda22b437c88d705d60e241f9803482e7003c4ab82d302e6)))) (q (q (ReplayFast.packedGroup 6 0x37c09bc40f0ad5047e16a8137023e00ec002822b003a055440c816b04e2002c4a082470506078c127816282ab007441281bd103104de360811f007604dc026816b0d160b641294109847609f412e81570211047e01d822b02aa047c0cd84051031047e16a811e80b707d402d411f823e20620aac01d026e0554360803b0456066c02684050d01066e32a881882ab00ec09b822b05aa25ec44e88a1002e05540d38715085a1be20aac15504ee0dd4216836b10850556026825d048e1efc03a8688826f00ec188412d910a206208fc1f5110a016e10f8824807700ec02d815500b600ec096811f002a075c3038136823f016c01d816b025a005400e85190c16175408f80df054610da0aac16b05b2180a09bc16b026e0f9446180ec825b016c07bc05307b903b64c580a280b70b54115805b007603b4183830100a61b040b5804f04ce250412a86da81db1fac49b405b85aa016a074c70105d61d0202dc22b0076016c18080e9003a05ac43240e9845600ec02d816b060207ba02dc43d003a013c02d866d01da1ae202dc941048e0914336405580a606aa01dc24105aa08ac07b805703ae066c081844903ea075c02a8015126e044c0878115007603a421c834d025a088201dc1550fc100d61868034800b00ec2f48005045600ec0fe805b03ea0cd427387fb0caa067c0f4883d12d209ba02dc2d5000a00ec11581fd00b6139c40c827f045a091c0dd81a5034607e40d987fc83770eec45782730ff5016e002803b03fa139c115819b00b600743fb8815036606ec472418f903a0bf441040db8626063a002c00502d6036a10ac25f0f7d0316271830909dd016e00e880c800b00141388005042a00ec06d85f3080a08aa002c21501b600ec0fe822b1282091c0fa84e704c20b2400a82f7105e0eec0da80c5075e0bc41ac800500b60e4a130c94104c220e417d826f85b220ea136c09505b21f12130c88504f508560fe803b003a20620cbc0df0ad1036e19a803b81b6065c0fe822b0076090410a8621133617dc0bc830706160a4210ac99b03d20a4a01dc03b02d609040cbc03b03fa08ac15e80db0222098416a804f05da08544a08247122a0c1c08a8443032d085616c86df06761b64260869905d205e206dc03b057a07f411580db02d6007402782150d720c2c17584ff02f2212a10ac4bb03d21a4a0cbc2d90dad03b618580ed0d9d036e01d82bd03fa08ac02780db032e036c00e86b90616085416a86b2842b0b8c10a40db81b619b20cfc1b307320edc288819e832f00743e481e909ad00ee0cb803b04de08ac4cf826d009e0a1a148c2d90c550a1e180833b05aa1682136c04f0b45065e11581970076044413682ed0602101213dc247122909c616c83a484cf0c2c36e419784de065a122c6b303a707e447a82b4807700ec12040f780ae0236027806d84de1ab201dc22b04de07f4036823d009e015c0e986ad002a0bb40fa811f011a09c401d838312b6028c06f82d90af900ee1b383cb04ce264c1448533008a091401d408d823e02341c181550145023619481f506ce0f2c1338993051200ec2bd80450a0900ee01e803b01ee023213ac04f0b3d09ce13f8337132909c62528509048b0bac122426f803a07f2136c04f0da109ae02b837884c30bb41fa425f85d620f203ac0f903f2110c0d2807511c1096e0fc80f9063a10b2129c2fb0d1905de48e817704b90936029854a848b106c06f88ce84870bac18581e6829324443fc400f801e0522120c05706b508f602b84088323001c0c84235846a202a115c2350456202a11bc2af0e1508d6003822b104a08ac2614231809e14ba115c00f070d089e0f682238f6e05240f6c251009e001c0f64221861a08d210ec2d9038908563498179097507fe1168177045507160ce800703fe202c16a819d042a07fc0e280190d8220dc009856d043a0b3c14b81e5057620ba10ec16b10760bec41c421785f620ea10ac1ff0f7e0b540e2819d002607fc248821705da085210bc2ed07de0e140b5837510720f7c34342158ada20dc24587fa84270c1c18587f4840f001c1284203809e1aaa100c04f0da907fe00c843c83f7013c029864083df014c39e41e98366071e4a081771241071600d88190036065a0e1c21b103e086c1858872822f014c08b41c185f21fea0dfc3b112fd015602a885c837b0fec110822305b906ee118868083730bb43b641b78ce60b9c36741ab8e760b9c38041a98be607543dc419d803213ac00c84c683270c3445a418f910220b417e882883170114223418984fe10c20bcc1b305bd05c60f2840280ef01dc03a832a81c303840b84177848e1252020c2fb008104be123819c824709a421840ef86ca234c1df83c706ad036e13f842a817f07e4179408b846e03ba034c1b100d2101a043c8df1122107a034c94507d5010614883e6801f015c007403586161422007c00702450036006800f000e16c2007c04101160b4c0e0819503c60b5c01a800d001e02fc03483050cba210400c8469010e085a034c08b006a003400780690e260064176819b113a0f9c15988a1111e08342a0406980820b4c0e0819503c6003409780190f8201a42e840bf8082022c16981c1032a078c01a800d001e001c387882700321eec04385e48117003c00686c1059a00d400380150032022c05f80db061205dc0bc806f01be) (q (ReplayFast.packedGroup 6 0x18c00382d70a0d018e25184f709f610fc12484f4806700d40128003018a00cc16b8063015900ce3db867f0066159c33f880500a2201c026870b1242006411785e1013203cc406826505922022062c0c5000e064c14c41b385ae095a0c9c0c5004a001c0c8c30d058a008c07dc04f01c313ac00c859a818b00940018251018a0b14011804f0036165a062c231060e0b14146834703ca013c0a386a8806b009400180e1006a031400384de806b00d4185800709f90386012800301c203ec003818f823620920c6c573061215aa08dc309023503ee16287b70ace204c33f819304be0c0c4088249100a01340f7843081c30c3418581910616080a012c0250006038425a84df000e0842070c003004a0384003826a81c3013c25c40258006009411180e1004b000c01282348067013400e870a804b0094019807380ae001c00e84ea8067001c0218057000e013c35682ed03ca06fc16686ba804b000c1188033000600940278053003a18ca012c28d009e014c34f863300320bb40f289410b2e06fc15f86a3004a0d3a019c003006601cc2968567000e01442b540738462001c021c057125900ce03980030066010c0ea880b000e16c407d808f0d0503ee00380fa80870e1c0038057009e1b1416986bf008604ac1614033806608d207dc051104900ce07d804f05a6001c02b86c500661afa07dc28d009e1aac029863304fe006c218859707ee1aa2070c00303d901ce113800380060a1c00180730296038407d8475031a12d427081e5009a13244a08019048e0a0c256418d858a008c02780530956006425840fb858a025c27784e1060607940a384ec81c3038400e847701f60b141838023087e006c25740e1812e13bc25a830309da01340c484cc812f0c2c13d400380e6052c001809703d2123c0f48110812f15b4185804f0a79000e0d98073058a052c00181e90eea025c0ff826908660c6204bc2c5060e013c02986410492098a001c1b300e60b140a580e1038e08940ff82690866063c0e1868109121214026826312e609541178239031a025c1dc80030bc50896162830b009e1b7c12486b8838f06cc0e381ff04fe07bc026868f06061a3416889730a8e0b2c11780f504ca1a120f7c27f076a0b444b98547059608bc07a82650c69071e162830b0046013c00d85a681c30b1407080910cce071c12487b8838f06cc0e3804d0c5d071e13f81fe81230c2c0b9407381220a1c04880730296071c0f7822509c20bb40f2840309ca0b2448984e8844b013c02984bb09620bb40f289410032091c1f884aa83df00740f780fb81f612d20f7c01d0499071e048847482f304ac115409180e6052c0e3809103de066c0bc41ef803a097448e8247045e275c1f0800507860b240f78836812305e417382ed0eea013c02986b304c60b2400c86af0122263a0e3c07302961efc0d981c7022d01ce03984e7009e12fa088c04f044901ce0398111138605e40a54287893e013c250427b809e131207dc04d099101ce088827b003a0bac07d8073009a1c6a07dc2eb003a03ea13dc11104f6007400d88ff00e909ee198804f00a603cc00e801b0b1909ce02686f8822304443df426f8ae61454032853e84c304ac47883f31179097e403830b10b1096e12d82fb107e0b24418425b90820b24419424f876e0f2c01b424983ca051a122c4831045090606581f312a500de0f28927006d02460618091093508ae07988f68443032c1cc83cb0c9d087e1728912843b0074224421385ce03d419841f7808a03cc06581f7088d07160e285e2841b005422441fd90720bfc41241ef86a20e4410641e783e6032c1cc83cb03bf06841a1894a838b066c0e2419f833e1ee20e2c8ff0f7106f61ec830b06021fca0ddc21501d3014c07441a387ce0ef420281a30bce06d4256418f882a063a0dcc0530357005413141a78c3a05042f341a58ba224dc3dc419f91fe178a0ccc8ff0bc105a61f388ff111e12b42f583210bcd059647f85e882c70064131415f8152029c06b80b70659041623286b0810b05a404240e1842626f2060c21d000100e60e2800080070114079835d06d20e441a88003007a00e42088355020a03040b280e1054905660fa88a8826708fc2158199049205640ef891681fb06d41ce40c785f6101203bc2a10cd900060008490807706e43ae4001800200ec2f440758ece16ba01dc2d9045600ec0008075018e055c07e89330d4e10f400a82d5059e01da07ec9330bfe174c185843d002a03f203bc06900ed03f60f38516818f031c00085e8818f0b5416c822b000200ec03a843d0bee2484117801d133200541678077067a261a03bc6190c0a147430d8307091501d6000864d00020902039c68f05d6199a015c91d04ba08bc12389d7000b2224388400180760014115814b00561fec3df800101fa2064039856d002a1b0403a8077048e24141be40018f7e0004055801706ea031c07ec2d5106d031e216825b08be0e5c1ca81b107f2230c05f80a3013e04cc063402b829608ac07e830b00a6013c08781150d8200540b1801505aa057c4a0802b048e110c2c241638fda00ac2c3415f85b226da07ec22b0076055c07e8053009e1b0400a82d507a2057a07ec2d50f96214402986c1002a03f42ba415f8d9e1ac4245853682af013c029801d0c75047e0af85ee807700ec08f85e882ab) (ReplayFast.packedGroup 6 0x8cc41c404b801e066c020856d0ff6074441c82fb028e20ea022c1a908a6203a020c00f0336000c40c8687008201340b280190e250106006880b1072079c17d883705a220ea01ac0a90216029a012c00f004a0bb42d84025801e05242d8808f1049003e0078025000e0c1c18681b2804b00d4012800f0532013c08b8281086226da01ac0250122003a012c00f004a00d41838041003a07ea020c43f058a008c1858076806b075c186808c804b0094007830b060e0b14011804f00a601dc0208045044200d400c8418808b098c00c85988083014c0278597003218ca012c191001f00940078025022e0074020801d008a0094163839907960064027866b0cda0d5c2c84045803a009416383cb0032013c335852b0cda164449a81e50cd100d631e82d10c8100ce16886be804b00cc01280350086087201ac0350083013c0824035887a013c00c88ff0b3d00ce21e804f003200740c5402580060094039800c804b009401a802500ae013c0298041008a0164036803300960b9c176863d003a1aca025c04b012e1ac2036c053009e0b4403682ed011200740bb81b10c7102261b9826280db014c0278097012a01b408880890a69025e12e801d048e101c31c409584c61abc044c989128101b6029804f03ca100c31c86cb1282006409582470456167202cc5330d7601b41768170808b000c012804100a6013c06680d70592011401981b700b100ce027803280b3012c358801b04ba00742c68247105618f2025c1e5044218f44a08019048e0fc42d04045809e015c10986be8083014c027828d0a5e18cc00e89210d3e08bc17683ec8067084c29c4025804a013c088853d00320e2c2874025857a009402784b301321a4434e80190d2605042ca80f307ee150c091869a804b013c01286d500a6013c1758141006601041c5804505a2098435b801d0c81011644586b300361682020c2eb03ca100c363403382820bac001897101990096029804f0d5618cc00c838b0b2d000e01284e7004a000c020830d0602025c01984d509b205ac26e4033860e0c04019826b000e05ac07a850109f214340f382d10a1501060128473008a00940018041009605ac07a804f00a612ec25882b3003212aa025c007006901160128473004a013c02984b101d2006425d82b309550106012826a8067013c25b4025804a000c01987fb00820a64333816b009a06f404a86f913a61f12020c003004a00cc3fd82c501560224020800702d6002c07a80c3018a00bc079815f101a03fc081817f053623ac214804b085e109402c80450a59031600380c50bc2006411b40c5837e07042f140c382d60b1405582ef05920b4412d80c3018a047c0af832d02fe035c06780a4818b067c17d868b009a07a2020c063026e011402085b505a611640fb81788083018c07981e100820b241688244811300cc01280030ff6063c0b585b88083116406581f9088d00ce020802506020c341628003009e022401180330ced0226029804f01c205ac0c985a280ef014c02786430032169a021c16b01e90106012830d00060224012830b0006013c01a869c804b0094003804100860b4c00d829908b20b3417381688087010401280070b62042414c4041804a001c1698043053100960628077004a03f402080f5066901060128077018a010414c87b90cce15743db804d0df2006414089410ba210c4123804503ea0bdc1dd83bf075a0d9401e88d705921ef406181b505c1010607e802500ee03140d2812d033201040e282ed0566071c03a82c91282091c0d1404182c606fc17682c9033e075434580410d09075602681e9003207520f4c0190e2d067e346804d00321c620ccc805046e0bb400c8198825b0694168812d035206fc0cf81c7856607060f385ea837f058c0f380190a8d06a64e98236834b16c4084c2b300c503f601280030ff5009603b80c5000600d401282bd01eb042448e40258006031403b8035004a015c027805301ea0a6408b85910cd619dc14089410862091c33c812b01fa11e41e2867081eb06fc0d2869f0b321ab413180f512820b4416482470d6e0e3435741a5834a06a40e082b301ea03f4164859c83830acc2cb41a9856616920d2c31b05a2070435082bf128218ca043c62305a218a2012c0c500ae013c02980250326006427582630c66088431e82d10592190407e8638806b013c01a866880ef031403b80e9010e199c00e8272810f085400d801d00ea057c07580a5016e050c04340e981d2007408b40e9803609d400e80e911fd02660278057058219a434a80990d3901de00181c700ee06a43da86670f6e013437c8019034901de02781170cd219ac3368077003224dc2c841c7838e0c9c0e282b30bd1058e340804d02c5075638c80410e21071e02780530c7600640c5c18b038e0e2c2cc41c78566167a0c5c5a705661ae207ac1c10d6614c42cc80f5019607e40c541c183ce0acc2d041bf8d6a0acc2d14193803218fa0bdc23b001505e60bd85b08087001c02b804f008613ac35f801d00321ab40fb859a818b03140b5814a818b000c0e0409984fe006c218859507ee1a6a031c06300a2131c00c859280c713ac00c85e4806b013c02b82c10d221a541408019003a250421885950d26091c0bc869a806708f4027816b0cd1009600c862c8007000c01280350066139c162830d060e))) (q (q (ReplayFast.packedGroup 6 0x19e01788bc80cb00bc058405f805e0fc202ec02f1139016e01781d880b300bc0694037805e034201ac02f01a900b63ca804f0cc1009e01788ec803f00bc163400f81ee01d2004c16b001608ec01b82b7003e00540f58195043200b40728035001608ec01b81eb032a05ac16a8027002a029c004800f016a043201ac12702ea04d2016c0a90272056c016401f801608ec01b82b702d60b5400f8281006a02a40a98139010201ec093816f02ba0cca01ac467004e03ac1a080350665003e007822c80af001c4d0804b80ba012c02b833b00b2060202bc05d00b2015c003805f00ca016c0338981005e105c16785e680cf017c19140658c1a0c1c2f1405b80be016c02e8065060e17ac18f85de80cb01742fe831f0c49017e16c805680bb0b5402b405b8c06047a02cc0070c02010c00e893f00ae0b3c00e827d030616ca02bc03305e90156017806880a303240534037890e092c01b404b893217aa023c13b027a029a01dc799009e1992018c0030f1a000c0ee402f805e000c01880bd00de00ea018c20b003a06ea017c02f05aa00c44bd801d00a900c601782d507a100be3c2802f006100de045822880630bb4102402f857200743784029805208f40178405009e045c00c8590805f00ac0484029805200ae03780030a4d00a61748172804f0e9c49780a880470bac01183ef025605041a883a1013a2612011c2eb0009006e1ed840108b5003e13c816c800b130c056880b001e00ac014830f000a008c013801b002e04dc06f83ff0c99006e187801b004f009c2d8805b0c99009e009815507ca230c44e88a1058e0d7c04f80a301a222f405d80b901e205342d8813700960492011c00f005600140118027002e2274450806f05be06c400e826f01be1c3404983ff0bd60b240d340278036008e007802b000a2274450806f0046009c2f48405104201940d54027804e0ffc2028196804f0e042f14023801e00ac0028013005e0064360804d06ea2274450806f117a0dac0e78027104100160028017004600dc360804d00ea00c43404037802a0012011c013000b00ac037800f000a063402380230e72014416582088047269c4d440058056003c02b805d0046016403780750e7200dc002804d059626e202ec02b001e0074011405980de15cc29683030ae2062424640578056003c023c01b004500de06f806f076a25cc165822f000a06c421d402380460c9c343805701be011c1c1837f076e0f2c450803706aa178a02bc5690a2a03cc031837502f901464d583091069011e06f806f0a76028c02381e50096017c238404783860b2c40b40298056011c0148017113a2284037801b00a2037c2b9851500ca007429f405187ca230c1ff80ec808f00a4015806f01b60e9403b868f05fa1a2a014c819001e00a40158047002a1b04018801300e9011e1f288c30202011c1f3888f113a228416383cb06ce0e6407983ff03ea0564230893511be104420f845701ba036401f8289053e06bc0d681610262113c22683a8808f0f9446182c706be15b40258026806307d403c4029806200aa013c3e51186227445082c707960d7c06f837b12ce0794013802903b6024c44a80a3017207c40238071051605441a9807e8097037c0f2802900ba028a007c7fb1016003c0258686801f003c02b88190d0e0144202882480af000c24880570046000c248806f026600c202bc003092201bc0c7800f000612440378031047e0fd410d8973103d00c603785b8801f17a4007819c80472094037811a801f003c011803107c61ffc1f7838509a6000c3b0895d0cf900c6011802b00de0e94018801900261b0443880df08ba00140e681e3058e22f41af814500f900c6015801300de0e941f783850062037c44a811c8063000c25081210061008e00d8023006701bc015c0030921008e16880130006124400c86c110e225cc12a8431050a0aac033812908f6151a007c16b0ff5000e00180170046003c3434023809e008a012c01d0055008e0258002801b06c4213825903ea1682001c00d00061ac2006c003001a008c012867304260b243674025860e0b2c3694023804600340198025001a000c34b86c70d4a015c33982b300a6167c00c863a80af0c1c36982d10ce601643674025804a00340118033800e0832012c073001a015c001802500da19ba012c30d060e1a8433786c303ce00ca011c00f001b1a1c001c023000e0094011800d0005008e0278023009a0054389406383ea0f0c1e6863705ed008e027880b009e206402780230ada01343df81d10e2600642f481f5015e03cc05b8339116d008e0318023001e01440b5881480c70144027802300c605ac40340638046018c412819b07ea17a2031c023005e05ac031407382d6008e0118073002e003a039c687009e01ca03bc04d031218c2039c0230097007402687128047008c339804f00461efa012c0150a3d008e01180250372008c01283170355008e01182bd009501b6159805701f5012e19a802380960094011806d002a0acc07b40238096001c180885b009601b4110830706020bb4011808680db004c012404b8096009202cc1b10481012e02c82b300950166003880b044220dc41c82d1042d012e00985e880830c041334025801e1efc0078041009615b40fe80248097003c40c800f0082066c2b6804b0d0e0b1c1db87fb03a2) (ReplayFast.packedGroup 5 0x74415d8818800b008400180050f7d009641d82d90f21008e0118027005e0ae2011c027030e03040118029027e009440c81d1009a20dc0f98047059e20ba014c023000600a4012c2cf004900a600180c1004e061c40c81d1049e0e6c02c80d7009a257c41b856f09cd008e01180031079008e0118003000a1e4416c883b06060b3c02a882e804f000c3df4023800609da010c0030f2100360028003809e001c35280210006061416a800c803f020c035400d887a00640ab80210006013c00686510cda164416c89b700e9003621e801902ae0084027801f001a00c43598181059e0b640fc86af0d6e0c1c036400d803e061c21e8019002a013c00689410096091c011805e801b10f400c804f0b3e007c21e8019002a0084001804f03ea009c16782d90dbe003436486cb06921b32013c65f0a5200ec07c81e50282018200fc43d0042000c027801f087a00640ab8021009e0b6401386930d66060400480f905621ae2013c43d00320b640108157009e009c0048696804f013c36f80750b3d008e34b81e50a6d0086029841d009e001c01080270c9600a401c86a90cae01bc01186aa8053001c010804f004e10c414080190002165c32b80f300ad009e10380218042009c027801d005219b2013c021018226ba010c01d0182009c027801905ea0814010802b003f007c153402b83ea0794022894e8043005401380c10041009e00c80330922009c079804f0b4e0054121850e804f00dc027802b02d61244037802d0cf619a41858055004d00b601681150226224c01a402b806e013c0208647005606f403280278ce2009c09582cb0cf1010601b804f0066010401640378182013c3228651009e005429480df006e0e5445088c30146043c02e401f803a081400c801e80af0ac4100403781be00da026c2d500060612023c8a500b50116034834b0505008e1818022805f014c002402d80e20012010c04f0a51007e0b582f5005a01e433184310ca60b4413483010e56197a008c2cf008601ec0088021003d00460b5805112fa049c0238011039607240bd8486804305ac00380450042010c0b58003010a0b643c64021805e05ac001879104da07cc0b5807d00ae03e4039803d009a018c4a0801506a2091c01b80b3004215b203ec16b0032013616c8167009a094c345402f808600bc00f807a805f000c1678790803f007c1cc82ef000e00bc2708817036a06840b1898080f7010c00180070f160b640048019014100be00f83cb073207cc0ef4005805e001200dc02f00350036017800c80f300bc0634077805e176203ac02f080901ce01780ee80e300bc198406d805e109a034c02f1269)) (q (ReplayFast.packedGroup 3 0x440108027000e005400b826300a626042f1881f064a2082005c00b074a00140088001005200840138019001e00740c04019856a0d9c07c81f903a600fc123801e80230014011816b002209c400c80270056000c00280c1004602a408c80a5016e05ac055882f004a006c41c402b81ae050c033402982d6257c07580508023008c00280210006004406040238026000c3fd4021800620da009c023004e008401481b10136000c2b68837002617a422f80f9118a07e41df83651142102c01e828f017e041c0a7820f01c60e7c00b836d103201dc024402981820012011c003105d00860018023105e1c4c41b801d030e) (ReplayFast.packedGroup 2 0x52c013800d00061e4416a8005059e000400380031015000600280110016008c021800105b20022005c00505b2004401080270026002c0b5800e8017004401080270026003c00583a503e60ad4395821f073209a40f1822d025e0652007c5f701f207e4073400b8016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14847 : (runProg 6 (evenMask 217) (s14847,get4 s14847 0) p14847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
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
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h66 h67 h74 h75 h85 h89 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s14847 := ⟨⟨⟨⟨⟨⟨Z141,(R Z7695 u89 89),Z141,Z141⟩,Z2010,Z3830,(R (R Z7140 u54 54) u118 118)⟩,⟨⟨(R Z723 u74 74),Z7831,(R Z723 u74 74),(R Z723 u74 74)⟩,Z2340,(R Z6470 u85 85),(R (R Z7240 u74 74) u89 89)⟩,⟨(R Z1198 u85 85),(R u49 Z2902 49),Z6860,(R (R (R Z7429 u54 54) u85 85) u118 118)⟩,⟨(R u96 Z1653 96),Z3493,Z7024,(R Z7568 u85 85)⟩⟩,⟨⟨⟨Z263,(R Z7711 u89 89),Z263,Z263⟩,(R u9 Z2099 9),Z4805,(R (R Z7166 u54 54) u118 118)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u48 Z2406 48),(R Z6720 u89 89),(R Z7258 u74 74)⟩,⟨Z1317,(R Z3020 u51 51),Z6897,(R (R Z7448 u54 54) u118 118)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3561,(R Z7049 u74 74),Z7595⟩⟩,⟨⟨⟨(R u69 Z330 69),(R Z7728 u89 89),(R u69 Z330 69),(R u69 Z330 69)⟩,Z2183,(R Z5986 u89 89),(R Z7200 u74 74)⟩,⟨Z997,(R u112 Z2485 112),(R Z6760 u74 74),(R Z7275 u74 74)⟩,⟨Z1484,Z3262,Z6936,(R (R Z7482 u54 54) u118 118)⟩,⟨Z1848,Z3649,Z7086,(R (R Z7639 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z7806,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R u112 Z2275 112),Z6162,(R Z7224 u74 74)⟩,⟨Z1103,(R (R Z2652 u50 50) u51 51),(R Z6831 u89 89),(R Z7399 u85 85)⟩,⟨(R u32 Z1573 32),Z3380,(R Z6979 u85 85),(R Z7512 u89 89)⟩,⟨(R (R Z1918 u97 97) u117 117),Z3763,(R Z7119 u89 89),(R (R (R Z7668 u54 54) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z7699 u89 89),Z187,Z187⟩,Z2026,Z3852,Z7148⟩,⟨⟨(R u75 Z768 75),Z7852,(R u75 Z768 75),(R u75 Z768 75)⟩,(R u48 Z2350 48),(R Z6503 u89 89),(R (R Z7244 u74 74) u89 89)⟩,⟨(R u32 Z1221 32),(R u49 Z2910 49),Z6868,(R Z7434 u89 89)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3500,Z7031,(R Z7578 u89 89)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7715 u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z4971,Z7170⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2429 112),Z6729,(R Z7263 u74 74)⟩,⟨Z1360,Z3105,(R Z6904 u74 74),Z7457⟩,⟨(R (R Z1813 u67 67) u97 97),Z3615,Z7068,Z7610⟩⟩,⟨⟨⟨Z379,(R Z7732 u89 89),Z379,Z379⟩,Z2217,Z6006,(R (R Z7204 u74 74) u89 89)⟩,⟨Z1018,(R u115 (R u113 Z2602 113) 115),(R Z6782 u89 89),(R Z7279 u74 74)⟩,⟨(R (R Z1513 u85 85) u89 89),(R u112 (R u96 Z3306 96) 112),(R (R Z6941 u54 54) u118 118),Z7487⟩,⟨Z1857,Z3665,(R Z7095 u85 85),(R Z7644 u85 85)⟩⟩,⟨⟨⟨(R u75 Z599 75),Z7812,(R u75 Z599 75),(R u75 Z599 75)⟩,Z2295,(R (R Z6189 u74 74) u89 89),(R (R Z7228 u74 74) u85 85)⟩,⟨(R (R Z1144 u85 85) u118 118),(R u49 Z2698 49),(R Z6835 u89 89),Z7410⟩,⟨(R u96 Z1602 96),Z3390,(R Z6984 u89 89),(R Z7520 u89 89)⟩,⟨Z1955,Z3769,(R (R (R Z7123 u54 54) u89 89) u118 118),(R Z7674 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7703 u89 89),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u112 Z2058 112),Z3868,Z7152⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2361 48),Z6534,(R Z7248 u74 74)⟩,⟨(R u9 Z1266 9),(R Z2968 u50 50),Z6886,(R Z7438 u89 89)⟩,⟨(R (R Z1759 u97 97) u114 114),Z3506,(R (R Z7041 u74 74) u85 85),(R (R (R Z7583 u54 54) u89 89) u118 118)⟩⟩,⟨⟨⟨Z308,(R Z7720 u89 89),Z308,Z308⟩,Z2145,Z5143,(R Z7192 u74 74)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2437 112),(R Z6749 u74 74),(R (R (R Z7267 u54 54) u74 74) u118 118)⟩,⟨(R u32 Z1418 32),(R (R Z3152 u117 117) u121 121),(R Z6909 u74 74),Z7470⟩,⟨Z1821,Z3632,Z7072,Z7629⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z7759 u54 54) u118 118),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,Z2229,(R Z6102 u74 74),(R (R Z7215 u74 74) u85 85)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u115 (R u113 Z2612 113) 115),Z6810,(R (R (R Z7284 u54 54) u74 74) u118 118)⟩,⟨(R u32 Z1531 32),Z3328,Z6956,Z7493⟩,⟨Z1866,Z3715,(R (R Z7107 u85 85) u89 89),(R Z7650 u85 85)⟩⟩,⟨⟨⟨(R u9 Z624 9),Z7816,(R u9 Z624 9),(R u9 Z624 9)⟩,Z2326,(R Z6202 u74 74),(R (R Z7232 u74 74) u85 85)⟩,⟨Z1159,Z2790,Z6845,(R (R Z7418 u54 54) u118 118)⟩,⟨(R u32 Z1642 32),Z3455,(R Z6990 u89 89),Z7545⟩,⟨Z1978,Z3793,(R Z7127 u89 89),(R Z7683 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R (R Z7707 u54 54) u89 89) u118 118),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u112 Z2074 112),Z3881,Z7159⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2386 112),Z6602,(R Z7253 u74 74)⟩,⟨Z1307,(R (R Z2996 u114 114) u121 121),Z6893,(R Z7442 u89 89)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3521,(R Z7045 u74 74),(R Z7587 u89 89)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R (R Z7724 u54 54) u89 89) u118 118),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,Z2165,Z5446,(R Z7196 u74 74)⟩,⟨Z990,(R u112 Z2476 112),(R Z6755 u74 74),(R Z7271 u74 74)⟩,⟨(R u96 Z1450 96),(R Z3208 u118 118),(R Z6913 u74 74),Z7478⟩,⟨Z1832,Z3641,Z7079,(R (R Z7635 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u9 Z460 9),Z7781,(R u9 Z460 9),(R u9 Z460 9)⟩,(R u48 Z2261 48),Z6137,(R Z7219 u74 74)⟩,⟨Z1096,(R u115 (R u113 Z2616 113) 115),(R Z6822 u85 85),(R Z7289 u74 74)⟩,⟨(R u96 Z1556 96),Z3351,Z6969,(R Z7503 u85 85)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3756,(R (R (R Z7113 u54 54) u85 85) u118 118),(R Z7663 u85 85)⟩⟩,⟨⟨⟨(R u9 Z637 9),Z7822,(R u9 Z637 9),(R u9 Z637 9)⟩,Z2333,(R (R Z6330 u54 54) u118 118),(R (R Z7236 u74 74) u85 85)⟩,⟨Z1164,(R Z2866 u54 54),Z6853,(R (R Z7423 u85 85) u89 89)⟩,⟨(R u96 Z1646 96),Z3467,Z7016,Z7551⟩,⟨Z1996,Z3820,Z7133,(R Z7690 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7696 u89 89),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z2017,Z3832,Z7145⟩,⟨⟨Z724,Z7832,Z724,Z724⟩,Z2343,(R Z6498 u89 89),(R (R Z7241 u74 74) u89 89)⟩,⟨(R Z1200 u85 85),(R u49 Z2904 49),Z6861,(R Z7430 u85 85)⟩,⟨(R u96 Z1655 96),Z3495,Z7025,(R Z7570 u85 85)⟩⟩,⟨⟨⟨Z267,(R Z7712 u89 89),Z267,Z267⟩,(R u9 Z2102 9),Z4816,Z7167⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u48 Z2409 48),Z6722,(R Z7259 u74 74)⟩,⟨Z1327,(R Z3021 u51 51),Z6899,Z7449⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3564,(R Z7050 u74 74),Z7606⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z7729 u89 89),(R Z351 u67 67),(R Z351 u67 67)⟩,(R Z2185 u74 74),Z5990,(R Z7201 u74 74)⟩,⟨Z999,(R u112 Z2487 112),(R Z6761 u74 74),(R Z7276 u74 74)⟩,⟨Z1485,(R u48 (R u32 Z3274 32) 48),Z6937,Z7484⟩,⟨Z1851,Z3651,Z7087,(R (R Z7640 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R Z7808 u54 54) u118 118),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R u112 Z2279 112),(R Z6174 u74 74),(R Z7225 u74 74)⟩,⟨(R Z1121 u54 54),(R u49 Z2692 49),(R Z6832 u89 89),(R Z7400 u89 89)⟩,⟨(R u32 Z1575 32),Z3384,(R Z6980 u85 85),(R Z7514 u89 89)⟩,⟨Z1924,Z3764,(R Z7120 u89 89),(R Z7669 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z7700 u54 54) u89 89) u118 118),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z2029,Z3854,Z7149⟩,⟨Z774,(R u48 Z2352 48),(R Z6510 u89 89),(R (R Z7245 u74 74) u89 89)⟩,⟨(R u96 Z1238 96),(R u49 Z2911 49),Z6878,(R Z7435 u89 89)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3501,Z7032,(R Z7579 u89 89)⟩⟩,⟨⟨⟨(R u69 Z283 69),(R Z7716 u89 89),(R u69 Z283 69),(R u69 Z283 69)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z5062,Z7172⟩,⟨Z936,(R u112 Z2431 112),(R Z6731 u74 74),(R Z7264 u74 74)⟩,⟨Z1375,Z3107,(R (R Z6905 u74 74) u85 85),Z7459⟩,⟨Z1818,Z3618,Z7069,Z7611⟩⟩,⟨⟨⟨Z400,(R (R Z7743 u54 54) u118 118),Z400,Z400⟩,(R u75 Z2219 75),(R Z6034 u74 74),(R Z7206 u74 74)⟩,⟨Z1025,(R u115 (R u113 Z2603 113) 115),(R (R Z6788 u54 54) u118 118),(R Z7281 u74 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3320,Z6945,Z7488⟩,⟨Z1859,Z3668,(R Z7096 u89 89),(R (R (R Z7647 u54 54) u85 85) u118 118)⟩⟩,⟨⟨⟨(R Z617 u74 74),Z7813,(R Z617 u74 74),(R Z617 u74 74)⟩,Z2312,(R (R Z6190 u74 74) u89 89),(R (R Z7229 u74 74) u85 85)⟩,⟨(R (R Z1145 u85 85) u118 118),(R u49 Z2699 49),(R Z6836 u89 89),(R Z7411 u85 85)⟩,⟨(R u96 Z1603 96),Z3395,(R Z6985 u89 89),(R Z7521 u89 89)⟩,⟨Z1963,Z3771,(R Z7124 u89 89),(R (R (R Z7678 u54 54) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z7704 u89 89),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u112 Z2061 112),Z3869,(R (R Z7153 u54 54) u118 118)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2375 112),Z6546,(R Z7249 u74 74)⟩,⟨(R u9 Z1270 9),(R Z2970 u50 50),Z6888,(R (R (R Z7439 u54 54) u89 89) u118 118)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3515,(R (R Z7042 u74 74) u89 89),(R Z7584 u89 89)⟩⟩,⟨⟨⟨Z309,(R Z7721 u89 89),Z309,Z309⟩,Z2156,Z5225,(R Z7193 u74 74)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u48 Z2471 48),(R (R Z6752 u74 74) u85 85),(R Z7268 u74 74)⟩,⟨(R u32 Z1424 32),(R Z3154 u121 121),(R Z6910 u74 74),Z7473⟩,⟨Z1822,Z3633,Z7076,Z7632⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z7761 u54 54) u118 118),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,(R u75 Z2230 75),(R Z6122 u85 85),(R (R Z7216 u74 74) u89 89)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u115 (R u113 Z2613 113) 115),(R (R Z6818 u85 85) u89 89),(R (R (R Z7285 u54 54) u74 74) u118 118)⟩,⟨(R u96 Z1546 96),Z3335,(R Z6959 u85 85),Z7497⟩,⟨Z1869,Z3733,(R Z7108 u85 85),(R Z7654 u85 85)⟩⟩,⟨⟨⟨(R u9 Z625 9),Z7817,(R u9 Z625 9),(R u9 Z625 9)⟩,Z2327,(R Z6206 u74 74),(R (R (R (R Z7233 u54 54) u74 74) u85 85) u118 118)⟩,⟨Z1160,(R Z2810 u51 51),Z6846,Z7419⟩,⟨(R u96 Z1643 96),Z3458,(R Z6991 u89 89),Z7546⟩,⟨Z1989,Z3794,Z7130,(R Z7686 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z7708 u89 89),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z2083,Z3885,Z7161⟩,⟨Z883,(R u112 Z2387 112),Z6606,(R Z7255 u74 74)⟩,⟨Z1312,Z2999,Z6894,(R Z7443 u89 89)⟩,⟨Z1765,Z3524,(R Z7046 u74 74),(R (R Z7592 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R Z7725 u54 54) u89 89) u118 118),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,Z2167,Z5543,(R (R (R Z7197 u54 54) u74 74) u118 118)⟩,⟨Z991,(R u112 Z2477 112),(R Z6756 u74 74),(R Z7272 u74 74)⟩,⟨(R u96 Z1451 96),(R Z3210 u118 118),(R Z6914 u74 74),(R (R Z7479 u54 54) u118 118)⟩,⟨Z1834,Z3642,Z7080,(R (R Z7636 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u9 Z462 9),(R (R Z7788 u54 54) u118 118),(R u9 Z462 9),(R u9 Z462 9)⟩,(R u112 Z2269 112),Z6138,(R Z7220 u74 74)⟩,⟨Z1098,(R u115 (R u113 Z2617 113) 115),(R Z6825 u85 85),(R Z7290 u74 74)⟩,⟨(R u96 Z1557 96),Z3357,Z6970,(R Z7504 u85 85)⟩,⟨(R (R Z1896 u5 5) u33 33),Z3758,(R Z7114 u85 85),(R Z7664 u85 85)⟩⟩,⟨⟨⟨(R Z667 u73 73),(R (R Z7823 u54 54) u118 118),(R Z667 u73 73),(R Z667 u73 73)⟩,Z2334,(R (R Z6450 u85 85) u89 89),(R (R Z7237 u74 74) u85 85)⟩,⟨Z1167,(R u49 Z2895 49),Z6854,(R Z7424 u85 85)⟩,⟨(R u96 Z1649 96),Z3488,(R (R Z7017 u54 54) u118 118),Z7562⟩,⟨Z2002,Z3821,Z7134,(R (R (R Z7692 u54 54) u89 89) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7697 u89 89),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z2021,Z3842,Z7146⟩,⟨⟨(R Z747 u11 11),(R (R Z7845 u54 54) u118 118),(R Z747 u11 11),(R Z747 u11 11)⟩,Z2345,(R Z6501 u89 89),(R (R Z7242 u74 74) u89 89)⟩,⟨(R u32 Z1212 32),(R u49 Z2907 49),(R (R Z6864 u54 54) u118 118),(R Z7432 u85 85)⟩,⟨(R u96 Z1658 96),Z3496,(R (R Z7027 u54 54) u118 118),(R (R (R Z7573 u54 54) u85 85) u118 118)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R (R Z7713 u54 54) u89 89) u118 118),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z2110,Z4818,Z7168⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u48 Z2410 48),Z6724,(R (R (R Z7260 u54 54) u74 74) u118 118)⟩,⟨Z1330,(R Z3023 u51 51),(R Z6902 u74 74),Z7453⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3591,(R Z7051 u74 74),Z7608⟩⟩,⟨⟨⟨Z354,(R Z7730 u89 89),Z354,Z354⟩,(R Z2188 u74 74),Z5994,(R Z7202 u74 74)⟩,⟨Z1005,(R u49 Z2499 49),(R Z6763 u74 74),(R Z7277 u74 74)⟩,⟨Z1486,(R u48 (R u32 Z3284 32) 48),Z6939,Z7485⟩,⟨Z1853,Z3661,(R (R Z7090 u54 54) u118 118),(R (R Z7641 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R Z7809 u54 54) u118 118),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R u112 Z2281 112),(R (R Z6186 u74 74) u85 85),(R Z7226 u74 74)⟩,⟨Z1138,(R u49 Z2693 49),(R Z6833 u89 89),(R (R Z7406 u54 54) u118 118)⟩,⟨(R u32 Z1578 32),Z3385,(R Z6982 u89 89),(R Z7515 u89 89)⟩,⟨Z1931,Z3765,(R Z7121 u89 89),(R Z7671 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7701 u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u48 Z2047 48),Z3855,Z7150⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2359 48),(R (R (R Z6514 u54 54) u89 89) u118 118),(R (R Z7246 u74 74) u89 89)⟩,⟨(R u9 Z1257 9),(R u49 Z2913 49),Z6881,(R Z7436 u89 89)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3503,(R Z7038 u74 74),(R Z7580 u89 89)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7717 u89 89),(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z5068,(R (R Z7190 u74 74) u85 85)⟩,⟨(R (R Z958 u17 17) u51 51),(R u112 Z2432 112),(R Z6737 u89 89),(R Z7265 u74 74)⟩,⟨(R u75 Z1406 75),Z3121,(R (R Z6906 u74 74) u89 89),Z7468⟩,⟨Z1819,Z3619,(R Z7070 u85 85),Z7614⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z7756,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z2226,(R Z6057 u89 89),(R Z7208 u74 74)⟩,⟨Z1031,(R u115 (R u113 Z2604 113) 115),Z6792,(R Z7282 u74 74)⟩,⟨(R u32 Z1520 32),Z3322,(R Z6948 u89 89),(R Z7489 u85 85)⟩,⟨Z1860,Z3670,Z7099,(R Z7648 u85 85)⟩⟩,⟨⟨⟨Z618,Z7814,Z618,Z618⟩,Z2315,(R (R Z6191 u74 74) u89 89),(R (R Z7230 u74 74) u85 85)⟩,⟨(R (R Z1146 u85 85) u118 118),(R u49 Z2700 49),(R Z6837 u89 89),(R Z7412 u89 89)⟩,⟨(R u96 Z1604 96),Z3397,(R (R (R Z6987 u54 54) u89 89) u118 118),(R (R Z7541 u54 54) u118 118)⟩,⟨(R Z1974 u118 118),Z3773,(R Z7125 u89 89),(R (R (R Z7681 u54 54) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z7705 u89 89),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u112 Z2065 112),Z3872,Z7154⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2376 112),Z6570,(R Z7250 u74 74)⟩,⟨(R u9 Z1273 9),Z2991,(R Z6890 u89 89),(R Z7440 u89 89)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3517,(R Z7043 u74 74),(R Z7585 u89 89)⟩⟩,⟨⟨⟨Z310,(R Z7722 u89 89),Z310,Z310⟩,Z2159,Z5263,(R Z7194 u74 74)⟩,⟨(R u115 Z971 115),(R u112 Z2473 112),(R (R Z6753 u74 74) u89 89),(R Z7269 u74 74)⟩,⟨(R u96 Z1440 96),(R (R Z3156 u117 117) u121 121),(R Z6911 u74 74),(R (R Z7474 u54 54) u118 118)⟩,⟨Z1828,Z3635,(R (R Z7077 u54 54) u118 118),(R (R Z7633 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z7762 u54 54) u118 118),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R u75 Z2231 75),(R Z6126 u89 89),(R Z7217 u74 74)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u115 (R u113 Z2614 113) 115),(R Z6819 u85 85),(R (R (R Z7286 u54 54) u74 74) u118 118)⟩,⟨(R u96 Z1547 96),Z3337,(R (R Z6966 u54 54) u118 118),Z7499⟩,⟨Z1870,Z3738,(R Z7110 u85 85),(R Z7661 u85 85)⟩⟩,⟨⟨⟨(R u9 Z630 9),(R (R Z7818 u54 54) u118 118),(R u9 Z630 9),(R u9 Z630 9)⟩,Z2328,(R (R (R Z6216 u54 54) u74 74) u118 118),(R (R Z7234 u74 74) u85 85)⟩,⟨Z1161,(R Z2813 u51 51),Z6848,Z7421⟩,⟨(R u96 Z1644 96),Z3462,(R (R Z6996 u54 54) u118 118),(R (R Z7547 u54 54) u118 118)⟩,⟨Z1990,Z3799,Z7131,(R Z7687 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z7709 u89 89),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u9 Z2090 9),Z4760,Z7162⟩,⟨Z894,(R u48 Z2403 48),Z6647,(R Z7256 u74 74)⟩,⟨Z1315,Z3009,Z6895,Z7444⟩,⟨(R (R Z1786 u33 33) u51 51),Z3525,(R Z7047 u74 74),Z7593⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R (R Z7726 u54 54) u89 89) u118 118),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z2168,(R Z5962 u74 74),(R Z7198 u74 74)⟩,⟨Z992,(R u112 Z2480 112),(R Z6757 u74 74),(R (R (R Z7273 u54 54) u74 74) u118 118)⟩,⟨(R u96 Z1456 96),Z3222,(R Z6916 u74 74),(R (R Z7480 u54 54) u118 118)⟩,⟨Z1845,Z3644,Z7081,(R (R Z7637 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u9 Z465 9),(R (R Z7798 u54 54) u118 118),(R u9 Z465 9),(R u9 Z465 9)⟩,(R u112 Z2273 112),Z6139,(R (R (R Z7222 u54 54) u74 74) u118 118)⟩,⟨Z1100,(R (R Z2650 u50 50) u51 51),(R Z6826 u85 85),(R Z7291 u74 74)⟩,⟨(R u96 Z1558 96),Z3359,(R (R Z6971 u85 85) u89 89),(R (R (R Z7507 u54 54) u85 85) u118 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z3761,(R Z7115 u85 85),(R Z7665 u85 85)⟩⟩,⟨⟨⟨Z676,Z7828,Z676,Z676⟩,Z2338,(R Z6458 u85 85),(R (R Z7238 u74 74) u89 89)⟩,⟨(R Z1195 u85 85),(R u49 Z2898 49),Z6855,(R Z7425 u85 85)⟩,⟨(R u96 Z1650 96),Z3489,Z7020,Z7563⟩,⟨Z2004,Z3823,Z7135,(R Z7693 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z185,(R Z7698 u89 89),Z185,Z185⟩,Z2025,Z3847,(R (R Z7147 u54 54) u118 118)⟩,⟨⟨(R u75 Z761 75),Z7851,(R u75 Z761 75),(R u75 Z761 75)⟩,(R u48 Z2349 48),(R Z6502 u89 89),(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118)⟩,⟨(R u32 Z1215 32),(R u49 Z2908 49),Z6867,(R Z7433 u85 85)⟩,⟨Z1712,Z3498,(R (R Z7030 u54 54) u118 118),(R Z7574 u85 85)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7714 u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R (R Z2130 u97 97) u121 121),Z4860,Z7169⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u112 Z2428 112),Z6728,(R Z7261 u74 74)⟩,⟨(R (R Z1356 u74 74) u89 89),Z3054,(R Z6903 u74 74),Z7454⟩,⟨(R u115 Z1797 115),Z3613,(R Z7052 u74 74),Z7609⟩⟩,⟨⟨⟨Z378,(R Z7731 u89 89),Z378,Z378⟩,Z2189,Z5998,(R (R Z7203 u74 74) u85 85)⟩,⟨Z1014,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z6781 u85 85),(R (R (R Z7278 u54 54) u74 74) u118 118)⟩,⟨Z1489,(R u112 (R u96 Z3300 96) 112),Z6940,Z7486⟩,⟨Z1856,Z3663,Z7091,(R (R Z7642 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R Z7811 u54 54) u118 118),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R u112 Z2286 112),(R (R Z6188 u74 74) u85 85),(R (R (R Z7227 u74 74) u85 85) u89 89)⟩,⟨(R (R Z1143 u85 85) u118 118),(R u49 Z2694 49),(R (R (R Z6834 u54 54) u89 89) u118 118),Z7409⟩,⟨(R u32 Z1579 32),Z3388,(R Z6983 u89 89),(R (R (R Z7517 u54 54) u89 89) u118 118)⟩,⟨Z1951,Z3767,(R Z7122 u89 89),(R Z7672 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7702 u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u48 Z2050 48),Z3866,Z7151⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2360 48),(R (R (R Z6516 u54 54) u89 89) u118 118),(R (R Z7247 u74 74) u89 89)⟩,⟨(R u9 Z1264 9),Z2946,(R Z6884 u74 74),(R Z7437 u89 89)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3505,(R Z7040 u74 74),(R Z7581 u89 89)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7718 u54 54) u89 89) u118 118),Z300,Z300⟩,Z2136,Z5107,(R (R Z7191 u74 74) u89 89)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2433 112),Z6746,(R Z7266 u74 74)⟩,⟨(R Z1408 u89 89),Z3131,(R Z6908 u74 74),(R (R Z7469 u54 54) u118 118)⟩,⟨Z1820,Z3620,(R Z7071 u89 89),Z7616⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),Z7757,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,(R u75 Z2228 75),(R Z6059 u89 89),(R (R (R Z7210 u54 54) u74 74) u118 118)⟩,⟨Z1040,(R u115 (R u113 Z2605 113) 115),(R Z6807 u89 89),(R (R (R Z7283 u54 54) u74 74) u118 118)⟩,⟨(R u32 Z1521 32),Z3326,Z6952,(R Z7490 u89 89)⟩,⟨Z1865,Z3684,Z7100,(R Z7649 u85 85)⟩⟩,⟨⟨⟨(R u9 Z619 9),Z7815,(R u9 Z619 9),(R u9 Z619 9)⟩,Z2318,(R Z6198 u74 74),(R (R Z7231 u74 74) u85 85)⟩,⟨Z1148,Z2787,(R Z6838 u89 89),Z7414⟩,⟨(R u96 Z1608 96),Z3399,(R Z6989 u89 89),Z7544⟩,⟨Z1977,Z3774,(R Z7126 u89 89),(R Z7682 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z7706 u89 89),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u112 Z2067 112),Z3875,Z7157⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2385 112),Z6578,(R (R (R Z7252 u54 54) u74 74) u118 118)⟩,⟨(R Z1276 u17 17),(R (R Z2993 u114 114) u121 121),Z6891,(R Z7441 u89 89)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z3519,(R Z7044 u74 74),(R Z7586 u89 89)⟩⟩,⟨⟨⟨Z320,(R (R (R Z7723 u54 54) u89 89) u118 118),Z320,Z320⟩,Z2164,Z5269,(R Z7195 u74 74)⟩,⟨Z989,(R u112 Z2474 112),(R Z6754 u74 74),(R Z7270 u74 74)⟩,⟨(R u96 Z1445 96),(R (R Z3157 u117 117) u121 121),(R (R (R Z6912 u54 54) u74 74) u118 118),Z7475⟩,⟨Z1830,Z3639,Z7078,(R (R Z7634 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z7763,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,(R u48 Z2253 48),Z6130,(R Z7218 u74 74)⟩,⟨Z1095,(R u115 (R u113 Z2615 113) 115),(R Z6821 u85 85),(R Z7288 u74 74)⟩,⟨(R u96 Z1549 96),Z3339,Z6968,(R (R Z7501 u85 85) u89 89)⟩,⟨Z1871,Z3741,(R Z7111 u85 85),(R (R (R Z7662 u54 54) u85 85) u118 118)⟩⟩,⟨⟨⟨(R u9 Z631 9),Z7821,(R u9 Z631 9),(R u9 Z631 9)⟩,Z2332,(R Z6306 u89 89),(R (R Z7235 u74 74) u85 85)⟩,⟨Z1162,(R Z2864 u54 54),Z6849,Z7422⟩,⟨(R u96 Z1645 96),Z3465,Z7015,Z7548⟩,⟨Z1993,Z3800,(R (R Z7132 u54 54) u118 118),(R Z7689 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R u69 Z244 69) u85 85),(R Z7710 u89 89),(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,(R u9 Z2096 9),Z4774,(R (R Z7165 u54 54) u118 118)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u48 Z2405 48),(R Z6714 u74 74),(R Z7257 u74 74)⟩,⟨Z1316,Z3018,(R (R Z6896 u54 54) u118 118),Z7447⟩,⟨(R (R Z1787 u3 3) u33 33),Z3533,(R (R (R Z7048 u54 54) u74 74) u118 118),Z7594⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7727 u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z2170,(R Z5982 u85 85),(R Z7199 u74 74)⟩,⟨Z993,(R u112 Z2483 112),(R (R (R Z6759 u54 54) u74 74) u118 118),(R Z7274 u74 74)⟩,⟨Z1483,Z3235,(R Z6935 u89 89),(R (R Z7481 u54 54) u118 118)⟩,⟨Z1846,Z3645,(R Z7084 u89 89),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118)⟩⟩,⟨⟨⟨(R u9 Z469 9),Z7805,(R u9 Z469 9),(R u9 Z469 9)⟩,(R u112 Z2274 112),Z6146,(R Z7223 u74 74)⟩,⟨Z1101,(R (R Z2651 u50 50) u51 51),(R Z6830 u89 89),(R Z7292 u74 74)⟩,⟨(R u96 Z1560 96),Z3378,(R Z6975 u85 85),(R Z7508 u85 85)⟩,⟨Z1899,Z3762,(R Z7118 u89 89),(R Z7666 u85 85)⟩⟩,⟨⟨⟨Z694,Z7829,Z694,Z694⟩,Z2339,(R Z6466 u85 85),(R (R Z7239 u74 74) u89 89)⟩,⟨(R Z1197 u85 85),(R u49 Z2901 49),(R (R Z6858 u54 54) u118 118),(R Z7427 u85 85)⟩,⟨(R u96 Z1652 96),Z3491,Z7021,(R (R Z7567 u85 85) u89 89)⟩,⟨Z2006,Z3829,Z7136,(R Z7694 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14847 ok14847)
