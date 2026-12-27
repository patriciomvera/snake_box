import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s18518 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 141300398391364) (lf 22541666230281) (lf 22541666230281)) (node (lf 1564833) (lf 1107975676206039076) (lf 1564833) (lf 1564833)) (lf 68727060930637) (lf 3277179)) (node (node (lf 1269787) (lf 134148203626504) (lf 1269787) (lf 1269787)) (node (lf 59928551710733) (lf 909834881834975282) (lf 59928551710733) (lf 59928551710733)) (lf 9150697582724241866934) (lf 6862972508620426952734)) (node (node (lf 31338833174537) (lf 84665214124046) (lf 31338833174537) (lf 31338833174537)) (lf 14564368581) (lf 3293453) (lf 9150485880549023481910)) (node (node (lf 11363716799950966136882) (lf 84669643407386) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 778329) (lf 3260743) (lf 2818842638))) (node (node (node (lf 94568470151309) (lf 76968364179464) (lf 94568470151309) (lf 94568470151309)) (node (lf 178125984563269) (lf 127550328553510) (lf 178125984563269) (lf 178125984563269)) (lf 1144046262452797646) (lf 9297933711458680799248)) (node (node (lf 1286173) (lf 882782497342078988) (lf 1286173) (lf 1286173)) (node (lf 44535523139655) (lf 909834881834991684) (lf 44535523139655) (lf 44535523139655)) (lf 8523849819) (lf 9298086841542593069086)) (node (node (lf 26941055131685) (lf 4697931790) (lf 26941055131685) (lf 26941055131685)) (lf 8120901657) (lf 3440925) (lf 9150666026733141884986)) (node (node (lf 12416639157) (lf 1107970178647736346) (lf 12416639157) (lf 12416639157)) (lf 9445732885817342951584) (lf 3424599) (lf 88521021145114))) (node (node (node (lf 26939175854089) (lf 84665214124040) (lf 26939175854089) (lf 26939175854089)) (node (lf 57729259987013) (lf 1107996566926999590) (lf 57729259987013) (lf 57729259987013)) (lf 942131) (lf 9297870665461944008728)) (node (node (lf 1318945) (lf 1044912086343532556) (lf 1318945) (lf 1318945)) (node (lf 7583965201) (lf 127550597431366) (lf 7583965201) (lf 7583965201)) (lf 140754468896988) (lf 9371783751342576058408)) (node (node (lf 34637770743847) (lf 134148203626510) (lf 34637770743847) (lf 34637770743847)) (lf 14967070923) (lf 3424553) (lf 9372026971011221946454)) (node (node (lf 12617998490) (lf 1044919783193903130) (lf 12617998490) (lf 12617998490)) (lf 1099005867796758692) (lf 3309929) (lf 111061479538726))) (node (node (node (lf 116560313417880) (lf 111055640772616) (lf 116560313417880) (lf 116560313417880)) (node (lf 58829174317131) (lf 1107993268392067114) (lf 58829174317131) (lf 58829174317131)) (lf 9150688575524852891828) (lf 8043618171436002656284)) (node (node (lf 99517413531813) (lf 8560172032700990390284) (lf 99517413531813) (lf 99517413531813)) (lf 16242131158) (lf 3219847) (lf 9150404811357684154414)) (node (node (lf 11879653521) (lf 738675003834531866) (lf 11879653521) (lf 11879653521)) (lf 14832804045) (lf 3350935) (lf 134151224066056)) (node (node (lf 4228341791) (lf 90167201579044) (lf 4228341791) (lf 4228341791)) (lf 9150666052579048063144) (lf 3342709) (lf 10805411882)))) (node (node (node (node (lf 1188989886728896521) (lf 141303619682374) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1548449) (lf 9076707901557701165092) (lf 1548449) (lf 1548449)) (lf 13429788193594314408012) (lf 3383707)) (node (node (lf 3959660571) (lf 111055641034760) (lf 3959660571) (lf 3959660571)) (node (lf 114912724082829) (lf 111055641034802) (lf 114912724082829) (lf 114912724082829)) (lf 66528440393833) (lf 9297978755151535980574)) (node (node (lf 89464347826477860678565896) (lf 90162772344846) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1540295950055702615) (lf 3293455) (lf 9371900852629469298742)) (node (node (lf 16443154597) (lf 882790193923702810) (lf 16443154597) (lf 16443154597)) (lf 1827025) (lf 3539273) (lf 8657453070))) (node (node (node (lf 918828892453732493) (lf 84664140283912) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 125907840344261) (lf 107756837699622) (lf 125907840344261) (lf 125907840344261)) (lf 1144046262184165550) (lf 8043618164838932889616)) (node (node (lf 10537361549) (lf 76973061816332) (lf 10537361549) (lf 10537361549)) (node (lf 43435743043599) (lf 1107993268392083524) (lf 43435743043599) (lf 43435743043599)) (lf 8389353531) (lf 9371927861033094037534)) (node (node (lf 59926403964941) (lf 135247849373710) (lf 59926403964941) (lf 59926403964941)) (lf 14564384921) (lf 3359007) (lf 9371900862525073948744)) (node (node (lf 16711622837) (lf 882790196608270362) (lf 16711622837) (lf 16711622837)) (lf 1925349) (lf 3473761) (lf 882794047985975322))) (node (node (node (lf 82209907429036952849072136) (lf 909811792090447880) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 57729259970569) (lf 1108019656671526950) (lf 57729259970569) (lf 57729259970569)) (lf 2007157) (lf 7600959361861928157208)) (node (node (lf 270353) (lf 882782497342308364) (lf 270353) (lf 270353)) (node (lf 14027432137) (lf 1044946171472969802) (lf 14027432137) (lf 14027432137)) (lf 14093889002893308837950) (lf 9371864816135868874792)) (node (node (lf 3288719377) (lf 107759387836430) (lf 3288719377) (lf 3288719377)) (lf 999920078253801626) (lf 3244331) (lf 88521021857818)) (node (node (lf 4094074909) (lf 1107970178648211482) (lf 4094074909) (lf 4094074909)) (lf 1908841) (lf 3309933) (lf 141303619682342))) (node (node (node (lf 12282224793) (lf 107756703268872) (lf 12282224793) (lf 12282224793)) (node (lf 120410416455883) (lf 134148203790378) (lf 120410416455883) (lf 120410416455883)) (lf 69827109511255) (lf 9371783744745506291740)) (node (node (lf 125356406538405) (lf 76973062275084) (lf 125356406538405) (lf 125356406538405)) (lf 1531274456747122756) (lf 3416479) (lf 9297996778346138517550)) (node (node (lf 3959857203) (lf 738675005982015514) (lf 3959857203) (lf 3959857203)) (lf 6376087583) (lf 3506497) (lf 76968632786956)) (node (node (lf 12819325111) (lf 1044925280483164196) (lf 12819325111) (lf 12819325111)) (lf 1925227) (lf 3309943) (lf 141303753916458)))) (node (node (node (node (lf 42333143965709) (lf 1099005863232700520) (lf 42333143965709) (lf 42333143965709)) (node (lf 2105529) (lf 107756703268902) (lf 2105529) (lf 2105529)) (lf 17114734827) (lf 8043483056850111528976)) (node (node (lf 50031738740763) (lf 111057922768904) (lf 50031738740763) (lf 50031738740763)) (node (lf 114912724033677) (lf 135247849635890) (lf 114912724033677) (lf 114912724033677)) (lf 113643749955258445145505848) (lf 8043618172535514284062)) (node (node (lf 127555161366692) (lf 909817289648668686) (lf 127555161366692) (lf 127555161366692)) (lf 1827031) (lf 3375385) (lf 9372080996614564446262)) (node (node (lf 11437512784544570728498) (lf 1098962979258712090) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 1810641) (lf 3293515) (lf 17247551502))) (node (node (node (lf 43433863667727) (lf 3355557896) (lf 43433863667727) (lf 43433863667727)) (node (lf 125358554284229) (lf 1107993268392067110) (lf 125358554284229) (lf 125358554284229)) (lf 111225898279994892218925104) (lf 8043699229632225706000)) (node (node (lf 34636696870927) (lf 738667308058443788) (lf 34636696870927) (lf 34636696870927)) (node (lf 14966972619) (lf 9076707919149887209540) (lf 14966972619) (lf 14966972619)) (lf 13946306041454841905210) (lf 9372080983420424912926)) (node (node (lf 97318390243469) (lf 111055640805390) (lf 97318390243469) (lf 97318390243469)) (lf 1794139) (lf 3227941) (lf 9372062992111659581512)) (node (node (lf 4094124059) (lf 1044919782925189146) (lf 4094124059) (lf 4094124059)) (lf 1990891) (lf 3162467) (lf 88521021685786))) (node (node (node (lf 936845490254913676) (lf 1107970178647539720) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1044953874766045380) (lf 7248166954) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 13724936103172250681428) (lf 8043492070646436053020)) (node (node (lf 1319057) (lf 1098955282677317644) (lf 1319057) (lf 1319057)) (lf 16174948497) (lf 1056893) (lf 9371765739143089799212)) (node (node (lf 7583703085) (lf 7248330766) (lf 7583703085) (lf 7583703085)) (lf 8389369941) (lf 3195187) (lf 10804641800)) (node (node (lf 8389107741) (lf 90164651409444) (lf 8389107741) (lf 8389107741)) (lf 66527500509225) (lf 3441009) (lf 107756703268897))) (node (node (node (lf 14429905049) (lf 7248101384) (lf 14429905049) (lf 14429905049)) (node (lf 128657491869899) (lf 1098989367538040874) (lf 128657491869899) (lf 128657491869899)) (lf 13798732086666477846614) (lf 8855419025868775440412)) (node (node (lf 161631833489447) (lf 909804097791148044) (lf 161631833489447) (lf 161631833489447)) (lf 16443449557) (lf 3547567) (lf 9371909855430677545006)) (node (node (lf 7717969971) (lf 9002749782979330211866) (lf 7717969971) (lf 7717969971)) (lf 14967070935) (lf 3195205) (lf 1157559254048997388)) (node (node (lf 516153) (lf 882795691616272420) (lf 516153) (lf 516153)) (lf 876619) (lf 3424633) (lf 141302814277682)))) (node (node (node (node (lf 1207006484530167821) (lf 141303753916524) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 9445588753034933305504) (lf 134148203560998) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 17114685615) (lf 9297870661063897497616)) (node (node (lf 119857371906203) (lf 738667307118739468) (lf 119857371906203) (lf 119857371906203)) (node (lf 990906280989769868) (lf 1107996566926999602) (lf 990906280989769868) (lf 990906280989769868)) (lf 9445854497302812229816) (lf 9371783745845017919518)) (node (node (lf 1342130966160048171) (lf 1107975676205760526) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 5973401625) (lf 3490073) (lf 8855419042361449857082)) (node (node (lf 8120639543) (lf 909811792090644506) (lf 8120639543) (lf 8120639543)) (lf 2105561) (lf 3375445) (lf 10805411854))) (node (node (node (lf 1187857) (lf 7247872008) (lf 1187857) (lf 1187857)) (node (lf 179226167328839) (lf 135247849635878) (lf 179226167328839) (lf 179226167328839)) (lf 958579) (lf 6862891440528599253016)) (node (node (lf 10551960982613844549646) (lf 76969169698828) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 7583965261) (lf 1044946171204288582) (lf 7583965261) (lf 7583965261)) (lf 8389566573) (lf 9371765736944066543656)) (node (node (lf 103365905588364) (lf 4698030094) (lf 103365905588364) (lf 103365905588364)) (lf 6376087579) (lf 3162407) (lf 9372062994310682837068)) (node (node (lf 3959840795) (lf 8560199061995336056858) (lf 3959840795) (lf 3959840795)) (lf 15638241445) (lf 3309923) (lf 90162772344865))) (node (node (node (lf 14295670937) (lf 909817289648668680) (lf 14295670937) (lf 14295670937)) (node (lf 127557846040777) (lf 909834881834975274) (lf 127557846040777) (lf 127557846040777)) (lf 134705544077493) (lf 6862972507520915324956)) (node (node (lf 160531650773029) (lf 1098955282677383180) (lf 160531650773029) (lf 160531650773029)) (lf 133055538446548) (lf 2105597) (lf 9372026947921477763116)) (node (node (lf 11879702701) (lf 1098989367538040846) (lf 11879702701) (lf 11879702701)) (lf 14832853205) (lf 3391797) (lf 107762944606216)) (node (node (lf 12685058205) (lf 90163309264932) (lf 12685058205) (lf 12685058205)) (lf 128108608430249) (lf 3539313) (lf 111055640805409))) (node (node (node (lf 1253401) (lf 4698030088) (lf 1253401) (lf 1253401)) (node (lf 51132458688581) (lf 134148204101674) (lf 51132458688581) (lf 51132458688581)) (lf 140204444672183) (lf 9372026939125384740892)) (node (node (lf 31338833174565) (lf 1098955282677858316) (lf 31338833174565) (lf 31338833174565)) (lf 1810645) (lf 3293449) (lf 9372026952319524274228)) (node (node (lf 64324987412517) (lf 882790193923670042) (lf 64324987412517) (lf 64324987412517)) (lf 14967038159) (lf 3342661) (lf 2550407182)) (node (node (lf 96718788214909369626001440) (lf 909817289648947236) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727060930667) (lf 3539321) (lf 107762944622660))))) (node (node (node (node (node (lf 40133852274697) (lf 127554154201158) (lf 40133852274697) (lf 40133852274697)) (node (lf 2105535) (lf 8560199067492894195748) (lf 2105535) (lf 2105535)) (lf 68727060930605) (lf 3391869)) (node (node (lf 2080612379) (lf 135247849472008) (lf 2080612379) (lf 2080612379)) (node (lf 59928551661581) (lf 1044942872669356082) (lf 59928551661581) (lf 59928551661581)) (lf 9372063017957162926262) (lf 7379481342685233922078)) (node (node (lf 57727112241161) (lf 84665750994958) (lf 57727112241161) (lf 57727112241161)) (lf 14832804037) (lf 3326221) (lf 9298059833138968330294)) (node (node (lf 11363716799950966136868) (lf 1098962979258679322) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 106390194915959185433296928) (lf 3293511) (lf 8657387534))) (node (node (node (lf 112160656195725) (lf 76968632614920) (lf 112160656195725) (lf 112160656195725)) (node (lf 178126521434181) (lf 7248166950) (lf 178126521434181) (lf 178126521434181)) (lf 1144046262452797614) (lf 7379481334988652527632)) (node (node (lf 10478164998020239958042) (lf 76970511679500) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 44535523139599) (lf 1044942872669372484) (lf 44535523139599) (lf 44535523139599)) (lf 8523849787) (lf 8855419026968287068190)) (node (node (lf 33538124898341) (lf 111055640772622) (lf 33538124898341) (lf 33538124898341)) (lf 14564384981) (lf 3473693) (lf 9372026955618059157562)) (node (node (lf 12416639145) (lf 882790194058133530) (lf 12416639145) (lf 12416639145)) (lf 942187) (lf 3318163) (lf 141297579278362))) (node (node (node (lf 44531361898505) (lf 84665750994952) (lf 44531361898505) (lf 44531361898505)) (node (lf 40136939708425) (lf 1099005860212703270) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691) (lf 7379454317788934766616)) (node (node (lf 270367) (lf 76973062012940) (lf 270367) (lf 270367)) (node (lf 14027448525) (lf 134148204101702) (lf 14027448525) (lf 14027448525)) (lf 140754468896956) (lf 7600959370658021179432)) (node (node (lf 25841409253391) (lf 135247849472014) (lf 25841409253391) (lf 25841409253391)) (lf 14967070875) (lf 3522857) (lf 9298276037806919712880)) (node (node (lf 12752216218) (lf 9003056027753991962650) (lf 12752216218) (lf 12752216218)) (lf 1908967) (lf 3342697) (lf 141302814277670))) (node (node (node (lf 14228553880) (lf 7248068616) (lf 14228553880) (lf 14228553880)) (node (lf 1486246156383649867) (lf 111055641034794) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 9298262528114529304756) (lf 8855274910680699322396)) (node (node (lf 125906229502117) (lf 9002893890470824935436) (lf 125906229502117) (lf 125906229502117)) (lf 1744981) (lf 3252619) (lf 7527109347266800336942)) (node (node (lf 16174686353) (lf 738675004102967322) (lf 16174686353) (lf 16174686353)) (lf 16980353229) (lf 3408193) (lf 141303619682312)) (node (node (lf 4228309039) (lf 882795691481907236) (lf 4228309039) (lf 4228309039)) (lf 9150634525732254580904) (lf 3211639) (lf 17247862826)))) (node (node (node (node (lf 1188989886728962057) (lf 135250735710278) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 2105533) (lf 1098968476817391652) (lf 2105533) (lf 2105533)) (lf 13429788193594314407980) (lf 6346382602065745772560)) (node (node (lf 50031738724379) (lf 7248330760) (lf 50031738724379) (lf 50031738724379)) (node (lf 121509793849541) (lf 127550328717362) (lf 121509793849541) (lf 121509793849541)) (lf 66528306077753) (lf 9371765731446508404766)) (node (node (lf 128104984289445) (lf 90163309215758) (lf 128104984289445) (lf 128104984289445)) (lf 16577667287) (lf 3408145) (lf 9150666024534118629430)) (node (node (lf 1098981675520925860) (lf 84667093303322) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 2105567) (lf 3162443) (lf 17247387662))) (node (node (node (lf 25840603766799) (lf 90162369511432) (lf 25840603766799) (lf 25840603766799)) (node (lf 125908377247941) (lf 909834881834975270) (lf 125908377247941) (lf 125908377247941)) (lf 1974385) (lf 9297996761853464100880)) (node (node (lf 14832345229) (lf 6051225687487578062860) (lf 14832345229) (lf 14832345229)) (node (lf 52232104501263) (lf 8560199085085080240196) (lf 52232104501263) (lf 52232104501263)) (lf 8523571259) (lf 9298239963929923944478)) (node (node (lf 59926672416805) (lf 3355787278) (lf 59926672416805) (lf 59926672416805)) (lf 14564368585) (lf 3408159) (lf 9298239987019668127816)) (node (node (lf 16711622825) (lf 9002893898167406329882) (lf 16711622825) (lf 16711622825)) (lf 1990885) (lf 3490145) (lf 88521021374490))) (node (node (node (lf 82209907429036952849055752) (lf 1044919782924828680) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 99135754527527676485861384) (lf 107756703334442) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727597867093) (lf 9371864807339775852568)) (node (node (lf 1319071) (lf 76970511908876) (lf 1319071) (lf 1319071)) (node (lf 14027432081) (lf 9003056054142271029322) (lf 14027432081) (lf 14027432081)) (lf 1153061708849987774) (lf 9298239969427482083368)) (node (node (lf 7583703087) (lf 1098986069003108366) (lf 7583703087) (lf 7583703087)) (lf 6241869901) (lf 3260715) (lf 141303619682337)) (node (node (lf 8389107765) (lf 9076897047244492931098) (lf 8389107765) (lf 8389107765)) (lf 66528037642313) (lf 3342701) (lf 141303753916454))) (node (node (node (lf 14429708441) (lf 4697964552) (lf 14429708441) (lf 14429708441)) (node (lf 119860593524939) (lf 135247849635882) (lf 119860593524939) (lf 119860593524939)) (lf 69827109511223) (lf 9371864809538799108124)) (node (node (lf 125356406571173) (lf 1098955282677547020) (lf 125356406571173) (lf 125356406571173)) (lf 1531287651155116117) (lf 3449251) (lf 9371783754641110941742)) (node (node (lf 63225878454323) (lf 7453223280784909303834) (lf 63225878454323) (lf 63225878454323)) (lf 6376054815) (lf 3522881) (lf 76969169657868)) (node (node (lf 12819325103) (lf 90167201644580) (lf 12819325103) (lf 12819325103)) (lf 893035) (lf 3342711) (lf 107762944606258)))) (node (node (node (node (lf 1206988891270283277) (lf 1157559260223012968) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1450145) (lf 4697964582) (lf 1450145) (lf 1450145)) (lf 17114734799) (lf 6862900443329807499280)) (node (node (lf 6107389979) (lf 1098989367538040840) (lf 6107389979) (lf 6107389979)) (node (lf 121509793800333) (lf 1044946171204288562) (lf 121509793800333) (lf 121509793800333)) (lf 113643749955257345633878072) (lf 8855274911780210950174)) (node (node (lf 127555698237604) (lf 1044925280483049486) (lf 127555698237604) (lf 127555698237604)) (lf 2023639) (lf 3408153) (lf 8855337977568157040698)) (node (node (lf 135252682408119) (lf 1107970178647670810) (lf 135252682408119) (lf 135252682408119)) (lf 2105565) (lf 3342667) (lf 141300800765966))) (node (node (node (lf 1215997190170869775) (lf 107756703039496) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 125358554316997) (lf 111055641034790) (lf 125358554316997) (lf 125358554316997)) (lf 1153054011328954544) (lf 9371864802941729341456)) (node (node (lf 52228882915343) (lf 738667309400621068) (lf 52228882915343) (lf 52228882915343)) (node (lf 122059751022794) (lf 1044942872938086468) (lf 122059751022794) (lf 122059751022794)) (lf 13946297028757492023354) (lf 7379517376979811090472)) (node (node (lf 103915460010125) (lf 7248101390) (lf 103915460010125) (lf 103915460010125)) (lf 6241869899) (lf 3260709) (lf 9372081006510169096264)) (node (node (lf 4228341811) (lf 84669643669530) (lf 4228341811) (lf 4228341811)) (lf 133056612319460) (lf 3195235) (lf 84671053266970))) (node (node (node (lf 417819) (lf 90162503909384) (lf 417819) (lf 417819)) (node (lf 118761216090308) (lf 134148203626538) (lf 118761216090308) (lf 118761216090308)) (lf 13724936103172250681396) (lf 9297870667660967264284)) (node (node (lf 1351717) (lf 76970511974412) (lf 1351717) (lf 1351717)) (lf 8855378520966094717072) (lf 1056889) (lf 7600896322462261133356)) (node (node (lf 3288670225) (lf 134148203790350) (lf 3288670225) (lf 3288670225)) (lf 6241820701) (lf 3277107) (lf 88521021014024)) (node (node (lf 12685107381) (lf 909817289648685092) (lf 12685107381) (lf 12685107381)) (lf 1621361844068098120) (lf 3457393) (lf 4697964577))) (node (node (node (lf 1761439) (lf 134148203560968) (lf 1761439) (lf 1761439)) (node (lf 1679437) (lf 1107996566926999594) (lf 1679437) (lf 1679437)) (lf 13798732086666477846582) (lf 9150566931048665137180)) (node (node (lf 161631833538599) (lf 9002920912068589207564) (lf 161631833538599) (lf 161631833538599)) (lf 1777877) (lf 3178761) (lf 9372062977818008420398)) (node (node (lf 7718002739) (lf 9076536759274302636058) (lf 7718002739) (lf 7718002739)) (lf 14967070927) (lf 3227973) (lf 88521021014030)) (node (node (lf 516145) (lf 7453367401470543560740) (lf 516145) (lf 516145)) (lf 876587) (lf 3449251) (lf 17247862834)))) (node (node (node (node (lf 95118293082253) (lf 1157560360539963508) (lf 95118293082253) (lf 95118293082253)) (node (lf 1613893) (lf 107756703334438) (lf 1613893) (lf 1613893)) (lf 17114652879) (lf 7379454313390888255504)) (node (node (lf 981886983952629915) (lf 76968364195852) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 990904631520952460) (lf 1099005860212703282) (lf 990904631520952460) (lf 990904631520952460)) (lf 9445854497302006923448) (lf 7600959365160463040542)) (node (node (lf 1342130966965354539) (lf 2818883598) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 5973385289) (lf 3522841) (lf 9150566947541339553850)) (node (node (lf 8120639541) (lf 1044919782925025306) (lf 8120639541) (lf 8120639541)) (lf 1777825) (lf 3391829) (lf 141303619682318))) (node (node (node (lf 9346855575561) (lf 134148203331592) (lf 9346855575561) (lf 9346855575561)) (node (lf 1646665) (lf 1044946171204288550) (lf 1646665) (lf 1646665)) (lf 7852679219) (lf 8043483061248158040088)) (node (node (lf 12819095707) (lf 882782497342275596) (lf 12819095707) (lf 12819095707)) (node (lf 5436448785) (lf 111057922768966) (lf 5436448785) (lf 5436448785)) (lf 8389566525) (lf 7379535391378320605224)) (node (node (lf 103365704188044) (lf 111055640870926) (lf 103365704188044) (lf 103365704188044)) (lf 6107521051) (lf 3211559) (lf 9372081008709192351820)) (node (node (lf 3959775259) (lf 909811794372542490) (lf 3959775259) (lf 3959775259)) (lf 16443547845) (lf 3342691) (lf 1157552658589745188))) (node (node (node (lf 14295670941) (lf 90167201529864) (lf 14295670941) (lf 14295670941)) (node (lf 1044953874766045380) (lf 1044942872669356074) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 9298276040563618513108) (lf 9371765730346996776988)) (node (node (lf 160532187643941) (lf 1107962482066341900) (lf 160532187643941) (lf 160532187643941)) (lf 14631485652) (lf 2105593) (lf 9372080991117006307372)) (node (node (lf 11879702697) (lf 134148204101646) (lf 11879702697) (lf 11879702697)) (lf 14832853197) (lf 3424565) (lf 10805100552)) (node (node (lf 16980091061) (lf 882795691481841700) (lf 16980091061) (lf 16980091061)) (lf 128108474212521) (lf 3178869) (lf 111059332055082))) (node (node (node (lf 1261056277933719577) (lf 111055640870920) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 59928551710789) (lf 135247849947178) (lf 59928551710789) (lf 59928551710789)) (lf 140204310192311) (lf 7379454321087469649950)) (node (node (lf 22542605918217) (lf 9076897039547911536652) (lf 22542605918217) (lf 22542605918217)) (lf 16443416773) (lf 3326217) (lf 7527109351664846848054)) (node (node (lf 64325255864357) (lf 84667093270554) (lf 64325255864357) (lf 64325255864357)) (lf 14967038111) (lf 3162439) (lf 10804838414)) (node (node (lf 1564861) (lf 1044925280483328036) (lf 1564861) (lf 1564861)) (lf 68726792478797) (lf 3187075) (lf 1044942872669356065))))) (node (node (node (node (node (lf 1188972293469110281) (lf 141302814277702) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1548473) (lf 909817291930681380) (lf 1548473) (lf 1548473)) (lf 62129722466349) (lf 3416479)) (node (node (lf 32437673631771) (lf 107759387836424) (lf 32437673631771) (lf 32437673631771)) (node (lf 100344827939109294114897932) (lf 107759387836466) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9372058511608756486326) (lf 8043564129339985739806)) (node (node (lf 57727112224777) (lf 84667093172238) (lf 57727112224777) (lf 57727112224777)) (lf 16443416773) (lf 3211535) (lf 9371846809433940754486)) (node (node (lf 12416622757) (lf 1107970178647638042) (lf 12416622757) (lf 12416622757)) (lf 1827037) (lf 3342663) (lf 3355713550))) (node (node (node (lf 112161729937549) (lf 76970511663112) (lf 112161729937549) (lf 112161729937549)) (node (lf 178126521466949) (lf 134148203626534) (lf 178126521466949) (lf 178126521466949)) (lf 1080992568866095278) (lf 9371765723749927010320)) (node (node (lf 85837127663781805736280076) (lf 909804095508955148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535523106831) (lf 107759387852868) (lf 44535523106831) (lf 44535523106831)) (lf 8389550139) (lf 9150566932148176764958)) (node (node (lf 24741897609229) (lf 7248068622) (lf 24741897609229) (lf 24741897609229)) (lf 14564384969) (lf 3490077) (lf 9372062984415078187066)) (node (node (lf 12416622761) (lf 7453367395972985421850) (lf 12416622761) (lf 12416622761)) (lf 23757471850) (lf 3408225) (lf 88521021210650))) (node (node (node (lf 44533509398537) (lf 882790193923571720) (lf 44533509398537) (lf 44533509398537)) (node (lf 57729259986953) (lf 134148204101670) (lf 57729259986953) (lf 57729259986953)) (lf 2007283) (lf 9371765728147973521432)) (node (node (lf 270365) (lf 1098955282677284876) (lf 270365) (lf 270365)) (node (lf 14027448521) (lf 135247849947206) (lf 14027448521) (lf 14027448521)) (lf 140754468700348) (lf 9150485872852442087464)) (node (node (lf 34637770711055) (lf 107756837699598) (lf 34637770711055) (lf 34637770711055)) (lf 122610245001371) (lf 3162411) (lf 9372063014101892137072)) (node (node (lf 4094124061) (lf 9076843004048964386842) (lf 4094124061) (lf 4094124061)) (lf 16577798375) (lf 3178861) (lf 17247862822))) (node (node (node (lf 14228553884) (lf 134148203528200) (lf 14228553884) (lf 14228553884)) (node (lf 1486246157188956235) (lf 127550328717354) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 9298276040562678857908) (lf 9150422815860589019164)) (node (node (lf 98967590600869) (lf 909804095509413900) (lf 98967590600869) (lf 98967590600869)) (lf 64327403610181) (lf 3318163) (lf 8043618181331607306286)) (node (node (lf 32439284441139) (lf 738675004639838234) (lf 32439284441139) (lf 32439284441139)) (lf 14832738461) (lf 3440961) (lf 141303753916424)) (node (node (lf 4228309023) (lf 90164651507748) (lf 4228309023) (lf 4228309023)) (lf 9150666052579047833768) (lf 3252619) (lf 134148203560993)))) (node (node (node (node (lf 1155085) (lf 1044946175029739594) (lf 1155085) (lf 1155085)) (node (lf 1515697) (lf 9076897052742051069988) (lf 1515697) (lf 1515697)) (lf 13429734148749316948012) (lf 6862891436130552741904)) (node (node (lf 3959676955) (lf 134148203790344) (lf 3959676955) (lf 3959676955)) (node (lf 112713566560397) (lf 7248330802) (lf 112713566560397) (lf 112713566560397)) (lf 113643749955258445950943288) (lf 7379535385880762466334)) (node (node (lf 128105521160357) (lf 882795691481792526) (lf 128105521160357) (lf 128105521160357)) (lf 1777879) (lf 3440913) (lf 9372026953419035902006)) (node (node (lf 1499191) (lf 1044919782924959770) (lf 1499191) (lf 1499191)) (lf 1826977) (lf 3195211) (lf 141300398063630))) (node (node (node (lf 43432789811215) (lf 2550251528) (lf 43432789811215) (lf 43432789811215)) (node (lf 116561924391109) (lf 107759387836454) (lf 116561924391109) (lf 116561924391109)) (lf 13577380161132188794928) (lf 9371783738148436525072)) (node (node (lf 8117414157133615939724) (lf 693631311784656908) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12322848423588720623630) (lf 909834884116725828) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 7718264891) (lf 9372026940224896368670)) (node (node (lf 59927477723173) (lf 107756703268878) (lf 59927477723173) (lf 59927477723173)) (lf 14564368537) (lf 3178789) (lf 9372026963314640552008)) (node (node (lf 1531963) (lf 9076680874462378754074) (lf 1531963) (lf 1531963)) (lf 1925351) (lf 3514795) (lf 909815645750247450))) (node (node (node (lf 936845490254913676) (lf 84669643309064) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 128107132035269) (lf 4698030122) (lf 128107132035269) (lf 128107132035269)) (lf 68727597867061) (lf 9372026936926361485336)) (node (node (lf 1319069) (lf 909804095509184524) (lf 1319069) (lf 1319069)) (node (lf 16174948553) (lf 1098989367538319434) (lf 16174948553) (lf 16174948553)) (lf 2105473) (lf 9372026945722454507560)) (node (node (lf 3288703017) (lf 1107993268392067086) (lf 3288703017) (lf 3288703017)) (lf 6241869853) (lf 3309867) (lf 141296639508488)) (node (node (lf 4094009373) (lf 90163309232164) (lf 4094009373) (lf 4094009373)) (lf 66528037642281) (lf 3285391) (lf 10804936746))) (node (node (node (lf 1499289) (lf 111055640805384) (lf 1499289) (lf 1499289)) (node (lf 128656686547147) (lf 1044946171204288554) (lf 128656686547147) (lf 128656686547147)) (lf 66528440148023) (lf 8043708243428550230044)) (node (node (lf 30239724216359) (lf 1107962482066505740) (lf 30239724216359) (lf 30239724216359)) (lf 12544308438262711230532) (lf 3482023) (lf 7600959373956556062766)) (node (node (lf 7717953587) (lf 8560027925209495666714) (lf 7717953587) (lf 7717953587)) (lf 8523604047) (lf 3547567) (lf 76974471397388)) (node (node (lf 12819325087) (lf 1098968476816916516) (lf 12819325087) (lf 12819325087)) (lf 7315742795) (lf 3375481) (lf 141300398063666)))) (node (node (node (node (lf 1207006483456327693) (lf 1157560359734657128) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 2105521) (lf 111055640805414) (lf 2105521) (lf 2105521)) (lf 17114734767) (lf 7379409277394614468624)) (node (node (lf 120409073901723) (lf 127550597431304) (lf 120409073901723) (lf 120409073901723)) (node (lf 990906280989769924) (lf 111057922768946) (lf 990906280989769924) (lf 990906280989769924)) (lf 136905775554793) (lf 9150422816960100646942)) (node (node (lf 127555698294953) (lf 90167201529870) (lf 127555698294953) (lf 127555698294953)) (lf 5973401685) (lf 3424537) (lf 9150485882748046737466)) (node (node (lf 3825655849) (lf 882790193923768346) (lf 3825655849) (lf 3825655849)) (lf 1810593) (lf 3391821) (lf 127554154201102))) (node (node (node (lf 1216014782356914191) (lf 111055640576008) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 179225630408775) (lf 7248330790) (lf 179225630408775) (lf 179225630408775)) (lf 1990771) (lf 9372026932528314974224)) (node (node (lf 10551960966121102983182) (lf 738667311950757900) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 5436465229) (lf 9076843027138708570180) (lf 5436465229) (lf 5436465229)) (lf 13946306035956746764346) (lf 8855256902879259574312)) (node (node (lf 103365905588388) (lf 134148203560974) (lf 103365905588388) (lf 103365905588388)) (lf 6241869851) (lf 3309861) (lf 9371900864724097204300)) (node (node (lf 4228341787) (lf 1098962979258941466) (lf 4228341787) (lf 4228341787)) (lf 16443580645) (lf 3228003) (lf 1098966830100152346))) (node (node (node (lf 12147990681) (lf 90162772344840) (lf 12147990681) (lf 12147990681)) (node (lf 127557309112516) (lf 135247849472042) (lf 127557309112516) (lf 127557309112516)) (lf 13724918087124272185396) (lf 9371657643955939688476)) (node (node (lf 29140078370853) (lf 909804095509250060) (lf 29140078370853) (lf 29140078370853)) (lf 14698602709) (lf 1056881) (lf 9371846803936382615596)) (node (node (lf 7583703081) (lf 1044946171204288526) (lf 7583703081) (lf 7583703081)) (lf 8389369933) (lf 3309875) (lf 2818842632)) (node (node (lf 12685107373) (lf 90167201546276) (lf 12685107373) (lf 12685107373)) (lf 1621357445551554600) (lf 3482023) (lf 10805100586))) (node (node (node (lf 1761463) (lf 135247849406472) (lf 1761463) (lf 1761463)) (node (lf 44535388921925) (lf 127550597431338) (lf 44535388921925) (lf 44535388921925)) (lf 13798705064518622036022) (lf 9298140883638609985564)) (node (node (lf 1384489) (lf 9076707888363561631756) (lf 1384489) (lf 1384489)) (lf 14832804037) (lf 3211529) (lf 9371765743541136310324)) (node (node (lf 11289920815357227335731) (lf 84665214222362) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 17114587355) (lf 3260741) (lf 141297579147278)) (node (node (lf 1056831) (lf 882795694166409252) (lf 1056831) (lf 1056831)) (lf 7181262891) (lf 3473785) (lf 141303619682354)))) (node (node (node (node (lf 112711552868493) (lf 76966753566728) (lf 112711552868493) (lf 112711552868493)) (node (lf 46734412161093) (lf 4698030118) (lf 46734412161093) (lf 46734412161093)) (lf 17114652847) (lf 6862963493724590800912)) (node (node (lf 119859250954395) (lf 76968632631308) (lf 119859250954395) (lf 119859250954395)) (node (lf 990906280989720716) (lf 134148204101682) (lf 990906280989720716) (lf 990906280989720716)) (lf 9445854496202495295672) (lf 9371864810638310735902)) (node (node (lf 1342130966965370923) (lf 3355754510) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 8120901717) (lf 3375389) (lf 9298140900131284402234)) (node (node (lf 8120639529) (lf 84669643505690) (lf 8120639529) (lf 8120639529)) (lf 2105553) (lf 3473749) (lf 141303753916430))) (node (node (node (lf 26939175854093) (lf 738675003700232200) (lf 26939175854093) (lf 26939175854093)) (node (lf 44535120453701) (lf 111057922768934) (lf 44535120453701) (lf 44535120453701)) (lf 974963) (lf 6862900447727854010392)) (node (node (lf 14966579355) (lf 76970511876108) (lf 14966579355) (lf 14966579355)) (node (lf 7583965257) (lf 1098989367538040902) (lf 7583965257) (lf 7583965257)) (lf 8389501021) (lf 8855274917277769089064)) (node (node (lf 846773498580074636) (lf 127550328553486) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832853195) (lf 3309863) (lf 9372026966613175435342)) (node (node (lf 104466222637210) (lf 9002920919765170602010) (lf 104466222637210) (lf 104466222637210)) (lf 16443547813) (lf 3178857) (lf 141298250907684))) (node (node (node (lf 12080873624) (lf 2818883592) (lf 12080873624) (lf 12080873624)) (node (lf 1663051) (lf 107759387836458) (lf 1663051) (lf 1663051)) (lf 9298276040563618513076) (lf 7379535384781250838556)) (node (node (lf 160532187676709) (lf 882782497476739084) (lf 160532187676709) (lf 160532187676709)) (lf 16242098388) (lf 2105585) (lf 6863008546213539004462)) (node (node (lf 11879686313) (lf 135247849947150) (lf 11879686313) (lf 11879686313)) (lf 16980353243) (lf 3473717) (lf 111061479538696)) (node (node (lf 12684992669) (lf 90164651442212) (lf 12684992669) (lf 12684992669)) (lf 132506789159081) (lf 3277173) (lf 127550328487969))) (node (node (node (lf 10330573028833030774792) (lf 127550328553480) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 42336231399437) (lf 1108019656671526954) (lf 42336231399437) (lf 42336231399437)) (lf 9372063017957968363734) (lf 6862963501421172195358)) (node (node (lf 57727112241189) (lf 738675003700232206) (lf 57727112241189) (lf 57727112241189)) (lf 1745093) (lf 3178765) (lf 9297996782744185028662)) (node (node (lf 64325524299813) (lf 909811792090546202) (lf 64325524299813) (lf 64325524299813)) (lf 17114587343) (lf 3211591) (lf 8657354766)) (node (node (lf 1564857) (lf 90167201808420) (lf 1564857) (lf 1564857)) (lf 68726792478765) (lf 3219847) (lf 1044942876494856260))))) (node (node (node (node (node (lf 1188989885655154697) (lf 17247862854) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1548465) (lf 9002920925262728740900) (lf 1548465) (lf 1548465)) (lf 68726792233005) (lf 3359103)) (node (node (lf 50029859676187) (lf 1098986069003108360) (lf 50029859676187) (lf 50029859676187)) (node (lf 114912724082885) (lf 1098986069003108402) (lf 114912724082885) (lf 114912724082885)) (lf 2039929) (lf 9297942726354516951070)) (node (node (lf 89464347826477860678582280) (lf 84669643309070) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1761367) (lf 3244303) (lf 9371864823832450269238)) (node (node (lf 12685058213) (lf 84665751126042) (lf 12685058213) (lf 12685058213)) (lf 1827033) (lf 3457353) (lf 10804936718))) (node (node (node (lf 112161730035853) (lf 76973061799944) (lf 112161730035853) (lf 112161730035853)) (node (lf 117111747322053) (lf 135247849472038) (lf 117111747322053) (lf 117111747322053)) (lf 1144046262452601006) (lf 7527109330774125920272)) (node (node (lf 10478164998020239958028) (lf 1044912086343335948) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 52232104534087) (lf 1098986069003124804) (lf 52232104534087) (lf 52232104534087)) (lf 8389484603) (lf 9298140884738121613342)) (node (node (lf 59926403964965) (lf 134148203528206) (lf 59926403964965) (lf 59926403964965)) (lf 16711885015) (lf 3522845) (lf 9371864833728054919240)) (node (node (lf 12416622745) (lf 8560172040397571784730) (lf 12416622745) (lf 12416622745)) (lf 1892581) (lf 3440993) (lf 141297579343898))) (node (node (node (lf 82209907429036952849072140) (lf 84667093172232) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 48933166948361) (lf 135247849947174) (lf 48933166948361) (lf 48933166948361)) (lf 2023667) (lf 8043618169236979400728)) (node (node (lf 270361) (lf 76969169731596) (lf 270361) (lf 270361)) (node (lf 14027448465) (lf 1108019656671526982) (lf 14027448465) (lf 14027448465)) (lf 2089087) (lf 9371846801737359360040)) (node (node (lf 12752126127) (lf 1044942872669356046) (lf 12752126127) (lf 12752126127)) (lf 14698504347) (lf 3195179) (lf 9372081028500401651824)) (node (node (lf 4094074925) (lf 1098962979259252762) (lf 4094074925) (lf 4094074925)) (lf 2023655) (lf 3244397) (lf 134151224066086))) (node (node (node (lf 1302681) (lf 3355787272) (lf 1302681) (lf 1302681)) (node (lf 1486246157188972619) (lf 7248330794) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 2023543) (lf 9297996768450533867548)) (node (node (lf 125355869667493) (lf 1044912086343794700) (lf 125355869667493) (lf 125355869667493)) (lf 64327672045637) (lf 3350935) (lf 8855274920576303972398)) (node (node (lf 3691421747) (lf 7231862351899992031258) (lf 3691421747) (lf 3691421747)) (lf 6376087631) (lf 3473729) (lf 725164211797442572)) (node (node (lf 4228243487) (lf 909817289648783396) (lf 4228243487) (lf 4228243487)) (lf 9150666052578913616040) (lf 3277175) (lf 135247849406497)))) (node (node (node (node (lf 24740957921293) (lf 141302814310504) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515681) (lf 3355787302) (lf 1515681) (lf 1515681)) (lf 13429788191944845393964) (lf 7526974222785304559632)) (node (node (lf 6107160603) (lf 1044946171204288520) (lf 6107160603) (lf 6107160603)) (node (lf 121509793849485) (lf 134148203790386) (lf 121509793849485) (lf 121509793849485)) (lf 113643749955258445950812216) (lf 7600896314765679738910)) (node (node (lf 101166882300068) (lf 90164651393038) (lf 101166882300068) (lf 101166882300068)) (lf 16577716439) (lf 3457297) (lf 9372062982216054931510)) (node (node (lf 65424633258023) (lf 84669643440154) (lf 65424633258023) (lf 65424633258023)) (lf 1810649) (lf 3244363) (lf 10805100558))) (node (node (node (lf 43433863553039) (lf 2818686984) (lf 43433863553039) (lf 43433863553039)) (node (lf 125358017413317) (lf 1098986069003108390) (lf 125358017413317) (lf 125358017413317)) (lf 13577380161131920359472) (lf 7600959357463881646096)) (node (node (lf 1302559) (lf 693631313126834188) (lf 1302559) (lf 1302559)) (node (lf 14027448523) (lf 9002920942854914785348) (lf 14027448523) (lf 14027448523)) (lf 13946306041454841905242) (lf 9298275992726942973982)) (node (node (lf 59926403915789) (lf 4697964558) (lf 59926403915789) (lf 59926403915789)) (lf 14564270233) (lf 3195173) (lf 9298276015816687157320)) (node (node (lf 4094124083) (lf 909811792090808346) (lf 4094124083) (lf 4094124083)) (lf 1990887) (lf 3539297) (lf 84669643366426))) (node (node (node (lf 114361021759633) (lf 1098962979258581000) (lf 114361021759633) (lf 114361021759633)) (node (lf 128107668906181) (lf 111055640870954) (lf 128107668906181) (lf 128107668906181)) (lf 66528305913909) (lf 6862900449926877265948)) (node (node (lf 1319065) (lf 1044912086343565324) (lf 1319065) (lf 1319065)) (node (lf 14027399313) (lf 1107996566927278154) (lf 14027399313) (lf 14027399313)) (lf 1056895) (lf 9372062974519473537064)) (node (node (lf 3288702993) (lf 111055641034766) (lf 3288702993) (lf 3288702993)) (lf 6241820749) (lf 3326251) (lf 2214707208)) (node (node (lf 8389107757) (lf 882795691481808932) (lf 8389107757) (lf 8389107757)) (lf 62129453998121) (lf 3408241) (lf 17247387690))) (node (node (node (lf 1761433) (lf 127550328487944) (lf 1761433) (lf 1761433)) (node (lf 128657491853515) (lf 111057922768938) (lf 128657491853515) (lf 128657491853515)) (lf 69826975031351) (lf 8043744272225569259548)) (node (node (lf 161631296618535) (lf 8560199054298754662412) (lf 161631296618535) (lf 161631296618535)) (lf 14564368581) (lf 3514795) (lf 9150548926545760272430)) (node (node (lf 3959873587) (lf 738675008532152346) (lf 3959873587) (lf 3959873587)) (lf 6375989279) (lf 3178821) (lf 141296640294924)) (node (node (lf 17114325179) (lf 1107975676205875236) (lf 17114325179) (lf 17114325179)) (lf 7315742763) (lf 3408249) (lf 10805100594)))) (node (node (node (node (lf 1207006484530069517) (lf 141303619682412) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 2105505) (lf 7248101414) (lf 2105505) (lf 2105505)) (lf 17114685647) (lf 8043492064049366286352)) (node (node (lf 102265185861787) (lf 134148204101640) (lf 102265185861787) (lf 102265185861787)) (node (lf 936861435992506508) (lf 1098989367538040882) (lf 936861435992506508) (lf 936861435992506508)) (lf 9445854497302812360920) (lf 9297996769550045495326)) (node (node (lf 1044936280432255140) (lf 1098968476816801806) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 8120901719) (lf 3473689) (lf 8043708259921224646714)) (node (node (lf 3825655833) (lf 84667093368858) (lf 3825655833) (lf 3825655833)) (lf 1777873) (lf 3457359) (lf 141302814277646))) (node (node (node (lf 1216014783430770703) (lf 127550328258568) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 179226167279687) (lf 134148203790374) (lf 179226167279687) (lf 179226167279687)) (lf 7986913395) (lf 9372080975723843518480)) (node (node (lf 10551960982613844549658) (lf 76968632827916) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5436465169) (lf 9076897070334237114436) (lf 5436465169) (lf 5436465169)) (lf 2072701) (lf 9150404808059149271080)) (node (node (lf 96768634421388) (lf 107756703334414) (lf 96768634421388) (lf 96768634421388)) (lf 6376087627) (lf 3326245) (lf 9372026965513663807564)) (node (node (lf 3959840811) (lf 1107970178647900186) (lf 3959840811) (lf 3959840811)) (lf 15638241477) (lf 3260771) (lf 1157559254988521498))) (node (node (node (lf 14295474329) (lf 90163309215752) (lf 14295474329) (lf 14295474329)) (node (lf 127557845983428) (lf 107756837699626) (lf 127557845983428) (lf 127557845983428)) (lf 13724936101522781667380) (lf 6715398554930970476572)) (node (node (lf 1315079681447624741) (lf 76973062111244) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 16309248213) (lf 2105599) (lf 9371864818334892130348)) (node (node (lf 7583703057) (lf 111057922768910) (lf 7583703057) (lf 7583703057)) (lf 8389369885) (lf 3326259) (lf 10804936712)) (node (node (lf 12685058221) (lf 1098968476816818212) (lf 12685058221) (lf 12685058221)) (lf 1621361843598065704) (lf 3506545) (lf 8657616938))) (node (node (node (lf 117659959279768) (lf 107756703334408) (lf 117659959279768) (lf 117659959279768)) (node (lf 59928820162635) (lf 1108013059601661994) (lf 59928820162635) (lf 59928820162635)) (lf 140204444672215) (lf 9371927859933582409756)) (node (node (lf 26940786663461) (lf 1044912086612508684) (lf 26940786663461) (lf 26940786663461)) (lf 16443482325) (lf 3227913) (lf 9371864822732938641460)) (node (node (lf 1482805) (lf 84665751093274) (lf 1482805) (lf 1482805)) (lf 14967070879) (lf 3293509) (lf 90170758299662)) (node (node (lf 466993) (lf 9002893903664964468772) (lf 466993) (lf 466993)) (lf 1925323) (lf 3506553) (lf 141303753916466)))) (node (node (node (node (lf 112711552966797) (lf 693631310173929480) (lf 112711552966797) (lf 112711552966797)) (node (lf 1459212463857270853) (lf 111055640870950) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 17114456239) (lf 8043555114444149587984)) (node (node (lf 119859250970779) (lf 76969169502220) (lf 119859250970779) (lf 119859250970779)) (node (lf 1695823) (lf 1108019656671526962) (lf 1695823) (lf 1695823)) (lf 8523849835) (lf 8043708244528061857822)) (node (node (lf 1417261) (lf 107756703236110) (lf 1417261) (lf 1417261)) (lf 8120901705) (lf 3391773) (lf 9371927876426256826426)) (node (node (lf 8120639513) (lf 1098962979258777626) (lf 8120639513) (lf 8120639513)) (lf 1712289) (lf 3539285) (lf 738678859909857306))) (node (node (node (lf 44531361898509) (lf 84664945688584) (lf 44531361898509) (lf 44531361898509)) (node (lf 48933166964805) (lf 1098989367538040870) (lf 48933166964805) (lf 48933166964805)) (lf 7986896947) (lf 8043492068447412797464)) (node (node (lf 999903581619609754) (lf 909804095509151756) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5436416017) (lf 1107996566926999622) (lf 5436416017) (lf 5436416017)) (lf 114852675792886373586534460) (lf 9150422822457658785832)) (node (node (lf 1433647) (lf 7248166926) (lf 1433647) (lf 1433647)) (lf 14832853147) (lf 3326247) (lf 9372026969911710318676)) (node (node (lf 12752224443) (lf 9076707896060143026202) (lf 12752224443) (lf 12752224443)) (lf 15369543845) (lf 3211625) (lf 10805100582))) (node (node (node (lf 14228357272) (lf 3355754504) (lf 14228357272) (lf 14228357272)) (node (lf 50033081294923) (lf 1098986069003108394) (lf 50033081294923) (lf 50033081294923)) (lf 9298276040563618382004) (lf 7600896313666168111132)) (node (node (lf 1315079681447624741) (lf 7453367388276404027404) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 16242131156) (lf 3187075) (lf 7896026214343152943150)) (node (node (lf 11879686289) (lf 1108019656671526926) (lf 11879686289) (lf 11879686289)) (lf 14832853149) (lf 3359031) (lf 127554154201096)) (node (node (lf 4228341815) (lf 909817289648717860) (lf 4228341815) (lf 4228341815)) (lf 9150666052579048063176) (lf 3309941) (lf 141302814277674))) (node (node (node (lf 1777817) (lf 7248166920) (lf 1777817) (lf 1777817)) (node (lf 59929625469003) (lf 107756837699634) (lf 59929625469003) (lf 59929625469003)) (lf 9372063017957968232630) (lf 8043555122140730982430)) (node (node (lf 26940786663433) (lf 84664945688590) (lf 26940786663433) (lf 26940786663433)) (lf 2007253) (lf 3244301) (lf 8855337975369133785142)) (node (node (lf 93091568025198314593337380) (lf 1044919782924927002) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14966972575) (lf 3227975) (lf 17247289358)) (node (node (lf 1564849) (lf 1098968476817080356) (lf 1564849) (lf 1564849)) (lf 59930564993069) (lf 3244411) (lf 1157552660737228868))))))
set_option maxRecDepth 524288 in
private def p18518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c140018b690c4902ce14284d709ba1c3426d870f04521c141e5831f09b21c4426682150416165406b805900ae1bd432d81cb0336124c05985ef027a13a40698b4e81af0a1426b84db0e1e136406b87108b2b007c14284d709ba1c3426d870f09b21c443688403102e035e22680590de9007e14284d709ba1c3426d870f04521c141e582bd09b21c442668449003e0ed41ef83af08ba035c36881510806073c21885cf09d2180c25f835700b6196a06bc01f076a136c26c84dd04520f7c1d7845d07ce08445aa401b801a135c26e870d09b61c3c114870507960c7c15e84cd033e124c2f884eb0166031c286865b003618940ab804a8167003426b84dd0e1a136c38782290e0a0f2c18f84d90e22133430280b30802189400e8706803f112414282e309ae137438684db0e1e08a438283cb063e1364388839d0726203c20184010da21c1c2ca829d001a007400f86250cb602cc0ce819b0d721bd407080d68b2b0c14142c4d709ba1c3426d870f04521c141e584d90e221c24225828504622cf41dd8812850b136426b871109b61c3c384844b09ba1c34114870507960e741c98211050a1c1c14e800d0b2a0f6c40b84030da2007400f86250cb62ddc345459587260e7426b84d90e22137438682290e0a0a14383829d001a136c38783cb042a084440784030da2007400f86250cb61a2c0ce819b0d72120c37a43db89ba136c26c83b508b60ebc1ef428588020874400422989ae136c38784dd0e1a1364388839d073208a43838401050a1c24225881706aa096c1da8b8286ab0eec119428589ae137438682290e0e0ae426c871108020d5426d870f099a0e741cc83db043609641e48b4b0c4a055c21885cf09d2165414280110cb6016c18286f5089a205a5a5c39d042e085402743db87320e74129422987322d2c26b84dd0e1a136c38782290d720f340ce84d90e2213341ce83990e12112c18e8351092617bc274859b05da086c129422989b613641ce8399042a08445bc8b7f102e0f6c1e4825b022e089c114818908c90f6e5bc8b7f102e203c1ed8b8109b613645c1c44508b52e061cc8b4a96ff135c26d870f09b21c441cc844b16961c225bcc39d07322de412940b389b2135c38881d106ae137438682c102ae032426d870f099a085c059468b89b2135c38881d106ae137438682c102ae032426d870f099a085c225831d0167124c2f785f109d213ac28f850d0b4e02940238383010202cc5a8868a96f3135c26c871116f2136c38784cd0436089c384844b063a0d445be83c9092617bc274859b05d92df61ce839904b12dee28684eb00fb145403e4b7989ae137438684d90e22100c36884db0e1e08445bbc19d03361ae45aa86f496df003400e862501922dba5bac23716e7088c5b8caeb0af52dbe160804a96db144c03d460583a20d5c24984bf0bde18143014b6b95b6046a5b4c39d042e085400e805096cf2d8c1124b6587860f825b1c579163b2c3c06e47ff888a1bca3ddc53901e115de29a85378b4615da06bc7bb0ffe035c29b8b1d04492d8611382508a3713c428d4b5f86ae029a5aec22116b70e942b787e38bf616c2214c7e30ede04943de442788520eb42134af984fa2be2279c5fb09e52c4e29f8b13046d2d6610a8203028d2d5e0c4845c86fb135c1be83a096ab0574070810e83c70c5c269819903c611b40fc8491168a15925a5c2c916952d4e5a180a688470e2c26b842296a3080c1c580be96930edc119435f819a0d7c5a44b4f8ab2060a5a6c3b901d12d2e113825296930dcc1d046ed858a0dcc5a486ed074209a41958232886713742194b4986b20d6c1194ad9874a2b6408c46ed858a0aca34dc34905b51a0e34d802f005a1a0a34dc69b00561bb2241c0e1022d108e15983f7084511fe23f83af09052d1e27885ae968b13ac2f84b438706147c30285a4968318142cd45ab89de16ac1c146078c12181a59fc1b914952cf61db823096770c140c54b39814e060c29085f30ab52cde0eb818a95ef2bdc08d4b3587de2812583c3a5160e03ba599cad10b192cbe0e88b2e96630f1c1d945078bca141a264c4cf09912cbe268835703f2029c2b186050a3d159e26a842f03f2174c2ea8566965b0bf416f4b2b8bca17fa594c5450b8b17ec2e24b27831203aa35fc3c709011af621c83a48d77137426d86bf0d760f2c35e4ae9888e2ba2592c5a30b052c8e0a1811c96430f4411b4539960614e22a7c2fd05b9139e273854e963f153c1108b1d89ce15e258dc3f504ce2bdc08e4b1995e608d258bc4e70a7d2c5629f82391627139c2c245058bfa1412588c2a916211c2e26e84db079e0f443854b1187da2bee57d83a48b1f17942c74b0f89ce14da586c28d04652c2e06e8b030a892c261d28b078a7617f42d94ae989b6135c5744b0585022bf2581c5fb0a592c062fd84fc95ff0bf40324afd87da1396272826495af2b5c2c746f389b6136417f845a8aa717342a9446f88de1bca57dc5b90b22099a57cc26515da088257bc54d0b23168c2c844e58b220e9427285b895eb08e4579cae10b192bc613d8aef84ca0894576c58b15d717ec2b74ae9862611f2573c54709c214ec0774ae584f60892571c5b315c317f42be4adf874a2b6408e45498bca1522271c4e315bb16d41d24adb874a2b662a48ad78bca16d256ac0f315a7151c568c5fd0a75) (ReplayFast.packedGroup 6 0x135c26e8b59084d007e26b84dd0c6a011432680c7001a1b34000815300fa13ac286801f009501f600084d709b613743a2819f0642031c03e4047818e17dc277804680db1cfc02d86f8803f135c26e839d042a085c027863507320e2c15b82bf05761cf4396801f05660a341294045801a136426b84dd0e8e136c3a284cd073a085c10a806700da01bc18f86ad000611fc3a0804f0cf2030c0cc81e5062e0dac236863506ae07445978b53008a1d921f3c4d909ae13743a384db0e8a112c226873f00b21be21f2c6090abd0c7e26c84d709ba1d1c26d874500ae015439f844b09ae136c26e874500da01bc001847f0e8211b440d40a783a2029a142c4dd09ae0a141e5831e850b137426b82850e590f6e10a821109050d3e171805e845313b428741cf8c1214a20a8c58b09be13f400c40b3803e137426d84d909ae13341ce83990892072c17f801b03121ffc1da82291002203c403825104821ca43968733069e0ae40a880b30da905460a881cf097e180c27485cf085908a617f84d909b6006c0c48229003d092e2fe85e2845302cc26e84d909ae08a4125874686ab15dc111431f87a21b3215ec3bd01d10a161e686c680ab136c26c805700aa006a125c4050db508a626e84d70802101c36c41cb860a0d52023c51900f5007e26b84d90e76007c26e8737008e100c05986d6808f007c26d84d70e72136439d82110416011c0c5824b102d011e0e580f5008e137426d83b507c20ebc37941cb803e1ef402384d709b61ce426c873b03961cd4225881700360d541ed8177100208ec10fc13d0441072e00f87bd09ae136c39c84d90e760b8c0e588010306113417f88168397007c26d84d70e72136439d81cb0dee11341828816839708441058b3a8307089409ec57701b5038e00f84d709b21cec26e8737042a082c09e86d7080610a2023c01f0166007c26b84db0e72136439d84dd0e6e085410886d70806203c1e681170d91007e26b84db0e72136439d84dd0e6e007c36483cd008e1b5c07384030772203a070cae30749011e023818909b6135c39c84dd0e6e007c36483cd09b21cec07080e30972203a071c4db008e038c26e801f16c9038602380e309b6135c39c84dd0e6e007c36483cd16ca204a023c4db09ae1ce426e8737003e1b241e684d90e761bdc074844d077a0ee4409401f803e135c26d873909b21cec023844d08961bdc39a80e100b6009a023c4d7073a085c10a8047009e18ca058c0c51671011e26b84d90e76137439b804701c21b5c2018189102d011e26e84d70e6e0b040ab80c9003e003406984db0e72136439d84cd0dee072c0cd821f0c96060c2ac855b09d213ac28585630a42011c0fc80b116be19aa058c4db09b2135c10b80a900ae2d4400d869d01621eda10fc4db09ae1ce4190819b09b21cec0e580c901a6060c2ac84e916d9007e10a820b0272007a0f1c2150422045200fc01f09ae137439b84d90e761b5c201881702ff0ef4593401f89ae136c39c84dd0e6e05fc1e686c903c618cc26c873b089a112c37b873501c21b5c00f805b0cd5078e1ce8217042a01420bfc4db09ae1ce426c873b09ba1cdc0bf86f7043e08a407081e30dae19ac201881700b6112c39a42298452135c1dc84db09b21cec26e83e1078a0a1410882030326000c15e84b90f8a063c40c42bd89721fca142c22909ba0ee426d83e1043e0af43fa421f89ae05fc0c486f683c7135c0bf86f709b21cec26e8737073a085c10a80e10dae014400f863282ff08a41dc84db09ae1ce426c873b0422080c0bb844d02fe205c22e87f30886206414287c482ff136c26b84d90e7605dc11483b909ba1cdc108820307f205fc22e83af086a110c1ef819300060e9411d817709b2136c00d82e30b62137c2b7821f02ce0c143f6417f89ae137439b84d90e760fe426d87390336072c226817704520ee406984cd07ca05fc2ac84e90bde124c246831f0e4e10f41d280e907b2078a1f2c22909b6135c39c84d90e76113426e873707f20af40f183a5087e2ba440d42bd8422080c1e287c910360a160c9818f0005078e2d984e10afa14ec26d84d70e72136439d844d0e96072c11483b909ba1cdc1ce8217042a0f841ef80f5047601443e4863301de03c40ab81e3046e2022114c4db09ae1ce426c873b09ba1cdc40784030dae08a41de80e31026092e22686f68453135c26c873b101e08a425c88128453136426d844516ad05561d28ad704c50426110857701b1035e27685d2816708541058134803f028408f8403001e00a43b7401d87ce0e9c1f2401b88ca0eac22f400389ae137438682290e0a0af426d870f0796136438880030da2100c2668151086217442758515016619140cf80c7063e01ea001c4d709ba1c3426d870f04521c141e584d90e220854105801b089a1bd400187070802203c09a84dd09b6038c07083e68007135c26d870f016619140cf80c704521c1418f84dd0e1a000c00f801d0c4a055c5bd8b6e803f000c26b84db0e1e1364388801b089a1bd40598645033e137438682290e0a0f2c18f82bd073a0e4c10a820b053a04f410d80d301c2092c35c858902aa042427885428037135c26d870f016619140cf801f09ba1c34114870507960c7c15e84d90e2213341ce8393102e124c20085f50e0e13b42c380030496006c10d829c8007135c05986450452)) (q (ReplayFast.packedGroup 6 0x12a027c0d1009d02b606680ac891b0fd4132448389b61272237c4db093511ae26d849888cb136c24b40bf819602fa22fc4d70995113626c84c488971364261443189b213020b1c0d102c5041e08381f90aca17cc2a0442f83f20e0c5a3856a87a307e42b6856a8703046c0b480dc863f03f4078431987e20fcc1f58a6e853b09ec110421587320362108c5b10749082e1988afa84072dc411b41e395e6099a034c24100a32dcc11a404596e2088201ec4b90811007e2d1850880070f0c0f1801f042a080c034814709ba135c10883c3078e109c02287c307a2201401e8193053e0c641838002803f007c022c215040601a40a384dd09ae0f1c21380450fd21f2c3fb820b028606dc14e401f808a082c00f805107020d1c026c073013d007e1e484670416080c108819309b601345be831f0d7611ac00f83cf0e2910a624484748847040c0784401868e09c21fcc5cd0bcd0f9e2e686008417082c10181be87b703d458343d995b62c8a1e8c7df02861f0a1e6c12702350f2e13d8afc873b03741ccc3a50fc614b21cbcad10ae10e4e5ad822487170cec57d42bb896a0a1627185fe81bf16d435e40a781fa037a034c3c70f1611043bf82110406064c3ce818f050a0f0c26e84d7073a0e2c03482b30f26109c1f8813f05d901a63cb8791075e0eb41ce839907020d1c183826f05be01a407880f516c20c7a034c53f0ac217ac29e85a30b061e5c3ce823708ea090403480a6850b1e2c0298774803f007c26e84db050a128c35d872107a21c4a142c4dd09b6136415d41f7964a08e200fc4db09ae007c14281f7079e1cc21c0c3af068e0b8214ec2030422064c26e84d909ae1bac37486e70dba128437282690dc6100414e43518b6e0e9218fc4dd09b60c7c38586ff079a1c02034c0690f190c7e26e84db0d6a1adc1e586b2863b2c2407841f789b6135c14286ce8007136c26b81f7000611ac23486de8007135c26d81f7000611b43784319962a03ca176cb0901e50b462dd83a4858b16cc1d242bb8e861b2c1e8872a853b1f1440c818f0fe5096e13984e484af09041104255874a2b8c11a4045873a0e2c1598044842f1a0c31741f78dc211bc377416385a2058c02741e584aa0e5c12b419b85920d6c1d0415389aa10ba0a7c14b085905060e78510822f0e141c48298821f0c941bc82c50741038e18c807a8173111417f82de816705042b340b1962603c2053c79b0f2e12243ce407d851a008a038c443076a01b61e283b280d30eec03e40598b5a149202ac4430765010e02186770cd2024432a404380861a64043871e80a301440dc81bb0f9d01463d181b70f4d013600f84db09ae1c941e686c08087022c04286a8808306ec08d403d8f8620540c787f0803f010400f803d00861dc201ec04d003e0e4c26c84db073a00f400d8305053900f626e84d7003e0e4c01e867900b61cfc08784db0e8a0154326819f0642013402084cd073a0e6414e821b07760bb4118859b04b213a41e485ef0925010e26b84dd073a085410b801f00a218d40208042809b007c10b84d709ba02cc0208771073a0854028863500871d8c01d879a8083135c26e803d0cf213643a384db0e8a112c226806c807f0efc118403d89ba135c01e84e9007e1cfc28f84d709ba0e7410a8217003e014431a84d90e8e0d5c0628393014e004407182fd053900fe26b84dd073a085410b801f00a218d42cd851f09b21d1c1ab80c509b61d141c9844b063a029c176801104360a74071403d89ae137406284db0e8a144c01e864d0642067c03d403d803e135c26e839d042e085408b84d709b613743a2804d0e820c5c2d2852b09b21d1c1ab80c5003e133401e81f10332000c03486ad06d60e0c05c8043007e1d3201ec5ef09ae137401e86f909b61d140268741062e01042d285630a5613643a381d106ae031400f84cd0416080c0fc83e7091e11b400180690d5a0dac0f083830e4606f4040825b016a010c3a6404189ba135c0fb8153029e1b3436c84d709b613743a284cd07ce0104249404d89ae137401e86f90bde158c26c874703a2031400f84db0e8a13341ce8217042a01ac03886ad000606640f281f907ce0164028873f0c6a0c740a9814f09261b3436c804187920f6a01ec5630a56144c26c84d709ba1d1c0e880c5003e136c3a284cd073a085c10a819b057619340588381062e1d0403580710d5a000c0f281f9009a18d402084dd09ae07cc01e80b900d61ab2020c4d709ba136c3a280b1062e1d041c08513057619340cd85630a5613643a381d1018a007c266806b00e21ab400181e503f202e4020874c84b7169429584d909ae13743a38357018a007c26d8745099a0e7410b821508da000c03486ad06d60e0c05a803f022f013431a40b189ae136c26e8745033613643a3844d099a17bc24980b10792135c26d84dd0e8a05dc050801f073a085c10a821100a218d400880e3022e04541424117873a0e6412d822700c902c61e484d709b613743a2819b09b21d1c22681d106ae007c10a82110162034c3a68117020a1b3215dc19b018a0c8403d410f89b2135c26e874706ae0d4433c805b0e7d01f626d84d905f62e0a00fcb4b003d012e26e84d7073a108c213401f803e0854108804b022a137426d821504220f0c1ef83b9021d012e26e801f073a078c1ec8215040601140a38422808b) (ReplayFast.packedGroup 6 0xf242fb85d70866123c25c842d0d26021c3314085871a0804021845f08ce0e54104844d01a20e7c10980cf029210cc1e880850c521c74323871b0e32067c1908157058206440d8c51b00f5021606880cb018206c40da863f010a1a94353861706de1a8a1e8c0d10182033406786610cea19cc308863b0ce206c40da836f89a2067c190815705820f440c8c5f90bb2123c25c842c82930e34100804308be119c1ca8209089a032c06683c90c0a06e40d881b5097a052433980850d49052631f846701a2030406684d3033e0c8424885ed0bea17e41f280d707a21bcc2ff86f5010a0dbc1b586110cda19bc0c88149083e11ec32b46f581a2032c30b815302921a8c20a86848de7034406586f3010a185c0a982b70d46104c34f46f381a203343088153056e19c4209866c897b06ec1ca8209089a032c06686f30cea12f43f046f3810a0d5c353463f81960334067863f010a18ea2ffc4d3033e0c842ff84908c0b034406580c1019a033c34886290e3a1984323871b09a20d5c0cf8321092217d42fb80d702a61c64209871706de0adc2d540438196033402183950412113430286f301961a4406680830cc1181606580cd0956128c30246f38196033425086558caa1a5a378c7ad0ece0a043d846ef887e10ec50646ed866209c2296c2410a590f361f783cc87fb0ff422b42c384de0b0c13846eb86b60a622b1c3bf0ac51ba617180648dcf10041a386e587620b82371c28d04d51b86110826104691b7e1778b3c8dbb0bcc18682da8db70fdc13846d986c610c236bc12f01b11b5606880cd00451b461a387728213090c07d810888bb125422e46cf878e111c1d946cd897210e42b046cb891a0fd457b46c9892a0f8a363c11f01b904ee12482410eb504de09b82070275054e0ab82c102a51b06098813303851af61ae844c8d3b0dc434e46bb84fa088235cc4b908ad1ade1248220853700ec004429785360e4414b46b584860882356c33d03f51a76192819a8d1705740ea81c28cf306fc04b467784820f5411a8b250b810de61bc81fa8cd72b44570823708da03c2237c32708dd19a6189844705b9170e1f781188a4b040c1eb85c301e1057e013802302be013a0acc3f7051e09b2001c00302b10e8600185248337000c0cd410f8006043a1afc0030dd90866001835e83f7000c1d041c3800608620e0c1c103f6070a333c273053e09b232dc5e308a5181630286a68cab021c333464d8a6e177a2a1c457163a178209ec13d0445148e016802b0a8508a611485228c97040c077464584e6158a31ac30705c118ce0dd811c8c4b06dc56f4609887a0e92302c71d010a19d2301c39901b5180613e81548bff2d1424945fd8a6e088a2fdc0a9004d17ce13d82210a6e0fb41d245618ac2103a2f8c3cf01b117be19884b28bd7130420645e781f602c22f2c34704dd16fe146826c8a3b0bfc16e41cf855216fa001cb590005012e052851d039e012a2f1c49b042117760db811c8bb710dc1d2454387ea150a29cc0fd01b214e407745c3962e170a2a1c54304c517561f881548ba7090412a4471891211c22e8cb63044110a621b84288b9f2d6c11143f988e60fe41a845cd8f7603622e3c2c5096a0f5a2dfcb1904c516f626c85848b7709cc0aa4215824a085229dc53b01dd011612080448b732dc411a4045808a08d2056c0ad03b2018a0eec1dd02711626171858887b7050c1ed45b782522daa2dac18f01e116ce18385b185c60b72012c04f004916be19880b88aef09ec2bb415983ae056410c45ad8912114a1edc3db01ce047c56c45a9850209ec45d45a795ba0e942c78b2509d1169649b82431061168e12282348b430aa4131459b823e039a2cbc24310950a76124829c8b2b04a400b45438a86164a2c4c33105bd13a615484e90469161e17e82308b0709ec2becadd074a163c29b857784ca15ae198856a8adf0bf459e456d860e08da2b5c2df05c608922b4c2fb0461159617c82de8ac70bf411945618b8a08422afc2fb05b9156e57582208ab30e9415481f68aaf2c9411b4247848e2d0a2a1c4e70231150607d80d88a7f0cc4133453b95a60462265c14301e5125e26584968a5b038411b452b85c608ca294c27b02a9149e5ad829c8a4b0edc59e822f06460d841d0452182f2037228fc103160d146611d82e30461145656e81430a920462289c241046d14460a181188a1f091411b450d877e047c28680f501cd14361398405045e08ec1ea450b8492211a284c48908a9140e1548af504c5140606b815289ff0b2c02744fd852608ca27dc03b002d1096093842489f3090c11b4425820a036209fc13f0856109227ac5730982103a278c489058a092c23a44ef896e10ac20444ed88561082275c1290502103a274c263047609cc117409d81520272271c28104c51386154823889ab02a4032414f89aa053a071c0c701c512462698490814b031405240a3818a028a247c4d3091d01ee063807a885b135421644df8ada149a26ec5610aad136e2b0850289b3158427d44d78b461402266c5a309f1132e2ea8596898b17cc2d044c38b9a1772260c5e50b8d12fe2f284fe896b17f42df449d8bfa13d224dc5fb0bb512662fd85bc874b16e41d243838b5e0e0a24bc5a90705124e2d3838283f316941c140b78ad207e205ac0c30169012e06180b68093032402440038006))) (q (q (ReplayFast.packedGroup 6 0xf94488441988320eac18382e106620fac25c835109860f9c2288469095d10660f8841787d60e920f8c3a9164a14dc0f844038a6e0c261f883a4803b100c00e8309082b253c1f2895088070074201895912b60c241f24403803a100c184836e880f0fb41d285370b220fb4203436f86de0f9449983f5074a14dc1118413848620e2203c3ab0aed0ff60bc83fb880e0fec11285790aea2c3c26183fd01b90fee1ff83fb0a85101e1a882d10726130c5878457080e0372208c18d02e9100e1d58911122a0fb42c1436f92ae24c409383ef05a20e4c587852106dd0f961f6827b07250f7e12085ce86df24ec13d893e86730fc41f58956803b007449c890f12a605e44a8892f058306dc1b7426387d6254200ec01d126a250448b83f305a2139c131812712b5098e1f98159836e046a00ec33904360eac1d483c103e60e9459282c102f20074171806105ba0c1c187830b04720a7c1368159051207ea00ec3a904c6007413642c183e60e9459283ab125624fc160812705c6004410e83d18ada0b7219cc3ab121624240db83f306a20e9426183e7164a245425c84b30b120ea425983390dd90df602988fe86df049c58583cc80c3033c0668060869f0eac16f4335890e120200ec29f07560e9c1a882d1074a130c5878b2508aa036c11c8235090e03d4183823b08fa104c00e42c1875225043c3893f058212e41a883a50726130c592827308a20cd413643398eee114419ac48707560e9c14f82af04720c1c17082dd08fa0cf4179837c86130b8c33442d9848603ec09e42c187d624fa15bc28f03f5098e139839303e70fcc0f941f5926a24cc16f84b90bdd07ce1f5893283e308e4333822483cf0fd41ed41e187da14a20cbc4370b59052621b850882730fb42754113888a157a017c3c5005d04461dd85688183044c1068110816f093c36f40a58252170a04dc3f504c50246120808b8cd60f5a042c3310c6901f6124822280870b04021407195a205bc079404b888e0c4c170404382ae10b2015c2fb0053111416f400f8196033404d80d104120e5402187b10f4200ac038800f023e049c014804b0f3d003e00782730daa01c2007c02b019a034403e86270c62003c307407d8412084c03e8135005603441ca804b889a0214025808b09521284316408b8c5612ac31b404b8086032c066809b072a0824226802b0f421ec41c6820108be022c06884430095022e1e3802b0086032c066809b0f421ec4068808b00971ed425c804b0c55022e1cf8395077a0ecc1fb829505f6116c04582d8810b010c06580cd013600ac3d080d10c52012e0db87a4801f003c0f0836900e20034021804a80fb01c4006802b0086033400780d10c3a187c30581e106d2012e1a681c5009501c606580cd0136010c0158213041204e43d887a10ece04a4068861d0c3e03441048395089a12a4310402b8086032c066809b005601c43d6827307ee09ba038c27301a2033412e80230de100ae06580cd0136010c3d887a101a200ac08f812900421d9a02cc43f15b900ae02180cb019a026c3d0800f00561eb429187728057010c06580cd01361ec406882130412016409c807d0f521e841f7800f0ee60334067802b0232153429b834f0449016606580cd0136010c02c87670ee600ec3a9405981a20334010402f876a12541ef401187d61b32007c0cb019a026c02187b1001e12e43da807108060e341048213040200bc02c86910cfa1a0425080110d3101661c680cb0412084c10084a9094619fc34286a90023117c20e8419002100be06580cd0136010c3d8800f09721ed40388403071a034410482130402021425484a30c2e19fc354802f08be016434f40858196033404d80430f62003c25c87b500e2100c1c680d10412084c10086910c2619f4250802f0d321a3c22f80598836105c008c44307660ef409a400f8196033404d80430f620fac1ca8209089a01c40a487490d4e1a5c1a684ab038a12b43588085001e06cc3d2400f8196034430c8157018202dc02c80a5001e00442b04085819e032c3208197033e1a2404286ae80e3010c06580cd013603441048395089a079c03886a70d2e186425586b1082a0244017868680e3084c1cf80cb072a08242268043019a026c0f384330f620e3410084b90f6a07c434884a100e21a620f8c38d0196080425484a30d5201c622f841100e1079e34986a309521aaa048c0cb08260244350419180b2028a0a4c0cd019608241ca8149089a194a017c02f0ee5052606580cd0ca212a4327409184120e54226408b871a080423b845e810b0e34100847908bd010e1c680cb0402033c021845f010a11e423b8076810f124c2628308810b010c1ca8209089a032c0668085010e024404584a90ca5021e1c6820108be119c06880cd03ea05240c881f1010e183416082b70cc6104c32f419183220c840cf8395041211340f984d106720cd406880c1019a0e7c10985ff0b560f242fb8433091e12ec21781e7010e18340ab866283cf0344065861302ae1a4a0a4c395041211340f98191071a080422f846703ce05220fac0cb019a1a54043866483e7032c066865483cf034406681f1010e079c30686590582105433141f181a2032c30982c1056e1a4c209868e8323032c06680cf0c72021c31e414983e607c40fa8339066a032c06080cd073e084c19085ff0b56) (ReplayFast.packedGroup 6 0xfd408c463f85521dea311c4890a49185613986ca8abb04ec3fe82450eb114e656984ca88bf032c0668209040219e2225c1430a710c0e16a805e806303440658030842f050c077413b82761d7c121880280631a0c10b86230062185210bc0d10196085a180c301060607ea0d5c07d0c9a05220aec1ab02ba0452196c3b90659101613e8aee865b2d3434580ea829f112c35e814f08990bde194832d05b907760dd81b712c9071e35f845e83330efc073418182ba07720a7c2f70051011607e8241008a19dc202823500a20ae42bd85851606126458b80db07ae03c407781c70332113c0b381810aba035c0a74405808a101433b42b783420ada2d5c5ab023101e626685370016088c03c82e300c518de51e8a2b050622fa030c0610c6d18f61ad8269069118ee4b784b912e118e622282dd077618aa0afc023058e057a1d6c3af075a09bc16f82e106c218de19183788c6b014c507462b8c5608c2319c27d09c918c613e82648c5b06fc0f6809884e31a74145810f04e118ae119869d05bd18a6146822e857b062415e45e78152009a284c2430bcd134628484d088e310dc238445d876a1172020c3f30081184e1da86128c4f0fcc31943e587ee0f922bbc3ed0aed188605480968c3f069c0c54619872e01f214dc249020a0a6a30bc0fd0b99107e0bb841e88bb110c22e4055878e0152309c443092a116a131c3eb04c518461f983eb14cd183e1f983f114c5058607a86c8809f0584027460d84fa230a305c27d024a1b2a302c53d01e117fe0dd8b228bf305e416045f787ee28fa096c177025917d62e2840a8be3110c24a84608a7706240bf80e9023e03d429d45ef867609922f6c43d14a911be21c894088c7118c22d81a908dd17ae21e89ee8bb310f44a145c3887a289a2dcc43d134116b64b983b9138910b6141812f085916ae594840c8b3f049c08c44df89be167a2c4cac1076a2b0a2b6c179143904d60ff81348ad310cc112447d890e131c23e455f93520eec4e341e38552078c27045438a862b2c1db8aae8a870ed41dd8aaa8a6328141de8acc8a5314c41dc85288a6314c44b6451b8a360ee41de8aca8a630ed44b84529877a270a293cac907722812291cac9076a2b3228dca07076a280a269c4d312dd14261de83bb12cd13fe4fa83bb141513ae09484ba89a70efc4d444d192e20efc4d544ad895a0842142c28504c513161418256897b285c09788b689770fbc08d40e5822a0392256caeb04ad12061218480825b12dc09644a387d6263a248c17701b512062dc86b488a7090c11a442d874a2b74108853709822c0c2168220886717ac2b9442d8be2103220ec23b04590ffe14f8050843b03f407d883683eb02a402f4027804213fc01341d983ae04d20dac18b03b2017a0a6c249020a04f2083c1d903ae124410381d903ae013c01040f981ba0ffc35a401d803a128c171810701f2253c0a6895081f3041c1d580f912b210b420e40f9836a041c07c412b834e017a07cc1f505ce0b941d582e305be0cc416e830702ee086c19c821106a20e9458183e7164a164406e80db047208dc07b80f9043a08f40958957091a24ca095c11f06720b7c198812b015217ec19f836d80420b2c14a4263897212ca0fac3ab05c60b7c1988480836b041c1718923029a24920cec3f10a5905361d582df06620f2a096c0dd081e1304298410787560b8c16f833102ee0d1c256810712a2098c1088b0308660372083c3ab05c60b7c1988347095a05dc10d83c1097a0eac17182df067a0b741b883a905ca0b9c08383eb0f320f9418681fa820f05dc1d582dd05be0cc41a383c9020e0c1c1088351074a2c0c1f38b2501ba036c11c8237029a03ec07c823d107204ae09681270f061e040fa8901036a12e4217836d095d041e18387790efa249447f83eb097208441a883a51606126c1f38b2501ba036c22984b3046e04b4095819d036a090c08344ad922e23f448a83eb09720d441f384b303762422251c01d0946243c4a9817712a212e422b892f0bc2049c58e44a3803a05dc25184ad097612f64ad83eb04222c0c06e8127126912ee00e817705b20fec41c44ad924e0fec49244a3922a245c25184ab87d60842251c49b0d71128607084f889270a540af4491804e0b2c01042b783d2070a144c289056d120648a83cb122111ee1f682430a4d0de613882c306f111e617c80ab00c911de06780cd00b910c61ae843088d30c4c2404433824e24ba105c30704160b8220ac24304450d6629a80da80c30d641b0826e803b018400e82e300ca02a4482805312710186030801d08290dbe1fa82668433088c576826680c3018400e826307520f941d5839304e609bc19e83410f1e07ec0f8c30d05e60b7200ec01d03e20864030836e885b0fb44ad441d874a14dc2c8857712b50dbe17183ab06de0b8c20e842d106a0fd4417442d848603ec11b857b09e6002c20fc07900c5107617183ab074a2c942c882370486087416f833104ca20d220dc3ab05b90186171806107520f941d582dd05be0dc418686ac87cb0abc144826c86df0c1c16e421985c6019405488ff03e7014c48e41f183e2256c20b85370446090c41d41f186de07cc1d483a5072607c4139830704da0abc1d4826f04da0eac0af82dd05e6086200ec01d122e243c48c83ab122a0f9417185b1083301bc03143e58832)) (q (ReplayFast.packedGroup 6 0xfb410883a515ba126c5928b2b06020b8c23a82e1060e1384486447588760cc422cc4b904c610760b4845686030fb41d28b25060224321b6c3ed01820edc1df836d05fa0a54334817713f627fc3778a01073f12e42f1819686db0efc1db83ed01820eac59682fd052a0cc416e866902ee0c1c377839f16220db448b439f83c6244a1b6c3ed1622084448c849b045712e40cb418b8182062c0bb817904560a561d582fd08320b72115c25d0456221c2a08a2e8457047c09788e3015217ec23c836c8317097406080dd01b6047c09781270456009e1db80d3083a02a42fd8021004e0b2c103820d052a062c1cf441d876e2322115c0d301820eac1e08065165a0bf41158669087e10ec47d422b81a60f041f6822b020a0cc4032882516222072115c33106860cfc20e4065815217ec013822b040e08340c58064883b0eac17e82dd060e0c340c9841d11ce078c453441d852217ea169c42902de098a0cec3a509ca2c94139841d046d03060ce82d307da154406084e307760c4c23a8aa90172116421f833109fe237223ac4e305a61544060819d060e0eec05c8459066211041f681e309ca0a0445042d389c6154428e80c105a6067418383bd077627cc22c831311be2a84558812f087e0fac1ce8211074a0b140b38b03164a092c23a8b2101b1154606082d3033a138c18383bb00a60c4c4d189ad087e0fac1d28b25053708dc12288448183138c189829b05a60ed41de83bb00a615444b489b700ea079442380c112f60414124818f0d65154627182d3033a0c1c216429b85a606742718307053610b622083eb0a590a6e14d84e30a3a0b4c0ce83bd0a7210fc4fc845911ca0fac216453986262afa290c441080d146e57585910aed0b4e0ce84e3076a0eec02982d3134e0c4c22c80b90a3a2ad44708331155610fc58244ff85021392169c19d09c60c1c1da805305a626c418989c5087e0fac1d28b2509f2212a056c0ad00bd0b4e0ce84e3060e0ed41dd84490a3a0a6c55c851b01720c341888459067e064c477829708820a0c09783eb04220e945808aeb0b8a2c9400b8221081a08e401c823b08560a7c169429b85fe06741d582df066211041e5419d89c60ed41dd844900a6067455989c10172147422c83310a4623dc22083f10c65067627183bd0892014c14d84ff12de27f428e819d0a610a6e27183070892014c14d89b30abe0c4c4e4843f0a5a0fcc4c7429b8776138c183851d05362ab4552844107e222141d282450aad0a6e27182ff0a3a0eac16f833105362aec22083f108b218cc474429b89c614741838241046e15ec279819d08b223c4448829b12ad067627183070882067228ec3ab07520d1c03082de8407090410184c488b302a4037805f08b20172281c2f504660bd41a743a38746140a271c4450a39093e1278b3c86c30d8416481928917138c2458a67025e232a271c9fd116604a44ee448b824e0494474448383a607ac0a3447d8952046a17bc2ef065e0bdc1d5823085130bec144447780fe064a22fc3ed14f50d561aa80dc875b29440bc8a78855b0ad412f82ac87430494461439f86c201921cdc11b0a8a2c0c290412b8256062a1cac2fd00010e3653781b705a2139c4ab8b2314790de612185ce8433090c154821886d70494290435f824a0372196c24d045d0c0e22282fb0001070e1db822f0522070a180c2a909c22bec183833105b5000616e80010c550ade000830080c3000403042b380020de2144c0010c7109c600083ac84a3000415b4213800209c2107c0010659082600082888403000436041fb80021a2a001c0010005070e00083a0833700040cd410f8002043a0dec00106bd064e00081fa828f00040e14141874e0fac25c843906a2130c1f3845108fa12ba09dc43904c5045622084e481c704bc00840d184fa1232041cb0b0a21004e0418012819f08ec01f40cd8a6a1502065c3ed09c5025e07d80da808f111416e400f8a722c8a000c45f041208040de80010f9a00043f787a50736032c066839f0376120c3f5875704a6090c34680830cb9000600087bf001e1e3c023855115a2132c3ea404780021efc00784410196033402987ab08ee025c0bb81ad02e9003e00080cb019e06340c7864100ed000606580cd019e003c000830280630b5403b4001872a0e7c1cd848304a204ec018838d0566014c1078213022a08040c6819308ce19a417182ff008e00043fe880d016a1e52000c0010eb21d743a880b585520142000c0d10196033c00081470206149430d86430cf602c424580e3005a0dac0a080b4828f18fc3e0400181a2033c317864900021b0a018c00f019603340678303042608040a3800f072a0e7c1cd848304a204ec1fb8347071a191c018863d0b01191e02986d08b03083c10081930cd20b8c233818d072a120c09d839f07360944220826d053e08d42bd858115c2126c2a982c505fe11dc023817708ae123e2538174872b003c06580cd019e0c0c0078441041e08040c681930cd20f14223820f04120bfc23b817703160ee41d983f707d20e541c680cb019a0d2404b81ad02ea154c1a84303860601da007c209040206fc0074483819a033c17e805e86430bf433440478f8e0e6c1078213019e120c4088761022a091408186430d8a0c840cf8047091d1906189880a8abb0a0409480108277157409d87f88233) (q (ReplayFast.packedGroup 6 0x2aec2188ab903ca119425c824909121cba0b7cabb07d60e6406d80fb146502d655d81ab09722ae422b83b90bbe17844fc8537161e0374112811f025e09cc2fd88e480870074006818b004e03041d582dd05c611040218abd11122aec25c8457098614cc2ba822500fa09cc1418ab911ca0ee42fd86c713f1010e060818b003a11041d582dd05c600340138043016a04f61f58890816b062c00e83ab05ba0b8c013824304460c5c2b885550bbe2b8411b80b502de062c00e844107560b74171800d07d604f422a8457090e129c208818282df0fac56740b58316007422083ab05ba0b8c00683eb016a04f6298803d0a4502d622a845708da123a021c3a506a20c5c261824300861ae444940438486224200ec027003a010c1f88441074a06cc18b82a90825010e2908026803b009c220801d016a09f4115401d8882009c00e84071469007606080270882007402183b9080e222c5608249020e2b1433482e30806088a083c18f0c45010e2038ac2803b003401380c1003a10ec0608027001a007409e816f080e28d40c6800d0182063c02180db0a66130c13b82e3020d09de22a8487158a060e1d583a708d105be09e816f031a0eac1d389d1031e2804189848505c2131c19883f1057504f6013813d080e27f209ec027080e003451a804300b31eec06d404381f6222a00ec9ff111a28dc08380fb05c6060c09e827b04921622006c02701820eac0bb816702da0034021801d00b209dc14a81790152135402e82e3146e01bc170833107e22bbc57882730b1217ec08f8616852b0eac05484d500ba0b8c03782e106620fc457889fc84ef22cc0bc88ea816b101c47440598772101c5618a3515820164445401d808605b4013801d077202d41208243080e225212fc33115dd02d618b8308803b010c006816d02ee009c06080b502f2097c00e840711f1097e1218407112d02d6021800d02da05dc01380c1016a090c203885a816b007420388b4803b135417180b50039010e0b681670316009c060825f04ee0a540bc88590486274c18b8043074a0fac29342958316281c4498243147e0c5c07d860484ef062c06983b9052a0c5c13b831b07490a561208243111d09de18b853d0772062c1748301008603cc4aa814314d9097e0b3818b004e030455e827707720b52006c18b04be003414a8a6285ab2ae4444805914650a56006825f02da062c01380c1052a05e4538429583160a5416a8241062e0c641d2431b87d614c218bc3ab164a14dc16982368603105c44842e9882e28f216ac3b9031629b214ac18b13bd003612f816d02d2062c01380c1001a09dc14a818b0756098c293824107e60e94296853705a70c1c2d88222852b05b40b4812504ff0fcc5b54277957a05e44fc400d84be05b40b4818b001a098c55d400d81a6097c006816d02d2062c013821b04c6149c4ab8319095a2b7c0a1863684c70fbc2db425f804e09f40b6822b87e20eac2be421f824a2daa0fcc3c90781067e06985fb023e041c1718354833b090c07d821e82830fb413d84ac825709ec0e7407b850601ea083c4d501af02a4083812a80f704bc2e84065964a14dc11a86670441016612480438846149429e844f0bf9009e013818b063100f6082824501b614bc570849d096a08dc005800907aa0f5c18b819f00f6010c06b8516804f05040c5803d0a8610ec060819d00b22aac1dc89f302f20e6406e811f025e049c013405983160edc1df8a0302f20b04536403d8316050401e8aa1077e062c06083ab15762af44fc843b02f20bf416e839f0a7100f60ce818b028203041d5803d165a0b7c1708aaf08820b8c183831304220b14558849b0496097a01ec18b028203041d58331007a0b7417182fd155e11041088add0972126c595841d096500f6198818b02820304183803d155e110418982c515ba12e4558824b165611d4259403d82820efc16a8307067e0d0c0c580c1052a0c3418981770326019421f805904220e94260849b164a08dc11d822d04e60a4401e822b140d00f61088b03073a036c09783cf007a23ca032c3bf01822824220839d023e04bc03288f4833b062c0a080c1159a10ec1c6418b87560d1c28e82e0828305040c581f901820fc41d58b2d05fa0cc416e830703c6256c21d819c83f30fc4220818b028206cc154894883670e9459283ab15f6021411c418b82822a940a083bf076e03045618ac113fa10ec0bc83f104222c0c06d8105111505060a0818b16060fb4220821082830c041dc836d07da03041d5814103660c4c33482e105c60cc42208b1103f2252a0d9c3ed06da0c041dc814101820eac0d98ab7087e0e944a58b251622021427041b387da0db418083b9028206cc17181f884bf10a40b3814883f30fb421d8add16560e945928211093617141d583a9074e12e422b816904c612c419884c705c20c1c11c829f04be13b420441b387da0db418083b908762b7459582c504960e945928211093605041d582df05ba0cc418384e515f608dc13f8277054e12e4131816908ae0c6c17485991682181c21d84b904c612bc0b781b3099e132421487fb03f1050606083ab15462a9c21d8211058a2b7424d824b16560504554845105c60b7c16e8331060e0b4a23ac16f08511146244843b097211420a0c3ab062619a417082e306620502180c36d01820eac4f889f70876) (ReplayFast.packedGroup 6 0x120a1aac933036e24fa195cb090995008e0108023023e1852193c489086e0fe218fc2b103250a4e149822c863710ec21f8ac685a70cf40c942cd82f20c5a045c245020612d4045405981f60162134c37305a60d6c134869a84a70f8c1668252862f041406d430b87de16aa184c43709e100f61f9803c86030fbc2cf41b587de06d2174c34703050b561da85f085a70cac1b042bd877a14ea077c49508860ed422d81db0be1013e167804e8137050c15480ef1666026a15dc32703250ab60978540853704940978932852f014c48041ed86ce07b214ac2c902220a5a0f6c2ad0696125a05fcb09063d02561bb81ed012a02fa001c1eb00050a161ad8371032500be30984ef005d0a062ab860884ef0cfc17c82da84a3111c17040cb81960a0401d858b16021652125c14315ce1442115c0a9004102865808aeb0032089405086e8844f049c08c421381f603f443741fb887605e432d417f850e064a0aec18902fe0af40ae846083f30edc1ca405d815201720a4c2f50325032621b85e30291031e1d383af08c1030e12082d30a25001600287d2806b0c1c06140058eaa00143e880350fb2031c0648243000e12742b884f30af61b84111823705c60c1c16e84350589030e17182da806b00143e880c70192030c1fb87550486001c27b850703f20a7c01a878083f3031c00287d10192090c003849d0ae209b413986b4818b106c11840058eaa03141d583b7077e1f743dc8105000a0c1c2a740c58eaa03143b482fd018e03241188b0d000208ec2238445000e0c643f387e5099a176a062c755018e031406485870476001c27b84bf0c8a0052002c0c70192143c2de800482c30f141da8160827b04f41fa83ed10e107de21c841683d30dc41a4412b87da04aa0f2c2a90b7608ca0e9c1d304a1068e0f480eb01d2068c0fd41b5850604a420741ab855208d20cfc3eb08720a120cec44705be0b7419e830b0325060e17e8b2d07620eac13781830461065e1bd837f0dcd060e11382df05b60ec4109416f85061ad20b6c4370912171a07cc1250231038e0b8816d00b1034e07e80c1858a08445688b0301a603c2021c14302062b9c591403d88821892006c18300860ee400680c100a6270c21d89b1007a038c0b780f88307014c060800d007a010c1dc80e3030614dc18b8223136a211c1718669136e041c4bd41838882105c07cc043077200f40068053138226cc12083170a7a170407c89c91302213403ac103084601d41eb40f980a6030400683ab07520e9c02183b91382271c21d803d1366090418b85e90b8212241e9842b030610a407c84728307063c4c040f9860e131c16e82e307fe1082071c0e30482165a071c50b1361010e060803d043607e402140d382ce036a03ac18d090e060a021c03d001a03041d5805301a60c1c188830d0626010c03a89b5136610ec0bc83fb080e0b8c4d782df067a038c1f2819280eb010c0698313061a0c44183803d001a03041d48053032e038c0ce8075109e10ec2038849041209b414f81f7082d01d601e824301f6142418b816706b1010e0698313061a0c44183803d001a03041d480530a5225bc4b089690b5a1bbc0c7840712d603e4104804304da20f403a8431067a043c12184b90e0503e64b788ab050620f427c8b710d69038e0068053032e038c4d98847115e26dc07d812f031e1732071c03d001a030402980e3109e03e44e540e380a6003401e819d087605e4071419d909a272407cc18f0a11038e07c881f0506038a0cbc03d001a03040298983130220fc4bd843b02f203e2069c03d001a014c069883d0a5225bc4b48243087605be18b841681a70eac16e82e3007a0034060805301a6260c4c0843b07f9034e01e800d0182014c069817702da05e44e389b507d6213c1d2824301f601e2069c3ab05ba0b8c01e800d0182014c0b789b501a626ca0b7c2d9109a213c069c43b07f500f600680c100a600f406983b7077e270c4b6817905fa19a44e2884b12fe01ee07d807a81a700f400680c100a626ac4d3843b077226a44b383eb02f20e6406e8127131100f60068053007a134c268843b01a6268c1f583a5164a05bc183829a82df014c006803d09a210ec26983eb06a2130c56e8b2b07560b8416e833105c610ec22c40d380a600341df82fd12d219a44b9883d048a041c4b0403d80a60034069855f087605e42af816f134600f4422416f8756065c06d82fd0a5e14cc58182dd0cd2092c2618211060e05bc4e440d381a6014c060800d07920eac1e0819d05fa0b7433489b5060e272c21f83eb074a2c9411b8245109d0676029800d087605e40cb80db160612aa0cbc10501fa20fa05ac1b500c501ee0c7805880870eac1d485650565009e1248106803b04940ac400d803a062c0138043060e02d403d819710b2224400e818b001a0b04436419787722244216888e80f702d40218313060e0074006818b004e090c03d83170bbe17a422083a50636105c2938acf02df065c24f847080f7009c05a8243003a00340c5807b062e14d406d81050a4610ec1d283f314dd01ee01380b50486010c1898307003a00340c580c100f605bc47a819f04e60674520416f804e10fc07cc24309f20c5c2bd8535074a2bac07c40b580860c4c186801d001a062c01380c1088214e40c58889157a086c1d580b505c60b7c0b789f90772))))) (q (q (q (ReplayFast.packedGroup 6 0x11044b4896f03c2088e15488fc810f12b41ef852d0ba609d413c8315054e021a0fdc441130d076e17f8668825b049c04540f184f60fb412f408b84f60fb409682e306da2d9c25b817708b9002e0058985011625fc4b080f1008e0fc41a78983091225dc0fd84b91301022e00580f1130a011c4bd843d07e20edc2b782fd046608ec139828109ca0c1c1988412801703c4023800b12e60fc44d084410116034c4e2408b9342110402383f1062e272c0bc885101f6180a005c1db01e2002c193804707e2022c111832b017e0b4426e899b138605e40ba81b713190cae0c788428117088c19583f1031e0b144cd808b132d0cae11183f101610c9e07881db069e002e21e83b7008e002c1f888470b4e20a2005c0fb0ade0bf411d83c509b22c3c005841f01b50c26081831c83b710f402383f101e20cac4b68965031e0d3c4b8848906120b141938307096a131c1b980c503b60bf411d82dd07a60ec4276434f85f6044c015834f03d10cae02383f101e20bf42b78b49047609cc4b481cf11f90c5e22281f880f705e403d40f181e2011c4d68967078a139c4d4824993120ffc1e640f1808e03c412489b68607034c4d042499392092422089a0849309ec1f8821115d61ad442841b984f61682082c249062e041403cc17700f1024625a899b132e03f404840f1808e06e4181818d07e20cac078843d058a0b4456884e709ba035413d8127079611f42b040f1831a0cac1e28b1701e10cae4b1896f087a0cac47e431383ba2b7a0dcc04703720c0e4b08975130209ec0938977036e17e436585af130506e602381b907e2088c16884dd09ce2c3c1628ad103820c0c1898269031e0354093838084d32674134899e862725bc4b2863b03ba09ec0c786fd0db21bea181c9631322261c0bc807b108109a613d8127002106e602383f104d20c0c222843d058a0b4410883a515a2139c26e8aeb0b2203c42bb80d5837203544ce40f181e203ec42042d984f6049c1e582d90ac10c0e1f8818f087a267410883a5088a146a06ac17501e2035408d42d989522daa156c41d02e909a622283f1087a160c4b7425384fa15f2111c43f086e267a0cdc179012d066607d814d831e0c72058c0fb063901d600884b904e614ac22b405987320ab2023c04700b2212403a83bf080501d64be89a5016201d427189bc80eb011c33482e3135e090c223899900b210ec11185710a6e2b4425a83a507d201b44dc8075166101b61dc806c808f25f40238059109226fc0588999022626f421189b9016e07e42b18413018a0ebc1d8826903360dd40a683dd0841053613989bd0332047c00889ba808f269442489bf133202c44be818f04a626e40a68397137a0b8c0234253934a0c4c4cc89bf12fa21244d7824300b20b6417182f3044615c456885b501ea0f0c12942d980b20c4c4be8999137e10fc05882dd075e0b6412980f50b6a2b4421982c484a70ee45a6818508d6094a16cc38f070e1a6a0a6c9af10920914181862280b3016422380b105ba0b8c16c89b9109226644b580b109c60bf44de89a502f2053216cc0591092111c05882dd05c601644cc844712d602c44d784e303f226f44d2817905b225f2129c25307c101664b589bf00b225f2189c0b109c501664248303133202c427189bd02f20162181c18f1331033e21f84a081630c1c4be8313137211344cc844f134a02c44b58303137a110c4d784290bd22c9417e80cf046d0c0e22789a5060e25f418989b9089a2664058896b077e0c0a058c9af01fa02c411d82fd001a08c2226c44d12f90c4e22789a5062626bc18389bf13760fac140823b0add11362268998889f0c4c18389af137e21241218433050111360c78443862626fa219c3eb1375108e083823b01890e5e30c842280fb01f41cb864a85e30bc40ce4431848204aa09fc29f027d0dc61f7851485770dc415d442d904e221413e889083ff07fc10381be86cf06dc22083668857049c09288d6883b035418e441b87e60fc45274061888e0b7c03082508373106c0db81b9131d106e52881bb13390cae1f7832a86470c8c2f2419d888e06741a082de863f1b942f242af855e0c7a087c37305fa043c116437385fa106c119433d867a140a1adc3f704da09bc15782d2818b0bf406241db88260bf41ad83730d35031e1d780c703b6116a20bc417149a06e44c54417837606dc4cb41db83b61132209c2fd05b50c8e1d882de82930c8c0a4435d821e18a21a7c3bb088a118c1ae802a8527064c2098293076e096217ac2f5069e104a149c2f50525104e17a84fc8823049c125417f851605fa204c4df0145101e1df839484bf19a418982e304be0942194c5930651100e223839484e30d1c13840a5850602921eac2830866088209fc64b027e0f52169c34105a50ffe1ff81bb036e26521ffcb3f1311029658f80a487fb296c530810714bd0fee52589370286286a1eac10307a90fe643388310286217a16ac053131104b616a812d0c250f8e13d840e87b30cc40cf43c5887a0fc416843c181fa050c583439f88720fcc108438d85c62dd21bfc30709c50dee18988da86ef0fcc1f888cc86db0fb4572827b09e90d9e1f983d886c30fcc0c781b7001d078e089802b060e0cc40f14359887e0842009c125007615040a1852f0a6a141426b801300650ca62bc8576850b0ca414241a5834a) (ReplayFast.packedGroup 6 0x111c0b083f70766003404d89d882c3026c4f089df0256090c42a414987c20522061cb170185052604d83ff13b2276c0a483b104c6277c029896308020a7c0b042638552058607088548293276c0a489df07ee014c4b1827103160eca0a4c2a903c2278206ac3f1029d026e04d841f13a1026e1f08411078e111c04d80d5028600f402a89e707ee0ecc149818b02920c4a06ac09b08220f1c22389cd13a60fdc06a409b88220aa42108143007a0aa44f189eb04c61054095827b029208ec0b0809a884327344e789d50882078220fc143007a2792208c411140227441b089e484c7278c13189e888230ffc1f0841106ce278c4f58add0b1e06e44f38857083b0fdc032441593c607844f5441187c20ffc4e789d515ba0e942c781b913a60fdc0de885287ff11042f543ed8572159a1f1c3f308be29ca125c8cb14ce18441254263886227aa0f1c1e30291030e2bc85850185032e15480ca83bb014c4b788ab12c6077413143e187e60fac4f0431d87e22cd418e43df87e60fac52e43a984d224fa1c6c2a90c010c8e1418010836710e446c418185522b74162858f15c206ca0b3c25d07ea0602076c3f309450146121845300a203842bf82e3086a059a06fc0ed01be1002105c439152d06761f9838c829f0aa4105855881df1254222845b01de053a000c3b70001037e14f80de81db090c1a3841504420b8c139832281bf03b42b8406187ca06740304041808215241f980de871b0fac528435d87d20ec41e9401d87e60072197c3a907620e52196c1f50c3e1352043c3f7010d0bd617e8b2d075608ca06bc0a90512035a145c28d068e062c14582f506ba1b8a13ac3f304e90c061f9844106010c5e1978258861f0e3416f4293888a0ed41d940b7816e0a4a177c43d08822a6214ec12511ed022e093808b0445094643586b714c9070e14e827b0ae6163c24640d785fa035c57f414988820c5a000c44700020bbc0a4825106860a4c148832c82930c3c0a481c287bb0d1c0304065848601921e7c241079d0f4e12183cf858a2b8411b85b30b9d0f3611280af847209cc057438d860e0e321e2c34701521b7404c819700e60824145424d85c60cc401440e181c2114a0a4c24d02910e661b08a0886ff111c16f42f1873e12e42fa42038ade02dc126828103260b4c188841280ab01541f589ea80ab279402a89e6827f091409f4055939a080c4f1890b13d2015429683070ba60a7c373896515ba1524178420393d201541d28add0a92242c59283f704062594178c5ff13b1080e1a38401053e0bf41b6823880ab0fdc18b843d13de01544f189eb046a22c41bf8202846b0fdc1f2806105e20b4a0cec2d305e6067209fc13f04690c2e5918ad3042d0956122825480cb01941d240af853e09aa019c0af0065092e1cc86d6814b0a0c0a18129014a0c2c1e7824a801f05cc0b8800e874f049408d439b87e629c21cbc1430c4d0e062d4860c86eb0fc4536431d87e2277a0c0c3f114e10466273811880b7016c0c04185831e0c7407a859b16d5051e0c2814682d710ec0b5437180a6287a1b6c30705b5057622282ff02b90d3e22085d8830303a40c080ea867b06145a6432b8b622b92193c43915350c7e21c8a52862f10e44f6431589720f8a16cc44105b10c0e21c843d14910c060db821e85b310e421e8a9e859b10e454e42b584fa156a0f6c2b503d9031e1d380c6854f0a1c119428b868e0c7a140c28b067906961f885ee82b7056c0d2415d877a0572096c4b9025909e622085ec84eb06dc092839a84d30fd416c42618712124a124c0fd0429038e1e183b28183038c0604071858a01c456f422f80a6293a047cb250a6e023c27c4093843a085440e408f860e16c420a408d8286024c2828037011a023c58d409387ea151c2c68093164506e61f681b88127024c1b7422387de0b420dec24300c90536093837081a7050c180409187de1042043c28d0b7e09bc1db81bd045d0116092844a8017002c1e380470016021c0228091075e0e9c124409187e2036413a897a808b021c048825700160ebc1d38047072a036402283f10605011606c80fd008a26541f8814c808b036402283f101a5036622085b8812325a44b98047010e002c1d783a704d210f41f882230ba5011607e89a1132e0244120852f0ae20b1411080d904c20112043c0470016095c1d783a704f20f1c4e2808707da2702043c087138109e61ca89a684eb0ebc1d283df164a0b8c16e83070a1e20fa134c39512cd095e1e1800a84930e544bc41b3836613a20fdc3f10b4d059e16f858f0a7d0506183833104a103b6570845281ab00341d94087933626c421f80d4801703b40438961001625e40238141130104b6572864d08ad002e043897f12c225d4005898312ee17e44c0400b810e002c4b08979008e25d40968980828325d413d897712f6050412b81670af101561dd805482d70e641664087810e03b6190800a8117139c25d4087810e011c1f88967135226542208add0a920922043c08b008e002c078808681ab09ec1d281410a6e1ad44254087808e0fc423389c10f661ebc07680871365022e005804704ea03540fd80ed024e022c220826882cf049c58784e701ba05ac25d40ed8882267206ac44707e2160c1f88add0a92084458183510aa60b14568898f133a03542ee816701da036a13ac04712ca)) (q (ReplayFast.packedGroup 6 0xb4416283db162e2b8425a8955106a0d7401f83d280b3057402f844110da29b4538835d004e1b3c539403f875e04fa00ac139000e042c01f80bf018602a408f8331068e0c6405d8621035a01640f78015010200ec365827b02360b3456d40818632293c016c0550012293200ac319002a00b4365802304e6058c0af8426805b01540048add14d2299c2608166802b0c64220802d002a14540cf8956802b067c5374009818e20bc23d8932800f04e40408137000e106c01d8009002a2a3c49c815188720f6a004c01b0012052c4a0889f0b4a0ad41cf414b855201441ed809388722202004c00910cd00ee20d811104ba293a003c0070c1e017c00a800f021a228c16881b704fa139c275825f012500560028055125e232c3eb886b04fa00ec272815505a20e9419983370546136c29b84fb002a1aec0e682470145017e5318367129d001e003805f067204f4154837704fa120202fc05f0296003c086881d05a206dc27384eb1071003e00783da82970154417838d1045017e1218051055204341d285370d76017a004c055048601441d282a90a6e1aec44e40078632110400382d107b6139c45281e312ad001e0028a7112621f6c43688cd048600ec16880e10b9e136415582a505ce0b940048007070604040d8413985fe062420c84e2826f0d1c36e86db06b60abc076c27706ca01cc04c405b85c20b7c039805b013103964a08397133d036e1038205030e04cc07240d787d621c2068c3f504fa054431840c5818617ec198825a818702a4316809c817f061c09980ea816f06dc0cf40a5949a2a2c4698939014a2a3205ac0c30c9502ae533827b04a101ee13e856b01a101d6029898a80d70fec43b851f1505017e2f988a880b301d41dc81eb0272056c00180e6807f01d41dc8201021500b64ac83db14e1006e00d8563005a0a341df8319072a10d417e803f059209cc14480ab00b201ec02f806b049e02ce02983db1209016617e805903e9017e00d83bf0ac600b41468319072a10d417e803f047609cc02f807a8157006c17e803f0ac60b2401680b70622104c1a18331051a0efc18c8395086a09cc272807b8632011c117805304b901ae03d898a80bf0b142728ae106620db411b402d80360bf42b1803f059201ac14c8365005a01bc02f40938166299a03dc1a500a6164454681f7151d01ae17e828105d202b41018058804b0a04197802480ab110418f402d818a0dcc164802c804b0a3408785be803700ac02a802500d60e441c4801b01ae0a441a482f480d7009402a802b05fa016402f801b01ae02ac0a583ab05ba07a4596401b85fa0c64144866905b2024c00d402d86e61bac209402585120154015832f05fa0a0417481c106420b640128287045a0dcc087823b059e0c1c2df8137015a01ac05a8417091601ec33e861d0da600b410e40b5846e2b8416280a7833a018e02980ec804b0ba4140828905fa016405a8063015a08340ec828d0049016617e8317018a08c411683ab00b101ee12580a7016501661428b2c80ab00ac17e828903f210d41db8403040601ec0b2805500b2036c05f416584060c620a5c2fd046608c41648259071e0e1c03f8325053207d434d41118882082a06dc05301ae095a03dc02b01b60fc403d8a8d030224fa03dc02b00f607944458199158901ee015895d12b601ec41c40db952a2b34448807b159d02fe06d8a4c80b3084458180bf025e016406e886702f221ca05fc8c711a2066c41140a78446139c587814d07de049c0888249017e029c0458165113d044608883a7114d04460db893c81b724ac2d38a4e81672a344a883611589015616884e70422126c58183b70792049c0a6854110761d3c41a82f10022015411382b9029605f40bd80b28037084c10882611606126406d83050222072c14a823b05320f5c1b184870922006a06dc16b0dae0eb406d416b9046231c0b588d084c321bc53a8059119d024e0498261043a085445442618a2a0f0414e409384222c0c093814d0a82024a12ec3db1275093e1ed8938841f0fcc1ed41e3836e13aa0c6c3c7058a12d45688ae114da298c436810306120914287813f07ae063418383b10669077607480e702ee047c02a410b81ce042c2f3416787d60c520b0c21b070105260b3839a827301d410741158882170a086c44108dd01d6086833c80ab10e403a402b80aa242402a83f302721114487811512220fdc015890b121a11041e9882a822b0fcc02a891502720a2405c890d12160cc413d8114827301544848055122e243c48a81f7027224440a480551222015448a82e911fa06ec0cf8331030504e602a890f122e245421c8139121a11ec415413980aa245c48a84b9073e171409c8899121606dc0cf833b01ae23f20a4c3f700aa24340de882a82770e141304113965204e2063c2a915f5026e15b824f0325015604d828900aa27fc4e889e513ba0fcc1b081b714022c8c025854b13fa0f9c198813a805711141dd82fb00560ecc1538281018e0aec089405580aa052404d82fd05d211040068b0d03b901560a4825d0136080c02a4107848a041a0a4c09b0292078c18e816113a60d9c4ef4161888e05820f1c31d04c6078c220818084c7110418e818113a5078e1cc89de8293026c0a4844713ce0c740b0c1e3029d052618e89e707fe060204dc09b13ba026c4ed8149078e) (q (ReplayFast.packedGroup 6 0x2fc06140698bf22492031c049124e248c44d89250aba246a02cc921008a24a421e8923105a11ec4924049806e248402289290092138c48e8307019e20b2024c289123d011601b8921105a111c334891d08820bf41e9891e808300dc1e7403f8036292a01cc069061a05fa01bc611014e0c6401b83e901be0ba41ef403787e6035a019c63512e900b615883450db5009e1f9800905a2063c0db84e709ba0ab40ac400987e60022010c0c90a3205b200ac179051228fa009c2890b4e249a004c0090026234c00a82d109ce008449c83c5082e2c8a009c015002600240928515127100860048a890012004c016801504d22a3200ac009087a2a4421c81db151d004e004800513c90026016801315ba15240048015083a009c22283a5164a0d1c01482e105c60c1c0578392802b0024222802d0066004c1e980148027004c21a8009004202e40f883e505a5008621a802d00660054121803700b2049c198802105de00fc1a740218cd20b8c54a8219127d0056418887b00da139c069887e802700b40198009002a138c01080b9068e0bfc21e866913420d3c0098882804310f41bd401588920bfc05c8331002a0084177893b008a2a4c1da80ee806f023c0664021824a2be4068860b080a08fc1a981c50112007e20482ea802b10d446a889f028601b42158118801300b40198009003e0e9456e82110a922c0c00a806310620084013c3f90c4e210a00ac03715ba152400a8027024a14540208902806f08445818037024a03740bb83f70bca09cc0504037913e10ac28a401f80120b640308033005a06cc092810d0a22020c2a2817701420a0c1664009805a00cc004801f006e24ec56e8549072e00840234037805a00cc0048005006e002c01c83a8806f00b4019800904222c0c1d2801f00c60084418401f803e235409285151275007e00f804904d2235a00fc2c515a22b742a483a50b22007c59281430a2a0aa406381ab0b422c8c265821701f2048c090803706960da411f823d03be06543b6876b085d0026016811101260b6400482cc80730aa40464033800a00aa010c0a915ba15241d2801f02861454591811f035a00843108039006501d618382e30799018e07d824300f2025a024c21116062b742a483a50b22135c09282150c0209f400b80190c620e9c2a080dd01ee0a840248089069a072411480a2805b0014015801b126e01d4542814d012210d401680fd00c62a0a03ac01b126e00140158a7f15022a140a680d3086a01d2031c3b500c501861fb806080ef090c095407589ce01b615485850b261384042836e80d70e4c12684e480d30d1c209400f8972003a031c3f701c5017e220886680b310d418782e080872d6c0b7403f8552014201dc3f70d9d00b62208439150d009e44f8397115900560728a52801f044c0f1400984f61ad42b8857315c2163c27c814104c9001600283b9077a0eac00d800f033a009c0168009002a29345458417008621e200ac01507560b441e984e710ce0e5c421402d906224e408683d2804f2a1c21c806a801300140c5819d07720ef41d5801b0012036c06183310102050c0138a8b10f22a340e18a88804f00b40a783d310f500260ce80a50012005602a81430059003e006800480130e9429b8009055221ec54a816f11a90026004815501c20784216400995022a24070887a800f0c4405e8076800b001c00d8005149624dc1fd83f3057a05445434005800e006c1ef801b000e00140ae8009001e251c41989451296041c00a894c801f006c003800502ba003c004c441125a296c52b8869048a0ff422383c707660f7c1fb814f0319001600283f30036001c2208005001206dc01381851299009e00d8139000e00244a58005002b006c0db804b0662067c4a4400988820f6c002c139000e006c00283f114b204dc16a40058036001c16a801b000e21a4496801b14be110400283c905a22b7458b84dd09820024530818f0b6a03cc07a810101fe051407480e702ee047c52e8175097200440d783ed0815002652b84470096053c1a38a58800f00240038027002a00ec20b887912722a2c08183f3061500ee00a802702ba002400d803b127a20c42d2810d1282040c1f9816d07a6111c4a1403b82ba050c107802d886a0c9c05a8092804f002400a8139004e2a3c49c8439041d009e0038139002a002400d80271062240c2d281bb07e61e143c4810d12820e7c2e780e115d60b9411081ed033e24fa013c009033a00540a182bd00120f6c16c843500da052c1fb803a802b0024433819d125604e4526805506ba03841548065149d002609c8007001200541fa84410166079c029882908f6241a00ac007001201541f88075052e0aa41c58051108100260038009088200541f980b2802b018c02983a507b6011c414835d03790026003805500ea018c1d2800906ba014c0de80468013014c4204007802a0574004800701b6030c1a3841b007600b401382d9021a19a40a182e3007e21e403e8a8a807f0aa4028806910f900b600a815d000e036c0618347001200ec20d83310059002600a800701b6030c1a3803f0012110400a800701b6009e061833107960fd41ed80c505a2047c27383550235002600a800701b6030c1a3803f0662057402a8027074a002429b80aa804f0fa40a4813d06ea1b3c01383e2807f110402f805907e6) (ReplayFast.packedGroup 6 0x14c06c808b004e272200dc02b001a006c2018003006200b4334804b05c60bfc1988347003a237413a8aa6803b007447588e502f201cc474401d81a609d455e401b800600c401680350072006c45e803d0b2615e400e401b80360c0446e403980b2274201ac02b000600c40168035117a009c4764035806200b401e85930af2007401a84450172138c03d8347004e14e200ec01d0a8a2c0c02740358636029a018c02d13ba000c465803114ae284c220803514d6063c058886a806b19a402582e306620d1c0698a628063006c509402d805600b401880c101f600d400d8868806b00b401c8347009609e40348035164a14dc1d882e100ea0b7a01cc031018203ec016805f10da086c06080fb0146163c038827d019a00e403580488073018c01c40718006208a031c27d019a0a6a018c02d0882000c45b80b31422018c42e402d806200ac038844106020fdc2f2802d006a0292038c031005601140088013010a00f658784e706be05a406b4013808a02a4009809d014900c601881430056030407d800306022072018c03d00e200f4018805f0006006c411886900fa063c43a844700960344048c34710d901c6038817302e22b54048403d806200f442e4031806200f40018441116e018c50880b385d203a400840638486018c0728010806300c4015404f8882274400188bd06d600dc1448445017228a403d8347009d026e0118a4c80b3006c4f8403580b22b8420085e5068e0a7c1398239006a02ca042c2a90b0a164c05384e1013610d404240ad83a6068a054c0031041029600188ba80a3014411c409d851200dc04ac0450872038a044c2a901aa078415484350baa031c19d898100060582041c8c1000625fa040c2a904f606e40f083a30b1610d41838aeb065500e60bc8078805b00b401c407f8502060c19782fd05d20d0405682f702fe043c1364027887a009a03bc005002101ce21c812c80e301c4004406f855e1b6a036ca11051200da033c85f084a2882031c27d00c500061448001087203a450e405d8012293a028caf3013500c607d80c08047002450e4003878a000c17982f905fa02a409d819300de00c40028011026204cc0228051066201b402e8621035a06fc0f581ef0045017603380bb028e0172036ca11142e217403b8a128063000c17e80a902760bfc17982f9032601bc03f805d166e06a405481a1006201cc0fe81770056047c06e8b03161e020416b806d013902060e380a708fe0b62036c09500da0b82018c031013101fe033862103aa04d40df406f84560b2c2fd400383ea02a4001822b0bf6019c165809906860cfc23b400389aa075c061833f06860cc40fa81a70152019c037807f0c420b742718193035a06fc00181ef086a0cb40028011008a0204011c02302c60b1c2134081942e2c44509406d886a0292028c06d01860ee406d404d941e014c1748974806f020c4328045146e00045178037002217dc06f4037946e0004517801385520142000ca19148a022451b801110ca000446280cb00890006022803713ae0efc0408983146e0224008804d00020c0c009404d806e275c04089830112004451b82a910ca28645228a43048a03842d180ab086a15ec2bf84990a92163c286836f01260cc40d6804d05c103a60718044806f289401b8a45143206dc045403788822892009c0370025008601b802080d700dc03540c7806e031a072c0370839038e01b818080a300dc0284065806e0192070c03704a9035e01b83a681a700dc2024071806e01c2068c03704a5030601b80c0816300dc05840cf806e0f52066c0370b41032601b8358818b00dc31840bf806e1822017c037005d02f601b816c816f00dc2b440b5806e12b2059c037072502be01b8afa815700dc0e740a7806e0b42052c0370421028e01b8adc814300dc206409b806e099a04bc037081d024e01b811a812300dc08e408f87560352046c0d5008902261748083930602060298a24808712f409383a08023010c008404f806e2854027801513a6087c45f4011802228aa00ac015027228fa021c043146501e601b839c808701e41718043143e014c02381f500de138c00a8a3e80f3287c01b886108820de2021c8bf00f229044308043088a020421f8a1e810300dc1e94043806e218451f8437008628f203cc1db147e00dc2238078802b005451e407990c2287c21d83d28023004451e404f836e287a00ac037009e10e40088a2b002a173a027c0111456013c5194015802228ac51982e3002a013e1218860802b287c01b8439058a2b845198237060e0b6c19880b71429004601b8a3301020dc40238403148210f400a8289147e176c1a88b25098601e407a82fd0ac608c4139823b0592013c008823702da047c1838a3b045609dc08b809a802b274c50f801505822852040c00d143d01f601b82ec80f30efc0ee4069806e0e92031c03716b9016601b82c4809304340248005124d012601b89270056252c49a802712be111c1e9883a808b247401b804912420114494843d05a2139c1be892500b20a7c48d81e311360a2c41680e1123d016601b80451252012421e837d068e249416884e70dce09ac48d830d062208240f1889a80930124493891b00b200ac034891c80b3018c02c8407123d018e48d81f311fe018c0248927075624740db8069005624940cf833100db)))) (q (q (ReplayFast.packedGroup 5 0xdc1ec801e807706dc0dd897680731b74037400987ee01841ee8008806b001c0174009946a230c5168009130100be50d802d9172006404d4029800e2872013ca511496009c4634025800e286a00fc005002d006601381290646006200ec0070049006600c802f05fe0a0c00e82210ae22b8400c85370ae6163c00f844507a1007e0048991007202fc1bf8a7c803b00641218873005a12dc120824300320a0c00e8097025e04e442a401d80520cc400485c909821644062801f076a03bc00e8028805b090400c8009005a17242608591006a00a419880c5003e184c00ec01d014500d62e485910b8a00244c8803906fe29f40648a52805b00640168591006a00ba01cc331068e03145384035848600240148331018a0244420401d803a10f44c9401d868e0072016c019005a00be0038a52805b090401680bf0cd229da016c23b04860a0c017802c803f29b41a3898c80330a0c094801f003212fc26b854d0b9213ac0da84a50145007e01c8283001200d40da85c90b9614dc273822109d608fc0e2801e806b07440948283007a165401a803b019d00f60e88283097e15cc01e403583a20a0c01a803d844200ee11f801f86a6007a01ac1d106a60a0c2b98549006a13aa01cc1290506002411280b70ae612fc2a484c10b2a006427581b503a20d5c01ac4a5016a054c0c885d6802f001c5114009806a06ec0048129050613ac2a6854509ae14dc2e28017003213141108225036a028415f8353047e12e40ab82eb0a021672004c035000e00245114035804e00c60038a50804f001c013402d817e21d2013c283004a2764507812f0212219a012c005141d007621e8a7280372c3c082885e802b001c5074013800e026a000c0070001003e0038008801b0154004800b887200da003c007001601dc006801b000a011409c80370876000c00782a90baa16a4009827d1459003e0058005001a001c04e8076801b006c00581390006001c0028015117a00dc509800f1469001e00d800b001a0d1c36e801d0bca0b0c01282b303260b6c0cb809f013207fc0568057000d00961a380ec803b000c1a383b100b5006e00e801b0043009403f401b8882002c029801b000a25e200dc00b003a006c002805301ca20fa00ec053008e002c00d8005001a014c4ba8139088206dc01b801d12fe09fc08f80eb01ce05dc07a802112f201041208447017a2612010c4030042261200ec005003a158c2b78273047602ac022401d800a25e441f847b1301006e005800500a625ea005c02b00a6006c005800d0076014c00d801d132625d40c7843f0162210200ec01b00a603640db801d0116260200ec1b70036) (ReplayFast.packedGroup 4 0x5c09380091452287419481b709ce024a004c00b0012001408a8445011a004200bc009000a04542228011008a035451a400b8016001c00280110032007a004c017000a0044078801a800b0054000800507860fdc1498037001217e400c802f00c20072004c01d0032002200ec00507860fdc14980370032007451a8a2d148e10dc0728862803b007400dc0070035007600e800507860fdc1498037000200542fc802c803b00141e183f705260c0c0018015000200ec045401b9436006614480370002005400c8011013a28d42fc8022803300541448037000a10e400080a30a92021c021809305d200ea002c029000a006422380450036035400883f707ba00ca00dc001008a005c0028019088e0354045801107ee0f7401d4005800a0094144800a8033005c00280010032284c5148a39024e0a2401b84370ada01e200cc005003228440368095009a004200cc005000200640538b0f000e019a00cc439006e0a24518843f1435001601480170032001400d8a2100a6020a00dc00100d2029c003801a800b01140408011022a10e42208037046a00b2000c02b000a00740008021002100060158005000200760028139006e00740088439000e007e0228a1b0112287200ec137000a007c00e803507ee09bc1478038803b001400e803b0272)) (q (ReplayFast.packedGroup 2 0x1740408a4a8007003c00480050026001c001898700220174154833b00a202bc18384e3001900460058001025e001c00488c7002209e411a800c8023001c004886707ee00140098065007d000e0058001025e001c0048003118d003e00480071255002e0188009801e00160028011002a0064000800b088a) (q (ReplayFast.packedGroup 1 0x400180a7161e1504004800710cd002e0078009000a004c005800d0146163c003805d011e06e40fd8a4a801b001c004800500aa0a2400780130016) (ReplayFast.packedGroup 0 0x24009800b000209e402a8289046a001c0134001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18518 : (runProg 6 (evenMask 217) (s18518,get4 s18518 0) p18518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h61 h66 h67 h74 h75 h85 h89 h105 h118 h119 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s18518 := ⟨⟨⟨⟨⟨⟨Z158,(R Z6552 u118 118),Z158,Z158⟩,⟨(R u96 Z1646 96),(R Z7537 u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2748,Z3870⟩,⟨⟨Z618,(R (R Z6836 u68 68) u89 89),Z618,Z618⟩,⟨Z1934,(R Z7689 u89 89),Z1934,Z1934⟩,Z3049,Z5224⟩,⟨⟨Z997,(R (R Z7070 u71 71) u85 85),Z997,Z997⟩,(R u74 Z2177 74),Z3378,Z5669⟩,⟨⟨(R Z1330 u10 10),(R (R Z7418 u83 83) u118 118),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2457 48),Z3647,(R (R Z6121 u71 71) u85 85)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6718 u68 68) u83 83),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7582 u83 83) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u119 Z2834 119),Z4811⟩,⟨⟨Z671,(R Z6891 u71 71),Z671,Z671⟩,⟨Z1978,(R Z7733 u99 99),Z1978,Z1978⟩,(R u61 Z3108 61),Z5290⟩,⟨⟨Z1096,(R (R (R Z7098 u71 71) u83 83) u99 99),Z1096,Z1096⟩,(R u48 Z2261 48),Z3454,Z5747⟩,⟨⟨(R u96 Z1440 96),(R Z7442 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2487 112),Z3719,(R Z6302 u85 85)⟩⟩,⟨⟨⟨Z359,(R (R Z6781 u68 68) u85 85),Z359,Z359⟩,⟨Z1821,(R Z7610 u83 83),Z1821,Z1821⟩,(R u61 (R u49 Z2911 49) 61),Z4935⟩,⟨⟨Z777,(R Z6965 u83 83),Z777,Z777⟩,⟨(R u48 Z2050 48),(R (R Z7782 u99 99) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3205 u118 118) u125 125),Z5372⟩,⟨⟨Z1159,(R (R Z7125 u71 71) u89 89),Z1159,Z1159⟩,(R u105 Z2332 105),Z3510,Z5859⟩,⟨⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R Z7474 u118 118),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,(R Z2574 u118 118),Z3799,(R Z6418 u83 83)⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6810 u68 68) u83 83),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1874,(R Z7650 u85 85),Z1874,Z1874⟩,Z2996,Z5143⟩,⟨⟨Z920,Z6995,Z920,Z920⟩,(R u105 (R (R Z2135 u73 73) u97 97) 105),Z3320,Z5529⟩,⟨⟨(R u96 Z1244 96),(R Z7398 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2385 112),Z3613,(R Z6018 u68 68)⟩,⟨⟨(R u32 Z1575 32),(R (R Z7507 u85 85) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2676,Z3849,(R (R Z6474 u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6592 u99 99),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1650 96),Z7544,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2755 u50 50),Z3881⟩,⟨⟨(R u9 Z624 9),(R (R Z6848 u68 68) u99 99),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1954,(R (R Z7697 u89 89) u99 99),Z1954,Z1954⟩,Z3054,Z5256⟩,⟨⟨Z1015,(R (R Z7083 u71 71) u85 85),Z1015,Z1015⟩,(R (R Z2212 u11 11) u41 41),Z3388,Z5692⟩,⟨⟨(R u74 Z1353 74),(R Z7424 u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2474 112),Z3660,(R (R Z6127 u71 71) u89 89)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6733 u68 68) u71 71),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1750,(R (R Z7588 u83 83) u99 99),Z1750,Z1750⟩,(R u119 Z2838 119),Z4854⟩,⟨⟨(R u74 Z702 74),(R (R Z6896 u71 71) u118 118),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1990,(R Z7739 u99 99),Z1990,Z1990⟩,(R u61 Z3115 61),Z5306⟩,⟨⟨Z1105,(R (R Z7105 u71 71) u83 83),Z1105,Z1105⟩,(R u112 Z2275 112),Z3460,Z5773⟩,⟨⟨(R u96 Z1452 96),(R Z7448 u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2507 113),Z3761,Z6310⟩⟩,⟨⟨⟨Z378,(R Z6785 u68 68),Z378,Z378⟩,⟨Z1834,(R Z7630 u83 83),Z1834,Z1834⟩,Z2946,Z5013⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6972 u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u112 Z2067 112),(R Z7803 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3236 u55 55),Z5389⟩,⟨⟨(R u32 Z1209 32),(R (R Z7132 u71 71) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2345 u125 125),Z3521,Z5895⟩,⟨⟨(R u32 Z1531 32),(R Z7481 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2628,Z3816,(R Z6440 u83 83)⟩⟩,⟨⟨⟨(R u75 Z544 75),(R (R Z6819 u68 68) u85 85),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1899,(R (R Z7657 u85 85) u99 99),Z1899,Z1899⟩,Z3005,Z5147⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z7004 u99 99) u118 118),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R (R Z2158 u10 10) u41 41),Z3331,Z5540⟩,⟨⟨(R u9 Z1260 9),(R Z7402 u99 99),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u48 Z2405 48),Z3618,(R Z6053 u85 85)⟩,⟨⟨(R u96 Z1599 96),(R Z7516 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2681,Z3856,(R Z6488 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z262,Z6662,Z262,Z262⟩,⟨(R u96 Z1654 96),(R (R Z7568 u83 83) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 Z2815 119),Z4763⟩,⟨⟨Z634,(R (R Z6858 u68 68) u118 118),Z634,Z634⟩,⟨Z1963,(R (R Z7703 u89 89) u99 99),Z1963,Z1963⟩,Z3077,Z5263⟩,⟨⟨(R (R Z1038 u68 68) u83 83),(R Z7087 u71 71),(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,(R u105 (R u75 Z2228 75) 105),Z3432,Z5707⟩,⟨⟨(R Z1383 u11 11),(R Z7431 u85 85),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u112 Z2478 112),Z3668,(R (R Z6136 u71 71) u99 99)⟩⟩,⟨⟨⟨Z320,(R (R (R Z6737 u68 68) u71 71) u89 89),Z320,Z320⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7595 u83 83),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2866,Z4871⟩,⟨⟨Z738,(R Z6948 u89 89),Z738,Z738⟩,⟨(R u119 Z2017 119),Z7746,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u61 Z3127 61),Z5312⟩,⟨⟨Z1133,(R (R Z7110 u71 71) u85 85),Z1133,Z1133⟩,Z2295,Z3491,Z5787⟩,⟨⟨(R u61 Z1476 61),(R Z7455 u99 99),(R u61 Z1476 61),(R u61 Z1476 61)⟩,(R u113 Z2515 113),Z3765,(R Z6330 u118 118)⟩⟩,⟨⟨⟨(R Z405 u68 68),(R Z6791 u68 68),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R Z1865 u99 99),(R (R (R Z7638 u85 85) u89 89) u118 118),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R Z2967 u50 50),Z5068⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6979 u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2076 112),(R u48 (R u32 Z3280 32) 48),Z5453⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7140 u71 71) u99 99) u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2360 48),Z3555,(R (R Z5958 u68 68) u71 71)⟩,⟨⟨(R u32 Z1535 32),(R (R Z7492 u83 83) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2648,Z3828,(R Z6453 u85 85)⟩⟩,⟨⟨⟨(R u75 Z548 75),(R (R (R Z6824 u68 68) u85 85) u118 118),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7664 u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z3020 u51 51),Z5183⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7011 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u105 Z2165 105),Z3339,Z5576⟩,⟨⟨(R u9 Z1270 9),Z7408,(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u112 Z2428 112),Z3633,Z6092⟩,⟨⟨(R u32 Z1628 32),(R Z7522 u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u61 (R u49 Z2698 49) 61),Z3860,(R Z6512 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6684 u118 118),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1658 96),(R (R Z7575 u83 83) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u119 Z2828 119),Z4782⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6887 u71 71),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1974 u118 118),(R Z7710 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3101,Z5267⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7093 u71 71),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u48 Z2249 48),Z3437,Z5743⟩,⟨⟨(R u32 Z1420 32),(R Z7436 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2482 112),Z3707,(R (R Z6150 u71 71) u118 118)⟩⟩,⟨⟨⟨Z353,(R (R (R Z6743 u68 68) u71 71) u118 118),Z353,Z353⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7603 u83 83) u99 99),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u61 (R u49 Z2898 49) 61),Z4910⟩,⟨⟨(R Z749 u11 11),(R (R Z6960 u83 83) u89 89),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u48 Z2044 48),(R Z7770 u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u61 Z3163 61),Z5362⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z7119 u71 71) u89 89) u99 99),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u61 Z2311 61),Z3498,Z5815⟩,⟨⟨(R u61 Z1485 61),Z7462,(R u61 Z1485 61),(R u61 Z1485 61)⟩,(R u113 Z2552 113),Z3773,(R Z6353 u85 85)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6798 u68 68),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1869 u68 68) u99 99),(R Z7644 u85 85),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,Z2992,Z5104⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6989 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u105 (R Z2130 u97 97) 105),(R u112 (R u96 Z3306 96) 112),Z5505⟩,⟨⟨(R u96 Z1229 96),(R Z7149 u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2375 112),Z3564,(R Z5990 u68 68)⟩,⟨⟨(R u96 Z1557 96),(R (R Z7501 u85 85) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2664,Z3832,(R Z6461 u85 85)⟩⟩,⟨⟨⟨Z565,(R (R (R Z6830 u68 68) u89 89) u99 99),Z565,Z565⟩,⟨Z1929,(R (R Z7679 u85 85) u118 118),Z1929,Z1929⟩,Z3032,Z5189⟩,⟨⟨Z991,(R Z7028 u118 118),Z991,Z991⟩,(R u105 (R u74 Z2169 74) 105),Z3357,Z5649⟩,⟨⟨Z1316,(R Z7413 u83 83),Z1316,Z1316⟩,(R u112 Z2432 112),Z3641,(R (R Z6117 u71 71) u83 83)⟩,⟨⟨(R u32 Z1642 32),(R Z7531 u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2736,Z3864,(R Z6534 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,(R Z6578 u99 99),Z159,Z159⟩,⟨(R u96 Z1647 96),Z7540,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2749,Z3874⟩,⟨⟨(R u9 Z619 9),(R (R Z6837 u68 68) u89 89),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1943,(R Z7691 u89 89),Z1943,Z1943⟩,Z3050,Z5225⟩,⟨⟨Z999,(R (R Z7071 u71 71) u89 89),Z999,Z999⟩,(R u74 Z2180 74),Z3380,Z5670⟩,⟨⟨(R Z1333 u10 10),(R Z7420 u83 83),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2471 48),Z3649,(R (R Z6123 u71 71) u85 85)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6719 u68 68) u85 85),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z7583 u83 83) u89 89) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u119 Z2835 119),Z4816⟩,⟨⟨(R Z694 u10 10),(R (R Z6892 u71 71) u99 99),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1981,(R Z7735 u99 99),Z1981,Z1981⟩,(R u61 Z3109 61),Z5303⟩,⟨⟨Z1100,(R (R Z7099 u71 71) u83 83),Z1100,Z1100⟩,(R u112 Z2269 112),Z3455,Z5749⟩,⟨⟨(R u96 Z1444 96),(R Z7444 u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u49 Z2499 49),Z3756,(R Z6304 u85 85)⟩⟩,⟨⟨⟨Z360,(R (R Z6782 u68 68) u89 89),Z360,Z360⟩,⟨Z1822,(R Z7620 u83 83),Z1822,Z1822⟩,(R u113 Z2921 113),Z4942⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6966 u83 83) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u112 Z2058 112),(R (R Z7788 u99 99) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3206 u118 118) u125 125),Z5374⟩,⟨⟨Z1160,(R (R Z7126 u71 71) u89 89),Z1160,Z1160⟩,(R u105 Z2334 105),Z3515,Z5869⟩,⟨⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z7476,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,(R u119 (R u113 Z2602 113) 119),Z3800,(R Z6428 u83 83)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R (R Z6813 u68 68) u83 83) u118 118),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7652 u85 85) u99 99),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2997,Z5144⟩,⟨⟨Z927,Z6998,Z927,Z927⟩,Z2136,Z3322,Z5533⟩,⟨⟨(R u96 Z1247 96),(R Z7399 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2388 112),Z3615,(R Z6020 u68 68)⟩,⟨⟨(R u32 Z1577 32),(R Z7512 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2678,Z3852,(R (R Z6476 u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6594 u99 99),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1651 96),(R Z7558 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2756 u50 50),Z4753⟩,⟨⟨Z628,(R (R (R Z6851 u68 68) u99 99) u118 118),Z628,Z628⟩,⟨Z1955,(R (R Z7699 u89 89) u99 99),Z1955,Z1955⟩,Z3067,Z5257⟩,⟨⟨Z1028,(R (R Z7084 u71 71) u89 89),Z1028,Z1028⟩,(R u105 Z2218 105),Z3393,Z5702⟩,⟨⟨(R Z1355 u89 89),(R (R Z7425 u85 85) u99 99),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2475 112),Z3661,(R (R Z6128 u71 71) u89 89)⟩⟩,⟨⟨⟨Z308,(R (R Z6734 u68 68) u71 71),Z308,Z308⟩,⟨Z1755,(R Z7589 u83 83),Z1755,Z1755⟩,Z2840,Z4857⟩,⟨⟨(R u74 Z715 74),Z6932,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1995,Z7742,Z1995,Z1995⟩,(R u61 Z3121 61),Z5308⟩,⟨⟨Z1108,(R (R (R Z7107 u71 71) u85 85) u89 89),Z1108,Z1108⟩,(R u112 Z2279 112),Z3462,Z5784⟩,⟨⟨(R u96 Z1457 96),Z7450,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2508 113),Z3762,(R Z6314 u99 99)⟩⟩,⟨⟨⟨Z379,(R Z6787 u68 68),Z379,Z379⟩,⟨Z1844,(R (R Z7633 u85 85) u89 89),Z1844,Z1844⟩,Z2958,Z5028⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6973 u85 85) u99 99),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2071 112),Z7805,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3260 u125 125),Z5413⟩,⟨⟨(R u32 Z1210 32),(R Z7134 u71 71),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2350 48),Z3522,Z5942⟩,⟨⟨(R u32 Z1532 32),Z7486,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2645,Z3817,(R Z6444 u83 83)⟩⟩,⟨⟨⟨(R u75 Z545 75),(R (R (R Z6820 u68 68) u85 85) u99 99),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7658 u85 85) u99 99),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3006,Z5164⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z7006 u99 99),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R (R Z2159 u10 10) u41 41),Z3333,Z5541⟩,⟨⟨Z1261,Z7403,Z1261,Z1261⟩,(R u48 Z2408 48),Z3619,(R Z6057 u89 89)⟩,⟨⟨(R u96 Z1600 96),(R (R Z7517 u89 89) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u61 (R u49 Z2686 49) 61),Z3857,(R Z6494 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6664,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1655 96),(R (R (R Z7569 u83 83) u85 85) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u119 Z2821 119),Z4773⟩,⟨⟨(R u9 Z637 9),(R Z6860 u68 68),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1968,(R Z7706 u89 89),Z1968,Z1968⟩,Z3078,Z5264⟩,⟨⟨(R (R Z1039 u68 68) u83 83),(R Z7089 u71 71),(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,(R u105 (R u75 Z2231 75) 105),Z3433,Z5713⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z7432 u85 85),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u112 Z2479 112),Z3670,(R Z6140 u71 71)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z6738 u68 68) u71 71),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7597 u83 83) u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R Z2892 u118 118),Z4875⟩,⟨⟨Z739,(R Z6950 u99 99),Z739,Z739⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z7754 u118 118),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,(R u61 Z3130 61),Z5353⟩,⟨⟨Z1138,(R (R (R Z7113 u71 71) u85 85) u118 118),Z1138,Z1138⟩,(R u61 Z2303 61),Z3493,Z5788⟩,⟨⟨(R u61 Z1479 61),(R (R Z7456 u99 99) u118 118),(R u61 Z1479 61),(R u61 Z1479 61)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3767,(R Z6331 u118 118)⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z6793 u68 68) u83 83),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R Z7640 u85 85) u89 89),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,(R Z2968 u50 50),Z5071⟩,⟨⟨Z883,(R (R Z6983 u89 89) u99 99),Z883,Z883⟩,Z2079,(R u48 (R u32 Z3283 32) 48),Z5456⟩,⟨⟨(R u32 Z1218 32),(R (R Z7142 u71 71) u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2361 48),Z3559,(R Z5970 u68 68)⟩,⟨⟨(R u96 Z1546 96),(R Z7493 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2649 u50 50) u51 51),Z3829,(R (R Z6457 u85 85) u99 99)⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),(R (R Z6826 u68 68) u85 85),(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨Z1924,(R Z7665 u85 85),Z1924,Z1924⟩,(R Z3021 u51 51),Z5184⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7013,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u105 (R u74 Z2166 74) 105),Z3351,Z5585⟩,⟨⟨(R u9 Z1273 9),Z7409,(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u112 Z2429 112),Z3635,(R Z6110 u71 71)⟩,⟨⟨(R u32 Z1629 32),Z7523,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u61 (R u49 Z2699 49) 61),Z3861,(R (R Z6516 u89 89) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z287,Z6704,Z287,Z287⟩,⟨Z1712,(R (R Z7578 u83 83) u89 89),Z1712,Z1712⟩,(R u119 Z2830 119),Z4789⟩,⟨⟨(R Z667 u73 73),(R (R Z6888 u71 71) u83 83),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1975 u118 118),(R Z7720 u89 89),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3103,Z5269⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R (R Z7095 u71 71) u83 83) u85 85),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R u48 Z2253 48),Z3439,Z5744⟩,⟨⟨(R u32 Z1426 32),(R Z7438 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2483 112),Z3708,(R Z6160 u71 71)⟩⟩,⟨⟨⟨Z354,(R (R Z6745 u68 68) u71 71),Z354,Z354⟩,⟨Z1818,(R Z7606 u83 83),Z1818,Z1818⟩,(R u49 Z2902 49),Z4916⟩,⟨⟨(R u75 Z762 75),(R Z6961 u83 83),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u48 Z2045 48),(R (R Z7771 u99 99) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u61 Z3165 61),Z5363⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R (R Z7120 u71 71) u89 89),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u61 Z2315 61),Z3500,Z5816⟩,⟨⟨(R u61 Z1486 61),(R Z7463 u118 118),(R u61 Z1486 61),(R u61 Z1486 61)⟩,(R u113 Z2556 113),Z3774,Z6380⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z6801 u68 68) u118 118),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1870 u68 68),(R Z7646 u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z2993,Z5137⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6990 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u112 (R u96 Z3309 96) 112),Z5508⟩,⟨⟨(R u96 Z1232 96),(R (R Z7164 u71 71) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2376 112),Z3566,(R (R Z5994 u68 68) u99 99)⟩,⟨⟨(R u96 Z1558 96),(R Z7502 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2670,Z3842,(R Z6463 u85 85)⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),(R (R Z6831 u68 68) u89 89),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1930,(R (R Z7680 u85 85) u118 118),Z1930,Z1930⟩,Z3044,Z5198⟩,⟨⟨Z992,Z7034,Z992,Z992⟩,(R u105 Z2170 105),Z3359,Z5654⟩,⟨⟨Z1322,(R (R Z7414 u83 83) u99 99),Z1322,Z1322⟩,(R u112 Z2434 112),Z3642,(R (R Z6118 u71 71) u83 83)⟩,⟨⟨(R u96 Z1643 96),(R Z7533 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2742,Z3866,Z6545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z6580 u99 99),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1648 96),(R Z7541 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2750,Z3875⟩,⟨⟨Z621,(R (R Z6843 u68 68) u118 118),Z621,Z621⟩,⟨Z1950,(R (R Z7692 u89 89) u118 118),Z1950,Z1950⟩,Z3051,Z5230⟩,⟨⟨Z1005,(R (R Z7073 u71 71) u99 99),Z1005,Z1005⟩,(R u74 Z2182 74),Z3384,Z5671⟩,⟨⟨(R u74 Z1347 74),(R Z7421 u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2472 112),Z3651,(R (R Z6125 u71 71) u89 89)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6722 u68 68) u99 99),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7585 u83 83) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u119 Z2836 119),Z4848⟩,⟨⟨Z695,(R Z6893 u71 71),Z695,Z695⟩,⟨Z1984,(R (R Z7736 u99 99) u118 118),Z1984,Z1984⟩,(R u61 Z3112 61),Z5304⟩,⟨⟨Z1101,(R (R (R Z7102 u71 71) u83 83) u118 118),Z1101,Z1101⟩,(R u112 Z2273 112),Z3456,Z5751⟩,⟨⟨(R u96 Z1450 96),Z7445,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3759,(R Z6306 u89 89)⟩⟩,⟨⟨⟨Z372,(R Z6783 u68 68),Z372,Z372⟩,⟨Z1828,(R (R Z7624 u83 83) u118 118),Z1828,Z1828⟩,(R u113 (R u105 Z2927 105) 113),Z5001⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6968 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u112 Z2061 112),(R (R Z7789 u99 99) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3208 u118 118) u125 125),Z5379⟩,⟨⟨Z1165,(R (R Z7128 u71 71) u99 99),Z1165,Z1165⟩,Z2336,Z3517,Z5870⟩,⟨⟨(R u32 Z1522 32),Z7477,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2603 113),Z3810,(R (R Z6432 u83 83) u118 118)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z6815 u68 68) u83 83),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7654 u85 85) u99 99),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2998,Z5145⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z7001 u99 99),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z2150,Z3326,Z5537⟩,⟨⟨Z1255,(R Z7400 u89 89),Z1255,Z1255⟩,(R u112 Z2389 112),Z3616,(R Z6024 u68 68)⟩,⟨⟨(R u32 Z1578 32),(R (R Z7513 u89 89) u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2679,Z3854,(R Z6481 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z247,Z6606,Z247,Z247⟩,⟨(R u96 Z1652 96),Z7564,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2757 u50 50),Z4757⟩,⟨⟨(R u9 Z630 9),(R (R Z6853 u68 68) u99 99),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1957,(R (R (R Z7700 u89 89) u99 99) u118 118),Z1957,Z1957⟩,Z3074,Z5258⟩,⟨⟨Z1030,(R Z7085 u71 71),Z1030,Z1030⟩,(R u105 (R u75 Z2219 75) 105),Z3394,Z5704⟩,⟨⟨Z1360,(R Z7428 u85 85),Z1360,Z1360⟩,(R u112 Z2476 112),Z3663,(R Z6132 u71 71)⟩⟩,⟨⟨⟨Z309,(R (R (R Z6735 u68 68) u71 71) u83 83),Z309,Z309⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7592 u83 83) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R Z2864 u55 55),Z4858⟩,⟨⟨Z721,(R Z6935 u89 89),Z721,Z721⟩,⟨(R Z2001 u55 55),(R Z7743 u118 118),(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u61 Z3124 61),Z5309⟩,⟨⟨Z1113,(R (R Z7108 u71 71) u85 85),Z1113,Z1113⟩,(R u112 Z2281 112),Z3488,Z5785⟩,⟨⟨Z1466,Z7451,Z1466,Z1466⟩,(R u113 Z2511 113),Z3763,Z6318⟩⟩,⟨⟨⟨(R Z403 u71 71),(R (R Z6788 u68 68) u118 118),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1856,(R (R (R Z7634 u85 85) u89 89) u99 99),Z1856,Z1856⟩,Z2959,Z5053⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6974 u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2073 112),(R Z7809 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3264,Z5414⟩,⟨⟨(R u32 Z1212 32),(R Z7135 u71 71),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2352 48),Z3524,(R Z5956 u68 68)⟩,⟨⟨(R u32 Z1533 32),(R (R Z7490 u83 83) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2646,Z3823,(R (R Z6450 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u67 Z546 67) 75),(R (R Z6821 u68 68) u85 85),(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7661 u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3009,Z5167⟩,⟨⟨Z941,(R Z7007 u99 99),Z941,Z941⟩,(R Z2162 u10 10),Z3335,Z5543⟩,⟨⟨(R u9 Z1264 9),Z7405,(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u48 Z2409 48),Z3620,(R Z6059 u89 89)⟩,⟨⟨(R u96 Z1601 96),(R Z7519 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u49 Z2687 49),Z3858,(R Z6496 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z6668,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1656 96),(R (R Z7570 u83 83) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u119 Z2822 119),Z4774⟩,⟨⟨Z660,(R (R Z6869 u68 68) u118 118),Z660,Z660⟩,⟨(R Z1971 u118 118),(R (R Z7707 u89 89) u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3080,Z5265⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R (R Z7090 u71 71) u118 118),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,(R u48 Z2243 48),Z3434,Z5714⟩,⟨⟨(R u32 Z1418 32),(R Z7434 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2480 112),Z3672,(R Z6146 u71 71)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z6740 u68 68) u71 71),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z7600 u83 83) u99 99) u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2893,Z4900⟩,⟨⟨(R Z746 u11 11),(R Z6954 u118 118),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u48 Z2032 48),Z7757,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u61 Z3131 61),Z5359⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z7115 u71 71) u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u61 Z2305 61),Z3495,Z5801⟩,⟨⟨(R u61 Z1482 61),(R Z7458 u99 99),(R u61 Z1482 61),(R u61 Z1482 61)⟩,(R u113 Z2550 113),Z3769,Z6338⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R Z6794 u68 68) u85 85),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R Z7641 u85 85) u89 89),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,(R Z2970 u50 50),Z5072⟩,⟨⟨Z894,(R Z6984 u89 89),Z894,Z894⟩,(R u105 Z2110 105),(R u48 (R u32 Z3284 32) 48),Z5472⟩,⟨⟨(R u32 Z1219 32),(R Z7146 u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2362 48),Z3560,(R (R Z5981 u68 68) u85 85)⟩,⟨⟨(R u96 Z1547 96),(R (R Z7496 u83 83) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2651 u50 50) u51 51),Z3830,(R (R Z6458 u85 85) u99 99)⟩⟩,⟨⟨⟨(R u75 (R u67 Z558 67) 75),(R (R Z6827 u68 68) u85 85),(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨Z1925,(R (R Z7673 u85 85) u118 118),Z1925,Z1925⟩,(R Z3023 u51 51),Z5185⟩,⟨⟨Z989,Z7014,Z989,Z989⟩,(R u105 Z2167 105),Z3352,Z5597⟩,⟨⟨(R Z1276 u17 17),(R (R Z7411 u83 83) u85 85),(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R u112 Z2430 112),Z3637,(R Z6112 u71 71)⟩,⟨⟨(R u32 Z1631 32),(R Z7526 u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u49 Z2700 49),Z3862,(R Z6524 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z289,(R (R Z6713 u68 68) u71 71),Z289,Z289⟩,⟨Z1723,(R (R (R Z7579 u83 83) u89 89) u99 99),Z1723,Z1723⟩,(R u119 Z2831 119),Z4802⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6889 u71 71) u85 85),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1976 u118 118),(R (R Z7724 u89 89) u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3104,Z5284⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z7096 u71 71) u83 83) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R u48 Z2254 48),Z3451,Z5745⟩,⟨⟨(R u32 Z1431 32),(R (R Z7439 u89 89) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2484 112),Z3712,(R Z6164 u71 71)⟩⟩,⟨⟨⟨Z356,(R Z6779 u68 68),Z356,Z356⟩,⟨Z1819,(R (R Z7607 u83 83) u118 118),Z1819,Z1819⟩,(R u61 (R u49 Z2904 49) 61),Z4926⟩,⟨⟨(R u75 Z763 75),(R (R Z6962 u83 83) u99 99),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u48 Z2047 48),(R Z7773 u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u61 Z3166 61),Z5369⟩,⟨⟨(R Z1147 u118 118),(R (R Z7122 u71 71) u89 89),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u105 Z2326 105),Z3505,Z5834⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z7465,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u113 Z2557 113),Z3793,(R Z6384 u118 118)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R (R Z6806 u68 68) u83 83) u85 85),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1871,(R (R Z7647 u85 85) u118 118),Z1871,Z1871⟩,Z2994,Z5138⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6992 u99 99),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u112 (R u96 Z3310 96) 112),Z5521⟩,⟨⟨(R u96 Z1238 96),(R (R Z7165 u71 71) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2377 112),Z3568,(R Z5998 u68 68)⟩,⟨⟨(R u96 Z1559 96),(R (R Z7503 u85 85) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2673,Z3847,(R Z6469 u85 85)⟩⟩,⟨⟨⟨(R Z590 u11 11),(R (R Z6833 u68 68) u89 89),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1931,(R Z7685 u85 85),Z1931,Z1931⟩,Z3046,Z5211⟩,⟨⟨Z993,(R Z7068 u71 71),Z993,Z993⟩,(R u105 (R u74 Z2171 74) 105),Z3372,Z5661⟩,⟨⟨Z1325,(R Z7415 u83 83),Z1325,Z1325⟩,(R u112 Z2435 112),Z3644,(R (R Z6119 u71 71) u83 83)⟩,⟨⟨(R u96 Z1644 96),(R (R Z7534 u99 99) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2743,Z3868,Z6546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R (R Z6584 u99 99) u118 118),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1649 96),Z7543,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2754,Z3880⟩,⟨⟨Z622,(R Z6845 u68 68),Z622,Z622⟩,⟨Z1951,(R Z7694 u89 89),Z1951,Z1951⟩,Z3052,Z5233⟩,⟨⟨Z1014,(R (R Z7077 u71 71) u118 118),Z1014,Z1014⟩,Z2189,Z3385,Z5679⟩,⟨⟨(R u74 Z1350 74),(R (R Z7423 u85 85) u89 89),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2473 112),Z3656,(R (R Z6126 u71 71) u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6726 u68 68) u118 118),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1749,(R (R Z7586 u83 83) u89 89),Z1749,Z1749⟩,(R u119 Z2837 119),Z4850⟩,⟨⟨(R Z697 u10 10),(R Z6895 u71 71),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1988,(R Z7738 u99 99),Z1988,Z1988⟩,(R u61 Z3114 61),Z5305⟩,⟨⟨Z1102,(R (R Z7104 u71 71) u83 83),Z1102,Z1102⟩,(R u112 Z2274 112),Z3458,Z5760⟩,⟨⟨(R u96 Z1451 96),Z7447,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2506 113),Z3760,(R Z6308 u89 89)⟩⟩,⟨⟨⟨Z377,(R (R Z6784 u68 68) u99 99),Z377,Z377⟩,⟨Z1833,(R (R Z7625 u83 83) u118 118),Z1833,Z1833⟩,(R u113 (R u105 Z2933 105) 113),Z5007⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6971 u85 85) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u112 Z2065 112),(R Z7794 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3211,Z5381⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R Z7131 u71 71),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,(R u105 Z2339 105),Z3519,Z5871⟩,⟨⟨(R u32 Z1530 32),(R Z7480 u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u119 (R u113 Z2612 113) 119),Z3813,(R Z6438 u83 83)⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),(R (R (R Z6818 u68 68) u85 85) u89 89),(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7655 u85 85) u99 99) u118 118),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2999,Z5146⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z7003 u99 99),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z2153,Z3328,Z5538⟩,⟨⟨(R u9 Z1257 9),Z7401,(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u48 Z2403 48),Z3617,Z6042⟩,⟨⟨(R u32 Z1580 32),(R Z7514 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2680,Z3855,(R Z6485 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6656 u118 118),Z261,Z261⟩,⟨(R u96 Z1653 96),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z2759 u50 50),Z4759⟩,⟨⟨(R u9 Z631 9),(R Z6857 u68 68),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1959,(R (R Z7702 u89 89) u99 99),Z1959,Z1959⟩,Z3075,Z5260⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R (R Z7086 u71 71) u99 99),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,(R u105 Z2227 105),Z3395,Z5706⟩,⟨⟨Z1375,(R (R Z7429 u85 85) u118 118),Z1375,Z1375⟩,(R u112 Z2477 112),Z3665,(R (R Z6134 u71 71) u99 99)⟩⟩,⟨⟨⟨Z310,(R (R (R Z6736 u68 68) u71 71) u85 85),Z310,Z310⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7594 u83 83),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R Z2865 u55 55),Z4860⟩,⟨⟨Z724,(R Z6937 u99 99),Z724,Z724⟩,⟨(R u119 Z2006 119),Z7745,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u61 Z3126 61),Z5310⟩,⟨⟨Z1114,(R (R (R Z7109 u71 71) u85 85) u99 99),Z1114,Z1114⟩,(R u112 Z2286 112),Z3489,Z5786⟩,⟨⟨(R u61 Z1473 61),(R Z7453 u99 99),(R u61 Z1473 61),(R u61 Z1473 61)⟩,(R u113 Z2512 113),Z3764,(R Z6329 u118 118)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R Z6790 u68 68),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨Z1858,(R (R Z7635 u85 85) u89 89),Z1858,Z1858⟩,Z2962,Z5062⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6976 u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2074 112),(R Z7810 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5416⟩,⟨⟨(R u32 Z1215 32),(R (R Z7137 u71 71) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2359 48),Z3525,(R (R Z5957 u68 68) u71 71)⟩,⟨⟨(R u32 Z1534 32),(R Z7491 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2647,Z3827,(R (R Z6452 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),(R (R Z6823 u68 68) u85 85),(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7662 u85 85) u118 118),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3018,Z5178⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7010,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u105 Z2164 105),Z3337,Z5574⟩,⟨⟨(R u9 Z1266 9),(R Z7406 u118 118),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u48 Z2410 48),Z3632,(R Z6084 u118 118)⟩,⟨⟨(R u96 Z1602 96),(R Z7520 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u49 Z2688 49),Z3859,(R (R Z6498 u89 89) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6680 u118 118),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1657 96),(R (R (R Z7573 u83 83) u85 85) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u119 Z2827 119),Z4779⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6875 u68 68) u118 118),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1973 u118 118),(R Z7709 u89 89),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3099,Z5266⟩,⟨⟨(R Z1041 u68 68),(R Z7092 u71 71),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u48 Z2248 48),Z3436,Z5727⟩,⟨⟨(R u32 Z1419 32),(R (R Z7435 u89 89) u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2481 112),Z3684,(R Z6148 u71 71)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6742 u68 68) u71 71),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7602 u83 83) u99 99),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u49 Z2895 49),Z4903⟩,⟨⟨(R Z747 u11 11),(R (R Z6959 u83 83) u85 85),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u48 Z2039 48),Z7766,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3158,Z5360⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R (R Z7118 u71 71) u89 89),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u61 Z2309 61),Z3496,Z5813⟩,⟨⟨(R u61 Z1484 61),(R Z7459 u99 99),(R u61 Z1484 61),(R u61 Z1484 61)⟩,(R u113 Z2551 113),Z3771,Z6340⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R Z6795 u68 68) u89 89),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1868 u68 68) u99 99),(R (R Z7643 u85 85) u99 99),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,(R Z2971 u50 50),Z5103⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6987 u89 89) u118 118),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u105 Z2115 105),(R u112 (R u96 Z3300 96) 112),Z5480⟩,⟨⟨(R u32 Z1221 32),(R (R Z7147 u71 71) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2364 48),Z3561,(R (R Z5986 u68 68) u89 89)⟩,⟨⟨(R u96 Z1556 96),(R Z7498 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2652 u50 50) u51 51),Z3831,(R (R Z6459 u85 85) u99 99)⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),(R (R Z6829 u68 68) u89 89),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1927,(R Z7676 u85 85),Z1927,Z1927⟩,Z3031,Z5186⟩,⟨⟨Z990,(R Z7022 u118 118),Z990,Z990⟩,(R u105 Z2168 105),Z3353,Z5624⟩,⟨⟨Z1307,(R (R Z7412 u83 83) u89 89),Z1307,Z1307⟩,(R u112 Z2431 112),Z3639,(R Z6114 u71 71)⟩,⟨⟨(R u32 Z1636 32),Z7528,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u119 (R u113 Z2719 113) 119),Z3863,(R Z6528 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z293,(R Z6716 u68 68),Z293,Z293⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7580 u83 83) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u119 Z2833 119),Z4808⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6890 u71 71) u89 89),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1977,(R Z7730 u89 89),Z1977,Z1977⟩,(R u61 Z3107 61),Z5287⟩,⟨⟨Z1095,(R (R Z7097 u71 71) u83 83),Z1095,Z1095⟩,(R u48 Z2259 48),Z3452,Z5746⟩,⟨⟨(R u32 Z1432 32),(R Z7441 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2485 112),Z3715,Z6294⟩⟩,⟨⟨⟨Z357,(R (R Z6780 u68 68) u83 83),Z357,Z357⟩,⟨Z1820,(R Z7609 u83 83),Z1820,Z1820⟩,(R u49 Z2908 49),Z4932⟩,⟨⟨(R Z774 u71 71),(R Z6963 u83 83),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u48 Z2048 48),(R Z7774 u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3184,Z5370⟩,⟨⟨Z1148,(R (R (R Z7123 u71 71) u89 89) u118 118),Z1148,Z1148⟩,(R u105 Z2328 105),Z3506,Z5849⟩,⟨⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z7466,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,(R u113 Z2558 113),Z3794,(R (R Z6414 u83 83) u99 99)⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1873,(R Z7649 u85 85),Z1873,Z1873⟩,Z2995,Z5140⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z6993,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,(R u105 (R (R Z2134 u73 73) u97 97) 105),Z3318,Z5526⟩,⟨⟨(R u96 Z1241 96),(R Z7170 u71 71),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2378 112),Z3572,(R Z6006 u68 68)⟩,⟨⟨(R u32 Z1573 32),(R Z7504 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2675,Z3848,(R Z6472 u85 85)⟩⟩,⟨⟨⟨(R u75 (R u74 Z595 74) 75),(R (R (R Z6834 u68 68) u89 89) u118 118),(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1932,(R (R Z7688 u89 89) u99 99),Z1932,Z1932⟩,Z3048,Z5217⟩,⟨⟨Z995,(R (R Z7069 u71 71) u83 83),Z995,Z995⟩,(R u105 (R u74 Z2172 74) 105),Z3375,Z5668⟩,⟨⟨Z1329,(R Z7417 u83 83),Z1329,Z1329⟩,(R u112 Z2436 112),Z3645,(R (R Z6120 u71 71) u83 83)⟩,⟨⟨(R u96 Z1645 96),(R Z7536 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2744,Z3869,Z6548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18518 ok18518)
