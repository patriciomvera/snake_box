import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s19914 : Store4 := (node (node (node (node (node (node (lf 1597575) (lf 16510124150) (lf 1597575) (lf 1597575)) (lf 12819325103) (lf 68177036410924) (lf 9371909855430677545006)) (node (node (lf 120409073885339) (lf 7453286324582622838798) (lf 120409073885339) (lf 120409073885339)) (lf 119860593516738) (lf 69827377979483) (lf 9150666036628746534988)) (node (node (lf 128104984289447) (lf 7748542329347709157414) (lf 128104984289447) (lf 128104984289447)) (lf 135804250415303) (lf 3383707) (lf 1157509776159227918)) (node (lf 16443154597) (lf 17114587355) (lf 8043564134837543878696) (lf 141300532609094))) (node (node (node (lf 25840603766799) (lf 134152364916786) (lf 25840603766799) (lf 25840603766799)) (lf 1548465) (lf 16443662515) (lf 9371864823832450269238)) (node (node (lf 17044242358287) (lf 137449960325142) (lf 17044242358287) (lf 17044242358287)) (lf 113813078204559) (lf 114852675792889672658288700) (lf 9372026966613175435342)) (node (node (lf 11611185293) (lf 9224281872839343685702) (lf 11611185293) (lf 11611185293)) (lf 16711885013) (lf 7896026197850478526480) (lf 141301337702422)) (node (lf 1107989974287311014) (lf 1810641) (lf 9371846801737359360040) (lf 1157559260223012968))) (node (node (node (lf 927837191354318991) (lf 127552744914966) (lf 927837191354318991) (lf 927837191354318991)) (lf 5235081287) (lf 134705544077493) (lf 8043744288718243676218)) (node (node (lf 1319065) (lf 1108019656671526934) (lf 1319065) (lf 1319065)) (lf 14027432081) (lf 2105585) (lf 9372081014206750490710)) (node (lf 7583703057) (lf 138003676356811) (lf 9372026936926361485336) (lf 1157562553523453978)) (node (lf 67623924949019) (lf 16443580645) (lf 9298239969427482083368) (lf 13557137482))) (node (node (node (lf 14228553880) (lf 1107994369380499526) (lf 14228553880) (lf 14228553880)) (lf 7047028807) (lf 9372063017957968363734) (lf 9298122893429356281928)) (node (node (lf 3624255527) (lf 1125984577426128922) (lf 3624255527) (lf 3624255527)) (lf 64327672045651) (lf 3440961) (lf 13288874054)) (node (lf 133053122248883) (lf 14832853197) (lf 9371864810638310735902) (lf 141298385125414)) (node (lf 8389107757) (lf 65978214719560) (lf 9150404811357684154414) (lf 13288128534)))) (node (node (node (node (lf 13356032135) (lf 111061815083046) (lf 13356032135) (lf 13356032135)) (lf 12819292319) (lf 8523472943) (lf 9372062977818008420398)) (node (node (lf 981886983952629915) (lf 9224470993237368012814) (lf 981886983952629915) (lf 981886983952629915)) (lf 121509793849485) (lf 69277555056730) (lf 9372062994310682837068)) (node (node (lf 8560118009301034123428) (lf 9224416963235979001894) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9076798002144061571270) (lf 981897981551394894) (lf 1157536164438687758)) (node (lf 65424633258023) (lf 14967038111) (lf 9371729708147047514152) (lf 1157540566511796298))) (node (node (node (lf 42884040736783) (lf 134153707094086) (lf 42884040736783) (lf 42884040736783)) (lf 2105521) (lf 16846315731) (lf 8043744286519220420662)) (node (node (lf 86441664369572614550798350) (lf 1098976173398310934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 999913480378728590) (lf 2089087) (lf 9150666041026793046100)) (node (node (lf 1433647) (lf 9224471026222716846154) (lf 1433647) (lf 1433647)) (lf 67626072694859) (lf 9371864802941729341456) (lf 141303619682326)) (node (lf 8120639513) (lf 2105561) (lf 7896134297435675148328) (lf 141303753916524))) (node (node (node (lf 1225023082331373585) (lf 747682209934393370) (lf 1225023082331373585) (lf 1225023082331373585)) (lf 127007486189767) (lf 9150688575524852891828) (lf 9150666026733141884986)) (node (node (lf 125906229469349) (lf 6567788572444494970906) (lf 125906229469349) (lf 125906229469349)) (lf 6040485971) (lf 3547567) (lf 9372063002007264231514)) (node (lf 11879686313) (lf 120410684874907) (lf 9371765730346996776988) (lf 141301338374226)) (node (lf 12819325107) (lf 16577798375) (lf 7600977387255553949740) (lf 16375709812))) (node (node (node (lf 47832447000599) (lf 747675606019391502) (lf 47832447000599) (lf 47832447000599)) (lf 118761216090310) (lf 9372063017957162926262) (lf 9372026963314640552008)) (node (node (lf 100616656707719) (lf 1125991177314582566) (lf 100616656707719) (lf 100616656707719)) (lf 14832804051) (lf 3375457) (lf 17248878696)) (node (lf 64325255864371) (lf 16980353237) (lf 9371873817837565493278) (lf 1157562554328760358)) (node (lf 16980091067) (lf 9150666052579048063176) (lf 7600977388355065577518) (lf 16375513110)))) (node (node (node (node (lf 112711552868493) (lf 134151559610406) (lf 112711552868493) (lf 112711552868493)) (lf 17114325151) (lf 7584194641) (lf 8855392017465150701620)) (node (node (lf 10478164998020239958042) (lf 1107970178647539734) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 5436465227) (lf 138005018534075) (lf 9150548944137946316878)) (node (node (lf 12483674284) (lf 9002902918560800620594) (lf 12483674284) (lf 12483674284)) (lf 8120901717) (lf 1144046259834699888) (lf 1157559254183215118)) (node (lf 135802102669491) (lf 761937) (lf 8855256902879259574312) (lf 1157560357721391178))) (node (node (node (lf 96217938927759) (lf 137452510462026) (lf 96217938927759) (lf 96217938927759)) (lf 1663171) (lf 2007157) (lf 9150666024534118629430)) (node (node (lf 8191210140627843104910) (lf 1044946171204288534) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436448841) (lf 1153061709118423230) (lf 9150566962934502342742)) (node (lf 12819226791) (lf 121510733439179) (lf 9371909838938003128336) (lf 1157533966220705818)) (node (lf 16711622839) (lf 9445732885817342951584) (lf 9371873823335123632168) (lf 1157562559697469558))) (node (node (node (lf 936845490254913678) (lf 1107976777194455078) (lf 936845490254913678) (lf 936845490254913678)) (lf 127008023109831) (lf 69827109511223) (lf 8043708267617806041160)) (node (node (lf 125355869667493) (lf 7305712378589747757082) (lf 125355869667493) (lf 125355869667493)) (lf 133605361377491) (lf 3424537) (lf 9372081032898448162936)) (node (lf 31889461510195) (lf 8191345281055680184474) (lf 9372026939125384740892) (lf 141303754293366)) (node (lf 12550824091) (lf 16577781927) (lf 9371909854331165917228) (lf 91268994875406))) (node (node (node (lf 10330573028833030774806) (lf 747687707626749966) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 50033081294923) (lf 113643749955258445950812216) (lf 8855365009061525962828)) (node (node (lf 127005338427527) (lf 909835987386449990) (lf 127005338427527) (lf 127005338427527)) (lf 1761367) (lf 3457393) (lf 17249026170)) (node (lf 12685058227) (lf 16980353181) (lf 9150666011339979096094) (lf 1157552659529269298)) (node (lf 12684992669) (lf 9150666052578913616040) (lf 8043708253324154880046) (lf 97866870046746)))) (node (node (node (node (lf 112161729937549) (lf 111062620389426) (lf 112161729937549) (lf 112161729937549)) (lf 1564857) (lf 140753663295664) (lf 9372062981116543303732)) (node (node (lf 12684861581) (lf 115459727441942) (lf 12684861581) (lf 12684861581)) (lf 5302181903) (lf 1135045111048782010) (lf 9150566958536455831630)) (node (node (lf 1417261) (lf 9076707909254282559538) (lf 1417261) (lf 1417261)) (lf 14564384969) (lf 7895918111459421437968) (lf 141298384551958)) (node (lf 135802505322663) (lf 1827025) (lf 8855274917277769089064) (lf 1157559258746617938))) (node (node (node (lf 113811198697607) (lf 11007000598) (lf 113811198697607) (lf 113811198697607)) (lf 696397) (lf 68727329169461) (lf 9372080996614564446262)) (node (node (lf 270361) (lf 1126010965704917014) (lf 270361) (lf 270361)) (lf 14027448525) (lf 1056889) (lf 9298239994716249522262)) (node (lf 7583703087) (lf 121510733373595) (lf 9371846792941266337816) (lf 1157552657918656538)) (node (lf 12416524441) (lf 1990887) (lf 9298122875837170237480) (lf 1343628))) (node (node (node (lf 14295670937) (lf 1044932979480920114) (lf 14295670937) (lf 14295670937)) (lf 8486430125394151096454) (lf 65978684325942) (lf 9371873840927309676616)) (node (node (lf 30239724216359) (lf 9224263834251578359834) (lf 30239724216359) (lf 30239724216359)) (lf 1089990970819895490) (lf 3359007) (lf 17248141326)) (node (lf 102816619602099) (lf 8389369941) (lf 7896026205547059920926) (lf 1157533967026012198)) (node (lf 9224227824150620029082) (lf 66528037642313) (lf 9372080991117006307372) (lf 135249460641806))) (node (node (node (lf 50029859676187) (lf 1125990076326559758) (lf 50029859676187) (lf 50029859676187)) (lf 6040436811) (lf 136905775456473) (lf 9371900864724097204300)) (node (node (lf 1035927981531652230) (lf 1126008769500627014) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 65426781003799) (lf 3449251) (lf 17248125036)) (node (lf 12416622757) (lf 8523604047) (lf 9372080983420424912926) (lf 1157562555134066738)) (node (lf 4228243487) (lf 68726792233005) (lf 9371873826633658515502) (lf 13557334090))))) (node (node (node (node (node (lf 1589382) (lf 16778559610) (lf 1589382) (lf 1589382)) (lf 12819325087) (lf 8523751503) (lf 9150666020136072118318)) (node (node (lf 120409073901723) (lf 8560090969007209201678) (lf 120409073901723) (lf 120409073901723)) (lf 1679437) (lf 69827377979451) (lf 9298239989218691383372)) (node (node (lf 128104984289445) (lf 9002920926362240368678) (lf 128104984289445) (lf 128104984289445)) (lf 122609976631495) (lf 981894683016511560) (lf 1157516373229092878)) (node (lf 9002857885867424759972) (lf 14967070879) (lf 8855220874082240544808) (lf 1157559257941311558))) (node (node (node (lf 43432789811215) (lf 135251876560946) (lf 43432789811215) (lf 43432789811215)) (lf 2105533) (lf 16846348531) (lf 7896134305132256542774)) (node (node (lf 34636696870927) (lf 1125991174495322134) (lf 34636696870927) (lf 34636696870927)) (lf 122609439694991) (lf 114852675792886373586534460) (lf 9298276019115222040654)) (node (node (lf 12684992653) (lf 9224317901636362715206) (lf 12684992653) (lf 12684992653)) (lf 14564368537) (lf 9150404794865009737744) (lf 127554154201110)) (node (lf 8120639543) (lf 2105565) (lf 8855355982071061905448) (lf 1157560359734657128))) (node (node (node (lf 927837191354310790) (lf 9396125718) (lf 927837191354310790) (lf 927837191354310790)) (lf 5771952199) (lf 9298276040563618513108) (lf 9150548933142830039098)) (node (node (lf 1319057) (lf 1126035154961088534) (lf 1319057) (lf 1319057)) (lf 1728595) (lf 3416479) (lf 9150666044325327929434)) (node (lf 11879702701) (lf 122610245001371) (lf 9372062965723380514840) (lf 141299190890546)) (node (lf 12685107379) (lf 15638241445) (lf 9372026945722454507560) (lf 14094008402))) (node (node (node (lf 14228553884) (lf 1107996568403755082) (lf 14228553884) (lf 14228553884)) (lf 128107132035271) (lf 9372063017957968363702) (lf 9371909869724328706120)) (node (node (lf 100617059377319) (lf 801732004143317030) (lf 100617059377319) (lf 100617059377319)) (lf 7852433491) (lf 3473729) (lf 17248600134)) (node (lf 133053390684339) (lf 16980353243) (lf 7896134291938117009438) (lf 1157559255793827878)) (node (lf 8389107741) (lf 65978214719528) (lf 7600959373956556062766) (lf 13556596758)))) (node (node (node (node (lf 108862792384647) (lf 115459861659686) (lf 108862792384647) (lf 108862792384647)) (lf 17114325175) (lf 7516831790) (lf 9372080992216517935150)) (node (node (lf 119859250954395) (lf 90170288455702) (lf 119859250954395) (lf 119859250954395)) (lf 120960239378634) (lf 68177976049722) (lf 9372081008709192351820)) (node (node (lf 1044936280432255142) (lf 9224471006431507546150) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 999917878962176198) (lf 981902379597906006) (lf 1157540562485264398)) (node (lf 65424633258007) (lf 17114587343) (lf 7379517376979811090472) (lf 1157552661139882058))) (node (node (node (lf 87420906365063) (lf 135253218738246) (lf 87420906365063) (lf 87420906365063)) (lf 2105505) (lf 16846315699) (lf 8855401025763917086774)) (node (node (lf 855771900802187406) (lf 1107983372787269654) (lf 855771900802187406) (lf 855771900802187406)) (lf 999913480378695822) (lf 8523833463) (lf 9298239993616737894484)) (node (lf 3154436111) (lf 50033349713947) (lf 7896134284241535614992) (lf 141303753916438)) (node (lf 12416639157) (lf 1777825) (lf 8855364989270316662824) (lf 141304022384748))) (node (node (node (lf 97316511015053) (lf 801732002532704294) (lf 97316511015053) (lf 97316511015053)) (lf 113812943986823) (lf 9298276040562678857908) (lf 9298239979323086733370)) (node (node (lf 125906229502117) (lf 7305658335394219212826) (lf 125906229502117) (lf 125906229502117)) (lf 6040502355) (lf 3408145) (lf 9298276037806919712880)) (node (lf 11879686289) (lf 138003407855771) (lf 9371846795140289593372) (lf 141302814769256)) (node (lf 105015911276699) (lf 15638257863) (lf 9371864818334892130348) (lf 16509927542))) (node (node (node (lf 47282624069655) (lf 1107963581577740302) (lf 47282624069655) (lf 47282624069655)) (lf 1044953874766045382) (lf 9372058511608756486326) (lf 9372062992111659581512)) (node (node (lf 127004935774343) (lf 891810593760657458) (lf 127004935774343) (lf 127004935774343)) (lf 16443416787) (lf 3408225) (lf 2105452)) (node (lf 11363716799950966136882) (lf 14832803997) (lf 8855392005370522796062) (lf 1157533967831318578)) (node (lf 12685058221) (lf 9150666052579048063144) (lf 8855355985369596788782) (lf 16509747222)))) (node (node (node (node (lf 112711552966797) (lf 135251071254566) (lf 112711552966797) (lf 112711552966797)) (lf 499761) (lf 7584194609) (lf 8855419039062914973748)) (node (node (lf 1279072875734892573) (lf 97867541135382) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 5302214727) (lf 1144052860663513306) (lf 9298122896727891165262)) (node (node (lf 1425580) (lf 9224263847445717893170) (lf 1425580) (lf 1425580)) (lf 8120901705) (lf 1144052856904466556) (lf 1157560353694859278)) (node (lf 135802102669479) (lf 106390194915959185433296928) (lf 9150404808059149271080) (lf 1157562556744679498))) (node (node (node (lf 113811198713999) (lf 137455463252086) (lf 113811198713999) (lf 113811198713999)) (lf 1728707) (lf 68727597867093) (lf 9298239977124063477814)) (node (node (lf 999903581619609742) (lf 111057922768918) (lf 999903581619609742) (lf 999903581619609742)) (lf 7583965261) (lf 1153061708849987774) (lf 9298140915524447191126)) (node (lf 11745419407) (lf 138003542139091) (lf 9372026932528314974224) (lf 1157536165243994138)) (node (lf 12416622761) (lf 1892581) (lf 8043744278822639026216) (lf 9530605582))) (node (node (node (lf 936845490254913676) (lf 1125991175703969830) (lf 936845490254913676) (lf 936845490254913676)) (lf 118211393151111) (lf 66528440148023) (lf 8855365006862502707272)) (node (node (lf 125356406538405) (lf 9076599809669085937690) (lf 125356406538405) (lf 125356406538405)) (lf 8929206034056162730178) (lf 3490073) (lf 141303619682337)) (node (lf 3624304691) (lf 9224371956933029675162) (lf 7600842271570151194654) (lf 137449960644730)) (node (lf 16845856947) (lf 15503777959) (lf 9150666019036560490540) (lf 97866064740366))) (node (node (node (lf 1261056277933719577) (lf 801730903155294222) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 49483258363979) (lf 113643749955258445145505848) (lf 9150512914241415659596)) (node (node (lf 1035927981531660455) (lf 945864784405479494) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 65427317907539) (lf 3482023) (lf 17248124950)) (node (lf 12148170917) (lf 8523604059) (lf 9298239963929923944478) (lf 141299190431794)) (node (lf 16980091053) (lf 68727060930637) (lf 8855364992568851546158) (lf 11141414950)))) (node (node (node (node (lf 112161730035853) (lf 115460666966066) (lf 112161730035853) (lf 112161730035853)) (lf 1564849) (lf 16577896691) (lf 8855337975369133785142)) (node (node (lf 14832345229) (lf 11006738454) (lf 14832345229) (lf 14832345229)) (lf 114912858300615) (lf 1144052310303523002) (lf 9371927887421373104206)) (node (node (lf 11879686309) (lf 9076897060438632464434) (lf 11879686309) (lf 11879686309)) (lf 16711885015) (lf 8855148803294062952464) (lf 141299189956630)) (node (lf 855785096552530086) (lf 2105567) (lf 9150422822457658785832) (lf 1157560358258262098))) (node (node (node (lf 113811198828687) (lf 97865930522646) (lf 113811198828687) (lf 113811198828687)) (lf 5637767240) (lf 68177774944340) (lf 8855337977568157040698)) (node (node (lf 270353) (lf 127550597431318) (lf 270353) (lf 270353)) (lf 14027448521) (lf 2105599) (lf 9372026971011221946454)) (node (lf 3288703017) (lf 138003542139035) (lf 9371864807339775852568) (lf 141297579819034)) (node (lf 16711622825) (lf 1892547) (lf 9371909852132142661672) (lf 11141218342))) (node (node (node (lf 14295670941) (lf 97865930997810) (lf 14295670941) (lf 14295670941)) (lf 8486466154191170060422) (lf 69277219209270) (lf 8043744296414825070664)) (node (node (lf 29689901285415) (lf 9076843004048964386842) (lf 29689901285415) (lf 29689901285415)) (lf 1089990970954113218) (lf 3391797) (lf 2105366)) (node (lf 133603213615283) (lf 8389369933) (lf 9150404802561591132190) (lf 1157536166049300518)) (node (lf 4094124085) (lf 66528037642281) (lf 7600869301964008489006) (lf 1343510))) (node (node (node (lf 50031738740763) (lf 9076545759876487626766) (lf 50031738740763) (lf 50031738740763)) (lf 120410416455883) (lf 136905775325369) (lf 8855401037858544992332)) (node (node (lf 1384489) (lf 1126010968523882570) (lf 1384489) (lf 1384489)) (lf 65426780905495) (lf 3506553) (lf 141303619879028)) (node (lf 134702591025317) (lf 6375989279) (lf 7379481348182792060968) (lf 1157536168196784198)) (node (lf 8523341871) (lf 68177238007884) (lf 8043744282121173909550) (lf 14094205010))))) (node (node (node (node (node (lf 11208351879) (lf 97867675353126) (lf 11208351879) (lf 11208351879)) (lf 17114325179) (lf 8523751471) (lf 9298239972726016966702)) (node (node (lf 102265185861787) (lf 801718806245687310) (lf 102265185861787) (lf 102265185861787)) (lf 7315497035) (lf 68727731871803) (lf 9372026965513663807564)) (node (node (lf 128105521160357) (lf 8560235097389424853030) (lf 128105521160357) (lf 128105521160357)) (lf 135804653068499) (lf 1144026468625399884) (lf 1157522970298957838)) (node (lf 1499191) (lf 14967038159) (lf 9150368779262130241576) (lf 1157560357452955718))) (node (node (node (lf 43433863553039) (lf 137450899849266) (lf 43433863553039) (lf 43433863553039)) (lf 1515697) (lf 16577880275) (lf 8855364996966898057270)) (node (node (lf 52228882915343) (lf 909824986230177814) (lf 52228882915343) (lf 52228882915343)) (lf 999913480378728646) (lf 1153060609606779068) (lf 9372062995410194464846)) (node (node (lf 103915460010125) (lf 9076897071433748742214) (lf 103915460010125) (lf 103915460010125)) (lf 16711884953) (lf 9371765723749927010320) (lf 141302814277654)) (node (lf 8120639541) (lf 1810593) (lf 9298077839840896450600) (lf 1157562558757945448))) (node (node (node (lf 10035389090458612408334) (lf 135249326424086) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 5772001351) (lf 9298276040563618513076) (lf 9298122885732774887482)) (node (node (lf 99517413531813) (lf 801730903960600602) (lf 99517413531813) (lf 99517413531813)) (lf 50033618231379) (lf 3449251) (lf 9298239996915272777818)) (node (lf 11879702697) (lf 138003676356763) (lf 9372080980121890029592) (lf 141300533067846)) (node (lf 103916399648923) (lf 16443547813) (lf 9372062974519473537064) (lf 15570403432))) (node (node (node (lf 30238650343447) (lf 693632409685639182) (lf 30238650343447) (lf 30238650343447)) (lf 128107668906183) (lf 9372063017957968232630) (lf 8855419050058031251528)) (node (node (lf 96218610196615) (lf 891803996690890790) (lf 96218610196615) (lf 96218610196615)) (lf 12544308438262711230546) (lf 3522881) (lf 17248632906)) (node (lf 133053390700723) (lf 14832853149) (lf 8855364983772758523934) (lf 1157560355305472038)) (node (lf 12685107381) (lf 61579698176040) (lf 8855337970971087274030) (lf 14093533206)))) (node (node (node (node (lf 95118293082253) (lf 127554489745446) (lf 95118293082253) (lf 95118293082253)) (lf 12819226783) (lf 8456355886) (lf 8855355988668131672116)) (node (node (lf 119859250970779) (lf 747682203089190934) (lf 119859250970779) (lf 119859250970779)) (lf 120960239378572) (lf 69277487677498) (lf 8043744299713359953998)) (node (node (lf 1044936280432255140) (lf 7453376416366379712562) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 1108007568621101266) (lf 1144034165206794330) (lf 1157552657113350158)) (node (lf 65424633159703) (lf 14966972575) (lf 7600878305864728363048) (lf 141300801044554))) (node (node (node (lf 96216999387271) (lf 137452242026566) (lf 96216999387271) (lf 96216999387271)) (lf 9445588753034933305504) (lf 16309182643) (lf 9150548930943806783542)) (node (node (lf 999887088878043278) (lf 909835981346619414) (lf 999887088878043278) (lf 999887088878043278)) (lf 5436465229) (lf 8523800639) (lf 9372026969911710318676)) (node (lf 11879702695) (lf 67626072694811) (lf 9150512881256066826256) (lf 141304022384662)) (node (lf 12416639145) (lf 2105553) (lf 9150512894450206359592) (lf 1157560360539963508))) (node (node (node (lf 114908697059469) (lf 891803995080278054) (lf 114908697059469) (lf 114908697059469)) (lf 127008023060679) (lf 2023543) (lf 8855355999663247949896)) (node (node (lf 98967590600869) (lf 8560036932408750424090) (lf 98967590600869) (lf 98967590600869)) (lf 120410953392339) (lf 3440913) (lf 9372063014101892137072)) (node (lf 1466419) (lf 138003407790235) (lf 9371864809538799108124) (lf 17248321644)) (node (lf 12819325083) (lf 15638257831) (lf 7896134299634698403884) (lf 16778363002))) (node (node (node (lf 47282624118807) (lf 6125012664882062114830) (lf 47282624118807) (lf 47282624118807)) (lf 127557846040777) (lf 2039929) (lf 9372081006510169096264)) (node (node (lf 100617059360903) (lf 909824992270172210) (lf 100617059360903) (lf 100617059360903)) (lf 16443449557) (lf 3490145) (lf 16375881844)) (node (lf 1387172460931514421) (lf 16980353229) (lf 8043744273325080887326) (lf 1157536166854606898)) (node (lf 12685058205) (lf 9150634525732254580904) (lf 9371864819434403758126) (lf 11007115290)))) (node (node (node (node (lf 94568470151309) (lf 137450094542886) (lf 94568470151309) (lf 94568470151309)) (lf 96718788214909369626001440) (lf 111225898279994892218925104) (lf 9371927873127721943092)) (node (node (lf 10537361549) (lf 108862657576982) (lf 10537361549) (lf 10537361549)) (lf 43435743043599) (lf 1144052860663513274) (lf 9371909873022863589454)) (node (node (lf 1523884) (lf 8560199075189475590194) (lf 1523884) (lf 1523884)) (lf 8120901657) (lf 6198817656675055681552) (lf 1157562552718147598)) (node (lf 135802505322675) (lf 1827037) (lf 7379535391378320605224) (lf 1157552661676752978))) (node (node (node (lf 96217938911367) (lf 78074720993294) (lf 96217938911367) (lf 96217938911367)) (lf 630857) (lf 68727597867061) (lf 9372026953419035902006)) (node (node (lf 270367) (lf 1098989367538040854) (lf 270367) (lf 270367)) (lf 5436448785) (lf 2105473) (lf 9371927891819419615318)) (node (lf 12819226767) (lf 121510733439131) (lf 9372080975723843518480) (lf 945844442769276954)) (node (lf 12416622745) (lf 1990885) (lf 8855401018067335692328) (lf 1146902))) (node (node (node (lf 12147990681) (lf 891810592150044722) (lf 12147990681) (lf 12147990681)) (lf 127007486173319) (lf 69826975031351) (lf 9150512912042392404040)) (node (node (lf 125356406571173) (lf 7453376403172240179226) (lf 125356406571173) (lf 125356406571173)) (lf 981902380739748034) (lf 3391773) (lf 1319052)) (node (lf 3892740147) (lf 9224371956933029609626) (lf 8855220868584682405918) (lf 141304022728826)) (node (lf 138001260109979) (lf 1108013067185733798) (lf 9372026947921477763116) (lf 108861181181966))) (node (node (node (lf 118759605141657) (lf 909817294212382734) (lf 118759605141657) (lf 118759605141657)) (lf 5235114059) (lf 113643749955257345633878072) (lf 9298086866831360507980)) (node (node (lf 1035923583082487942) (lf 108862657888326) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 65426781003847) (lf 3408249) (lf 141300801306698)) (node (lf 134702322573477) (lf 6376087583) (lf 9372026940224896368670) (lf 1157559256599134258)) (node (lf 16980091037) (lf 68727060930605) (lf 9150512897748741242926) (lf 11946721330)))) (node (node (node (node (lf 918828892453732493) (lf 127555295051826) (lf 918828892453732493) (lf 918828892453732493)) (lf 2105535) (lf 16846332147) (lf 9150485880549023481910)) (node (node (lf 8117414157133615939724) (lf 134151425392662) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 114912858300559) (lf 2072701) (lf 9150666037728258162766)) (node (node (lf 11879686285) (lf 7748542346939895201862) (lf 11879686285) (lf 11879686285)) (lf 14564384921) (lf 8855220860888101011472) (lf 141300532297750)) (node (lf 9076653869361651925158) (lf 1826977) (lf 7600959370658021179432) (lf 1157562557281550418))) (node (node (node (lf 927828394321764486) (lf 108861046964246) (lf 927828394321764486) (lf 927828394321764486)) (lf 1630279) (lf 68177573347380) (lf 7896134307331279798330)) (node (node (lf 1319071) (lf 1099005860212703254) (lf 1319071) (lf 1319071)) (lf 14027448465) (lf 2105597) (lf 9298276023513268551766)) (node (lf 3288702993) (lf 122610245066955) (lf 8043744270026546003992) (lf 1157559254988521498)) (node (lf 16711622809) (lf 1990851) (lf 8855419032465845207080) (lf 11946524722))) (node (node (node (lf 12080873624) (lf 1107983374264221746) (lf 12080873624) (lf 12080873624)) (lf 8486466157489704943750) (lf 135805995245751) (lf 8855401035659521736776)) (node (node (lf 3087335463) (lf 9224416956638909235226) (lf 3087335463) (lf 3087335463)) (lf 1744981) (lf 3424565) (lf 1343649)) (node (lf 133603213631667) (lf 8389369885) (lf 7600959365160463040542) (lf 1157540564095877158)) (node (lf 8389107765) (lf 62129453998121) (lf 7600878309163263246382) (lf 11140382742))) (node (node (node (lf 49481915809819) (lf 9224119712466432475150) (lf 49481915809819) (lf 49481915809819)) (lf 113263389532354) (lf 9445854496202495295672) (lf 9298122895628379537484)) (node (node (lf 101716168335525) (lf 7748524314949199642662) (lf 101716168335525) (lf 101716168335525)) (lf 119311441748167) (lf 3391869) (lf 141303754096758)) (node (lf 16443187381) (lf 14967070935) (lf 7600842277067709333544) (lf 1157540566243360838)) (node (lf 8523341855) (lf 68177238007852) (lf 8855401021365870575662) (lf 1343596))))) (node (node (node (node (node (lf 13355835527) (lf 108862791794726) (lf 13355835527) (lf 13355835527)) (lf 12819292335) (lf 7583948847) (lf 9298276001523035996206)) (node (node (lf 119857371906203) (lf 9002902898769591320590) (lf 119857371906203) (lf 119857371906203)) (lf 114912724082829) (lf 69827243499579) (lf 9298276018015710412876)) (node (node (lf 828759099802173604) (lf 945847188461338662) (lf 828759099802173604) (lf 828759099802173604)) (lf 135804116164807) (lf 963883583041880142) (lf 1157533965415399438)) (node (lf 30239992635415) (lf 17114587351) (lf 9297942731852075089960) (lf 1157562556476244038))) (node (node (node (lf 43433863667727) (lf 111063962566726) (lf 43433863667727) (lf 43433863667727)) (lf 2105529) (lf 16577880243) (lf 9150512902146787754038)) (node (node (lf 34636696838159) (lf 1044932977064558614) (lf 34636696838159) (lf 34636696838159)) (lf 8191291231262545068174) (lf 1153060609204125884) (lf 9372081009808703979598)) (node (node (lf 846773498580074636) (lf 9224471024023693590598) (lf 846773498580074636) (lf 846773498580074636)) (lf 1794139) (lf 9150485859658302554128) (lf 17247862806)) (node (lf 8120639529) (lf 1777873) (lf 9371864816135868874792) (lf 141303619682412))) (node (node (node (lf 10035389090458612408334) (lf 137448349712406) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 118211393167559) (lf 9298276040563618382004) (lf 9371909862027747311674)) (node (node (lf 125905692598437) (lf 891802896508174362) (lf 125905692598437) (lf 125905692598437)) (lf 5772050515) (lf 3514795) (lf 9372026973210245202010)) (node (lf 11879702673) (lf 138003407855819) (lf 7896026204447548293148) (lf 141300801503306)) (node (lf 16845873339) (lf 134155989721252) (lf 9371765739143089799212) (lf 1146988))) (node (node (node (lf 47830836387863) (lf 90169483116558) (lf 47830836387863) (lf 47830836387863)) (lf 1044953874766045382) (lf 9150697582724241866934) (lf 9298239987019668127816)) (node (node (lf 127005338443943) (lf 909818395200405542) (lf 127005338443943) (lf 127005338443943)) (lf 14564368595) (lf 3391829) (lf 17248698450)) (node (lf 1482805) (lf 14832804045) (lf 9150512888952648220702) (lf 1125991177113255974)) (node (lf 12685107373) (lf 128108474212521) (lf 9150485876150976970798) (lf 15570108438)))) (node (node (node (node (lf 112710479126669) (lf 11140956198) (lf 112710479126669) (lf 112710479126669)) (lf 17114325167) (lf 7584194665) (lf 9371864822732938641460)) (node (node (lf 1286173) (lf 801725399422943254) (lf 1286173) (lf 1286173)) (lf 1695823) (lf 140204578660539) (lf 8855401038958056620110)) (node (node (lf 12550791341) (lf 891810590002561074) (lf 12550791341) (lf 12550791341)) (lf 1108007568621101254) (lf 1135039060579942512) (lf 141296774512654)) (node (lf 101717107957927) (lf 17114587295) (lf 7896026211044618059816) (lf 1157559258209747018))) (node (node (node (lf 113809185431687) (lf 135253487173706) (lf 113809185431687) (lf 113809185431687)) (lf 1630403) (lf 9224480056519836713138) (lf 9298122883533751631926)) (node (node (lf 999903581619609754) (lf 1126008766681628694) (lf 999903581619609754) (lf 999903581619609754)) (lf 7583965263) (lf 140204578889919) (lf 8855419057754612645974)) (node (lf 11879702671) (lf 67626072629275) (lf 9371873810140984098832) (lf 1157516374034399258)) (node (lf 12416639129) (lf 1712289) (lf 9298086847040151207976) (lf 1157562559563251828))) (node (node (node (lf 7674638256168252850316) (lf 945847190608822310) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 118210990497927) (lf 69827109511255) (lf 9371864833728054919240)) (node (node (lf 1026919682631073957) (lf 9076545766473557393434) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 133605361361107) (lf 3408153) (lf 9372081028500401651824)) (node (lf 32439284441139) (lf 9224371956933029675210) (lf 9298239962830412316700) (lf 141303620075636)) (node (lf 16845889723) (lf 16577781959) (lf 8855392013067104190508) (lf 11007016974))) (node (node (node (lf 1253401) (lf 6567734522651896659982) (lf 1253401) (lf 1253401)) (lf 1663051) (lf 66528440393833) (lf 7822347340931912024140)) (node (node (lf 127005875364007) (lf 1107983375874834482) (lf 127005875364007) (lf 127005875364007)) (lf 1098999269854716114) (lf 3539297) (lf 17248993398)) (node (lf 12416622771) (lf 14832738461) (lf 9371909846634584522782) (lf 1157540564901183538)) (node (lf 16980091061) (lf 9150666052579047833768) (lf 7896134300734210031662) (lf 91269800181786)))) (node (node (node (node (lf 112160656195725) (lf 108863597101106) (lf 112160656195725) (lf 112160656195725)) (lf 1564861) (lf 140753663492304) (lf 9372026952319524274228)) (node (node (lf 12684861595) (lf 111061680865302) (lf 12684861595) (lf 12684861595)) (lf 5302214671) (lf 1144052860663316666) (lf 8855419053356566134862)) (node (node (lf 1523886) (lf 9002920932959310135346) (lf 1523886) (lf 1523886)) (lf 14564384981) (lf 7379409277394614468624) (lf 141297579147286)) (node (lf 135801968418983) (lf 1827033) (lf 7600896320263237877800) (lf 141301337915474))) (node (node (node (lf 113810124955783) (lf 891790800940744718) (lf 113810124955783) (lf 113810124955783)) (lf 696393) (lf 66528305913909) (lf 9372062982216054931510)) (node (node (lf 270365) (lf 1107996566926999574) (lf 270365) (lf 270365)) (lf 7583965201) (lf 1056893) (lf 9150666042126304673878)) (node (lf 855780697969049742) (lf 138003542139083) (lf 9371702677753190219800) (lf 1157540563290570778)) (node (lf 16711622837) (lf 1876163) (lf 9150548923247225389096) (lf 10335911962))) (node (node (node (lf 14295474329) (lf 909824990659559474) (lf 14295474329) (lf 14295474329)) (lf 8486466157489772093634) (lf 69277286588502) (lf 9298086864632337252424)) (node (node (lf 1368103) (lf 7748524308352129875994) (lf 1368103) (lf 1368103)) (lf 1089988771796639938) (lf 3440925) (lf 2105484)) (node (lf 3892756531) (lf 6241869901) (lf 9371729702649489375262) (lf 1157522971909570598)) (node (lf 16845856923) (lf 1908841) (lf 9298276000423524368428) (lf 111060204470286))) (node (node (node (lf 1269787) (lf 1107975677817045006) (lf 1269787) (lf 1269787)) (lf 6040420427) (lf 136905775554793) (lf 8855392030659290234956)) (node (node (lf 1035927981128999046) (lf 1107994370991112262) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 47834326425623) (lf 3424633) (lf 141302814572648)) (node (lf 16443154611) (lf 6376054815) (lf 9298275992726942973982) (lf 1157560356110778418)) (node (lf 8523341883) (lf 62129722466349) (lf 9298086850338686091310) (lf 13288898630)))) (node (node (node (node (lf 1171471) (lf 11946262578) (lf 1171471) (lf 1171471)) (lf 1548473) (lf 16443662547) (lf 7896125297933001785398)) (node (node (lf 1302559) (lf 135250937036822) (lf 1302559) (lf 1302559)) (lf 122609439695047) (lf 68727732084845) (lf 9298239990318203011150)) (node (node (lf 12684992677) (lf 9002920943954426413126) (lf 12684992677) (lf 12684992677)) (lf 14564368585) (lf 9371729694952907980816) (lf 141300800765974)) (node (lf 1107989974287311026) (lf 1810649) (lf 7896107275837910876200) (lf 141302814310504))) (node (node (node (lf 927837190414786694) (lf 111060070252566) (lf 927837190414786694) (lf 927837190414786694)) (lf 47834058006599) (lf 134706483601589) (lf 9150512904345811009594)) (node (node (lf 1319069) (lf 1126027458379579414) (lf 1319069) (lf 1319069)) (lf 14027432137) (lf 2105593) (lf 9372062999808240975958)) (node (lf 7583703081) (lf 122610245066907) (lf 9371909843336049639448) (lf 1157560354500165658)) (node (lf 1531963) (lf 133056343867586) (lf 9371927866530652176424) (lf 13288702022))) (node (node (node (lf 14228357272) (lf 909835985775837254) (lf 14228357272) (lf 14228357272)) (lf 1646665) (lf 135805189939383) (lf 9150548940839411433544)) (node (node (lf 3624206375) (lf 1107970178648211482) (lf 3624206375) (lf 3624206375)) (lf 64327403610195) (lf 3408193) (lf 17248436274)) (node (lf 102266796671155) (lf 14832853205) (lf 9150485867354883948574) (lf 1157552658723962918)) (node (lf 4094009373) (lf 66527500509225) (lf 7896026214343152943150) (lf 11945787414))) (node (node (node (lf 102815008792731) (lf 7305712371992677990414) (lf 102815008792731) (lf 102815008792731)) (lf 119860459299010) (lf 2056315) (lf 8855419052257054507084)) (node (node (lf 128104447402149) (lf 9224263840848648126502) (lf 128104447402149) (lf 128104447402149)) (lf 135804250415315) (lf 3416479) (lf 141296773808142)) (node (lf 12685058213) (lf 14967070927) (lf 7895990182247599030312) (lf 1157552660871446598)) (node (lf 12819325111) (lf 61579966644268) (lf 9150548926545760272430) (lf 16375906420))))))
set_option maxRecDepth 524288 in
private def p19914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c05380b30ac1007600e84bf09761a24260868507b2193c1eb89c893430eb41d48229044e268237dc0090215166e1e2859a8def0eb4115822900a5007625f84bb0d1212f434584c10d0a1bec30789e90dee031400e85cb0a9a0fd43d3805b086619e237bc6f7097612fc34484bd0d1613041f8825f13c627c6219823a93df12f425d818913d61ec24f6c4bd09761dcc3ab849f0ef227ae24a81d702a1278e37b84c1078612fc1f584bb13d21bec30789e302e61dd24f4c4bb0df60604307401d89761bec30784bd0d16130434283ad045608a406285cb00a600724f3c3c3098212fc1e680ff07d527864f087608df712fc25e81670dee0f0c26086fb088a0ee41f4825f02ce12f425f844713cb0b7411d49e3829a089c10e83cd07921d8c3d689e1833a277e0c485248df712fc25d8689097a1a2c21a86fa89470014028408f862a128a00ec08f02320fd400e86f887e30fc41d983ee93bb0f4c3d4818d0ec1112e37182610dd1111e22583b5088d18d61148621844e042a2e3c3f30dd5152626084bf097a0f0422183b907d1012602484cd098a134403945258976130431a84bd0c720eb41d186eb07ea0fcc2e38621051a004400985250a9202ec0a0835d03c6277426584c309aa024a4eec0110a4a02ec15b804893b70cbc3c444a383c60d7423a84a309ea276627f84fc93af25641f544e788660c441ac847505cb0b9427384f49287107c4a149d5830211124e9c35d01252746111821d02a207624e2c4291389273e21581d502c927361da816493970a4c3c3493d878a108449e49c9875a0ea413649c788c61ea24e2c4bd0976124c1a581509387061c07049c182920314083425d845e09724dfc2bf04d126f6275809293770e6c15549b9843a0e6c05849b7884e066a4dac3c301a526ce08780149363137c10a49af881e102a4d6c0e5026d25f6232897d08c60ef42128003049e0c2a4d5c22f0496000a4d4c97d08c1119623283b908d113be21381628993132427749a781c6066a275c39309aa13fc27549a5817e0dbc009809c89cf13fc27344ed898e13b41c949a38496002a4d0c10b001209aa4c3c009130d267e0048268933b04c408b499b83fe045a4ccc36705dd1d4e3a987550459265e060897f075208b24cac09302da135c27c84dc9327108c1df4991883a0efa4c7c0c5131b07ac0c1436d86da129a4c5c009000526260bc80fd01a5260e02e898300c5261e1e980f8930b05cc0b14983864625fa4c0c42b077d25fe0608074815702f410180aa92fb0eec1e883cf12f7002c00144f384620a02278c1d3022d095e117825689c7085427884f309c525e6090801492ef109c1df459b830203522ccc4c1097a12ec35384050d3d013e1d6822b045200440274595898212fc2cd859507b216624a3c425128d259e26084bf12cd25d614a827892e70bdc395497184be09024b7c2f90e3925b626084bf07ba0f7c318496787ba0f7c35b495385ea09120a8c4bd0976054424b8493083a108c214842b12a61dd43bb876f05c6259c1634953837e254a4b5c12101a91bce0c6871a8baf055c3bb4151897a12ec19386f302a2175c1da849503a625ac1e287428baf175c0a883a307361bcc1a88231064e0efc20e842b12d71dbc3ba896985c60b224b3c2f90e35259621586fd83a612522ebc4bd09760ee424a81d302a21bcc193876f0596035c1dc876f05e212fc25d8227043a066c38d846505f21dda0a8c6f3064e12f425d86fd077212540df85d70d461e644a683b3077212f425f844502ce05424a4c409080a1892351c3b9076612fc25e82cb05920bc416e844302ae12fc25d8185031211943d64607886a05522ebc1bf12c206fc1d1839b06a208c419380d7098212fc25e84bb02aa258c4b286cb0da2101420186070d46043c13d85d70d0e0fdc4a44965886e0b224b1c439059125860ab894d830e1c8237ec6fd084612444a64637898212fc25d86370c62100c313494d929a257e08b895d8252038237ec4bd097612540df86fc92b704ac07046fd829a035c25f84bb044e08740cd846312a51bce06b84bd097610a41a38495037e074c37989470dfa254e0ab894d831225424a5c2930f09251e25f84bb044e08740cd84628de712f425d8429092a0d1c0e986f30dfb1dcc3b6832712711bce1a380d7064e252c4a689470dfa061c37946fd8dfa059c1a38327129625341d980d301f6037a37ec429068e12f425d849503a60c9c4a583a301ae25344a382230456027437e83a90456089c03a805e8dfb0c9c4a580d7129a251c16683a3044608ac04e81bf12ae254c37e895912b51bf61e786fd031205424adc0d7097e12ec113821d07aa066c23249598766130425f83ad07520f2c13483f092af0ea44aac22b044e01d402e495381f60314089812901b925460c3872a928f08cc1d683a30516251a4a7c18902ad253649c874692971e3411980d704ee0a0c4a4c74d0df2251e114821d024200640898137128b00b40014943897e12f4175844292831154304493f88a61a9249ec4bf097a05d4222493b852609e249cc28504ed24de0038002926b12fc25d830708c1181626084bd07ee0fe4302493382ee11122edc4bf097a176c2fa84350bed1a6e34d84050d2d24c61858460925f0a4c122492d897e12f425d846508c205641d9844492570eb41d4824704cd) (ReplayFast.packedGroup 6 0xdee26084bb075a08ac11482530d42014429980230db1015625d84c10736087411580b30aea023c2a0851100aa0ddc03386bb04fa12ec260851104a60dd413f4377897612fc26086cd011e15040d48315017212f4367872900e210cc21a84cf0d5a185c261805b09aa024c2a84375897613041cd821d045602cc2ba84bd0d9e12fc36683a906160b341a486ad08661cf438880a10e51029625d84c10736087411580b30aea12f436784bf0d9a0eb41d4837506f60ddc36386a10d76094c18582a7059a0d2413d86ad00aa10cc39e80a50e2113ae2888002812313ac048453989aa024a280c77f05261e2a159c0050005024e0f18092855b130425d82b3055a1a821fbc7630e52089c10e81a10f5a06342924059898212ec1fb83d900b10fde26084bb07ee19a226cc50109b114de26084bd097615e41f985748a5307040ab4505892a1eaa27fc7270ee6089c10e819f0f5213760c5852489af0f1422241dd803a077426e844b07520eb413484d70dd5137e3c0879705ea1ea226ec3a9075a09a426084bf097a0f041f883e909460ee44ea44d7898212f425d866d07e619a20eec22f09ad011626084bd097601140ee86ce89af015400144cb897e12f426540c58ee61ea4113821d13c101661ef85c280af0f140694055803a0eb41d48229044e016426e80c504da0154004810b0b8e069202ac059018a137400e8229044e015426b81810219015600080c500b2015402b84dd003a12fc25e83ad07520e6c1158229044e087422382eb09ae043408580eb01d20f1400283bf1376149418580b3083609f426f87a909ef0a143c844d7875a0ea413684bb034a135c1f9844b0f3e0fde1ed85a080af0eb41d4826d07ee13da02ac4bf097a015c02a844689ef0eb41d4826d0976112c29c43f7897e12ec1d48229044e0024085897f034a14dc2a183db0dd1031602c84dd003a12fc25d83ad07520e6c1158227043a0f0406283f704d2093c20d8421000e00240d080b312fe14940b684df0a86114c29f44df898212ec27b856f0d76019426f44f7898212fc25d845300d21b3426fc3f30e4d137625e84bb075a0ea41cd822b0452089c10e84dd000e002402880b312fe14d42bc854509be03144d1824f0d4e1b0401180670dfd137e25e84bb097e1b4426086cf075a0ea4136866d07b21ba226ec4bd09760eb41d48269018a136e225866c887f12fc25e84bb0da2114c36043f7897e12f4222805b088507761fb85d880b3016411381dd0302260a0eec01d087e005c0ee443f897a12ec26086cf075a08ac1148051005a00bc30584070d4d077625e84bb09821b3c1148223024e17641fb86f880b308a41138223043a01644cb805e80b301644ab41a383420582022c4c109760112047c229044e088c10e899680b30bac218801d097e12ec1d4839b0452089c10e8181088205dc02c843f03ba0024002830b1352067c292808f09460432047c3a9075a09a426084bf097612d41f881a507e6135c0d1844b0b42152c047853889af130425f83a9075a09a41f884bb089619aa0eec4c1097e0eb41d48229044e041c0ee89d704d907761138229020e130425f84bb07e206941f981dd0cd617141ee86e883bb089c1148107034a130425f83f1097612d40ee85a10a9614e40d3808f87b6023a0eec3d90e95069626084bf07e212ec36685c30cd20f7c374416d8eee25443b2404587e60fe42ea401d898212fc25d8505003a05b40d280450782000c4eb83ad075208a411381dd002e03144cf8106818b0f0426084bf097a15241f4805b0189128e26084bf075a0ea41148227020e09a41e683e883f3089c10e819e827f076408b404589ba130425d8685097a1a2c37583f50b96069409f800d0a520adc0a080bb012a135c0a6816d07ae12fc34484b5073608ac10e84a30cf20c44219816b08ea1cf430784f709f6015426284c70a7613342698071008a02840578560827f007425d84c10d0a12f434585050006069425f8689096a0eb411582290a9a005c05b835d03c6024c26a81dd0986169c26f813f00a200b401585ed0ac207e40d38214894705b41eb84bf09761a2425e868b096a015c02d853b0c1e0c540b541dd875a08ac11482270946041a0b5c43503ba05ac23a84db09fe13d226ec4bf09761a241d48227035225fc29d44d7897612f4345801d097e1a2411382230306183c21a874e8997108449941a5803a130425d8685097a1a2c1118229024e172c1fa86f882db007425f84bb0d121304342816d0b4e0f6c3a5416d803a029e11482270219007625d84bf0d1212f434584c10d0a029c2d383db003a172c06883f507861e7a00ec121003903161dc8444814f007425d84bf0d1212f434580a7086a10cc3078679018a016c00d40a7803a12fc25d8689097a1a2c053852902da153400d835d03c6031430781a5016e26520b6c01d097612f434584c10d0a00342e583f50b361e9a053c4bb097a1a2c2608685014e03142e583f503021e9a053c4c109761a1415b81410176007425f8689097a1a2c25a860f03ba0694053853b02da136c26e84c3098a132c26f84d7008a085432789d30a99193e00f84bf097a12ec115809500ae26e4223856101461cf2053c4bf09761a2418a81a5097a1a2c0ee84c10d0a0adc0a080bb096a0e6c115821d02da136c26184cb099e137c0228071042a)) (q (ReplayFast.packedGroup 6 0x24c2d345ad8d4a17d42d5c4050d39131626084bb098a17ba2d3c4c10dfe061c2d0c0e1129214922cec5450e291656049830b08c9164e311859188a21a422c5c4c1097e1adc228862a8b0f25bc3be451d80b2147420285788b070bd417d87208af313042bc44f58bba252c3c8416d89ea1c640b6818b0ead160602c84c1097e121424185950c920f7c31d4485898212fc25e84848acb130425e80d9080a170424085bc89bb159402c848109561374268457f92e61e6a29ac39b07520c3c26087870f4a1ec439682fb0a6a15e62da89670cb915d61cd83a9061e1c5438687130e0e1bfc25582fb0a7d15962b28059095613763cd872b05ee1e1202cc4bf0976003402c84dd07ba19aa2b2c53f0956084a2b0c51d0aab03842a9c71905ee1d7228ec4c1097e14722a8c3db07ba179a2a6c4bd097616242c384810b01152e301858307be17922a4c3bb07720d2416d4545843a089c0ce87030e261c142a1c4ab13bd150626787a28a7f12fc25d800d0d7e0f6c2dd453b8f621e1c26083a907360c3c39682fb031618aa29cc6070d4514d620787aa8a6706140ab451d8bfe15fc1ed85fc8a270ee40b2451185e2091227ec2f5059513ae26084bf09d625b430d83db0c3913e60c480e089eb05b40c486f289d7130425f85910b260f642c544e78c56163c1ed862c89c71e443bd84bb07520e6c38f830f05f61802270c5ab0b5a0f642ce44dd897e12ec02c85c489b712ac20644d58f0e0ea41cd830f0e5a0bec0c58622817712fc25d80ba89a7130425f85f50be60f642f144d1897a16e44b38660899f1c943b884cd89561372263c39b07520c3c26084bb0f621e1c4e5872d05f6131634a84050d1d02ee05d84c508a2113c2ef44c5897612fc05d852508a61802052c227043a0674052852489870f642db44878d66120c35a44858d9617041ef866688eb0eb41d4826688e71d843d481890ee510fe2438485008d10561dc8227043a101e0d0816487230a4c3c0437b880614740118554862b1024203800c856f130425d85690aca10142a942ad87b21a620d4c01d098212f433884030b920fd433a41418bc61964202865280e308ac03840bb8bc225042ff4073857e0d841d84069884e0b6a023c4bb097a08ac11383a900ea151402384f909a20eb411482ad00a614d425f86d1062a06a405d8072808f12ec25e83ad045208ac15680530a6a003415b8141017601a400f84cd008d0ab625e84bb0a26000c03484bd0976130425f822b075a0ea41cd8229044e001c002826900ea19b42a2844b07e2041c1e1812107d203541e48173061e0ab21bbc42309290dd60998116811f0f3c047435d8e221c34237871286b710b41df42e5884a0b92047c425126901a625e84bb00d2144c0014069897a12ec11583ad073608a410e80510a6a01a400480b30af21b6401081370c1501a604783ad045201a426084bf073608741f882ab135a12f425d86a7001a101c305408f897612f426d806986b612f425d86a7097a12ec00684bf07520e6c114821d080e182c09b808f01da00242a2863912fa01a21adc3ad0736092c15542e5897e12ec1e48460855b12f425d8227043a0ab2034c30f00d10ad639282f70f290ab60cf80690c710a9e20d83c107920efa138c3ad07360aa2135c3ad07460a2a034c4bd097610fc03486c084270b2c3cd41dd88360efa034c0690e5506961e983cb0ebe05ae2078760827b12f425d841d092902e61ed81a709c61052052c75f0f4606243b840a387520e6c186830b079e0962049c227043a066c1e8819e801b003436b4071806e26e2033c4bf09760f440cb842708c5015609080d08093107c221400d801a12ec26084ea808b0484089400f845208744d6400d897612fc26086cd011e15040d48315097a1b3c111800f0426078c0f085510baa02544d2800d003a14cc15a8048801f12ec25f84c10d9a023c2a081a9062a12f4367804507220d741ad8551003a004c00785d50a6604f4024c0b90091011625d84bf09821b34047854103520c5425a8045000e001405183d700ce11cc23a844d086201541bb4067897612fc26086cd011e15040d48315017212f436784b507520e6c1158227043a13d427d84c3098e1354269809300e2154404a80af0aea019c03286bb0a4a0c2c0cd82c3029a139c0b586ad00b6185a051c3ad075208a4113810b04d6069202ac4c109760ea41cd8227043a0c3c0d086bb00d21492022c4bb097e1304366808f0a820c5405c84b5075a0ea41d1839b045608740598575014a015405180670d760dec153830b0d42077417282cd0d8e0a2c00e8271055a1e3438489bd008a008c2a8800d0a650b9604784bd0976130436784bf0d9a1ab402f8433012a1cf4050871083bb0eb41d1828b03b9028e25d84bf09821b34047854103520c5405c84bd0d9e12d41d1839b0e3e01c41bb84cf0862130c26a84fd012612842a8847f012a0d5438b832f0d8d015625d84c10736087411580b30aea12fc366808f0a8206a418a80b9097a1b3c25a805505ca1aec03386ff00e2133c26884c3098a14e42708551012a004c00787170baa14cc051813d04290b9625d84c10736087411580b30aea12fc366808f0a8206a418a84b507520dec185830f058611341ba843105d611c417286ac86eb0e6c25d84c1043a08ac059857506f60eb41ba89bb09e5) (ReplayFast.packedGroup 6 0x24ec3ad40b982da055a034c34709fa1d72032c0b90b6a01941e4806903a2117c2b2878688bf02e403481d10a26061408b812909ea02e42da806500d207442898185022e04a41e4845f01c21d7a280c3270595117e0e8851308be155203cc5af07ba195a034c0b90b6a01941e483b9076612fc25e80790c6a11d428087870eb21dfc1568069064e15940df853d059a110c225456588ea18d43bf851d0b0114f619383b9037e24b4225c7830ac21e02034c3c90efe11d41dd806909e6117c29e8549097e112a156c0590e621e1c25f83ad07460e6c1aa82a50ef60cbc2de8403055a1942280c6f1017216d403c806507920ee41d984bf097a1404193856d05e2117c1668513088606fc2b2857f84c2090a2b6c3c9097e12ec23281850aaa1d7c4ae832707920ee408b81bf125a15963d0879f0ac3127c2454555879211d431a85550ac20ee449687630ec2103c24f84848ac311d431a85c28aab12ec25f8465030a038418a854d84c20902280c06500f20eec03482f10b8a14022a4c039000514f602c856509d5140603c8065077601a417883c908ea18d4122850100b2100c2de8481090901e603283c907460e6c1a980790f0e1dfc3be8731065a18d423a85bd0a3b103c3c0407987360e8c1a98065079218d403c87690f3a147417b872c8a3b0f243d2847507520e6c1858059097e12ec2328579030a134620280e080f30ea41cd830b00f1132e2078696889715342a8854a882b016427584050aca16f43ae832d0e5d01e61e48475077618d425f84bb08ca061420a827f00f2045c1fb81290aa901e625d84bf08ca06141e483b902b224b4225855312ba08741cd822b015e088c08980e1134a12fc25d807909a2101402380590d92132c30a44d1898212fc25e86c50b7a184c36184cb886a1e8203cc07900b21ce4196879480f3130425e8405090212142b9854f00f21ce2225c4bb097e11940c283c9089604a4070875f0ec2103c2bc444b898212ec28e87390f2a0cb42fd86b5080a1aba20ac4150aa625741d6839b054a112c0a08501062a15820a0c4c10976050220ac3ad07360a9420a84870a02134402c8967090216ca243c4bd09761a4c34a84810d19105625e84bb0cc6196c240866087ef12f425d8487087e191c240864483c70cac346407189560cb417c86b480cb01940e8841480cb0ea41cd81e3061212ec1d1835300ca1e1c3c2877d0e6212ac196896f0d6901961cd83a303c60d4c032807109e600e42e5407183c617841cd83a306a60ea418483b3075a0a9403884cb07ed01c63c8879b05260ca42bf868c80cb078c08b81bf03a201943c387850efa1cc4255832d091901960f1811703a20e6c1d1835302260ea418485e10bc6019403884ab077212ec113821d034215fc0b080bb0a4a270406c85ba80e312ec2a4406589e608ac1d48227043a1cfc3cd832d0b9601c40d0857f0e5601d42b6862900ca14f22f1c3a907360c241d68227043a0a942e481a10afe02ec18a84c48b93130425d87910f360a4c19485c88bc30e6c1d183530f621e7417a85df0b8b171427945df8bbe272c3c945df8f62254c3ce41e387760ee41d1839b03c60b6c2ef841503a20d5426083d507760ee425f83a90452089c10e85cb0072068413e8161137e0fc40b9810687ef12ac02383f7093e1baa2efc3b902260f54113821d034205844e089588bb30fcc00e45cb8776000a2e2c28f048916d605c83ad073608a410e87150e061c1c2da83c9026e0aac386811703a21c042e583270b8a06fc1e4870d098212fc25d8465030a038406f848d062a101412085d587be1a722e5c3bb098212ec140870905260cbc2e4c69b0be117161788117037e130425f8327048a090c24683150806180c1ef80dc8b6b1c1c38a84bb075a0e6c114821d0e26078c2da870b05ea04dc15584ab098a0c543004487897a12ec24386408b6b1c540f1871307760ee4114821d05b60c9c09b8117095606fc24640b9817216d42ca45c181f603722dec4c1097e199436183df0b79165625f84bb07520e6c2ca45b587920ee41d984bf097a18d423a80930b0e16d42e0875f0eae17140df816b090a1d8424f8763088a171e0b381548a97130425f854a8b8b18d423a875f0b8705ac2c045c188ea18d41dc83b30b821dc43b9840f090a27b44a187748b8311d431a83b3030e1c94393840f090a127c4a187288b73103c39345b589d61d7c3b885a792be163e0df81568b0f1da43d284eb0ef2061c39640b98b4e13041d4839b044e08740ce81fb01720c240b6857f0a4a18ac2c384ab080a13d22c3c21d044e06743d887650eee1e6c0708525098212fc25e8129080a045c3198631037e14e624085388a931d7439784ab05ea0cb435a4547843a089c0ce816d0b6a1d9205cc0b902520874113819d055e05b429284ab09eb03843b442af82da04e20fdc21d044e06743c387850eb2150c3b541e387360ea4187413981c21d9205cc21d044e06741dd83b9075a0ea41cd82290446044c08b81d9061e05b42a482db054a020c04080410dee0484008810701720eb41cd82a50a4a130431b8949089e13d205cc525098212fc25e84b50c5e188c2ef862d0c5615642a3861f0b1e0abc0fd8139016a078c1f980b88b0715fc2c387848aff160c2bf45a7875a0e6c38182ab0b4d16de29984648b6b13042d045a78e0a))) (q (q (ReplayFast.packedGroup 6 0x1c740508556828301c403285630eb21d941e4858512e20502038c06900e2154c1e585890176160412689c50a961d7a2c4c44d044e08740d04581879602ec126854b0ada1e922bec349050115ee2ee84bf097617e422885f48aa701c42268227043a068422683a907360c3c05d407180ca130425f807107960fc412f85630eb216141204535875a0e8c28fc121051901c6226811700ca007c11585530ac60c54038853503ae26e439782b701421c62038c2490a3e01c22b1c12b00c9154e22683d48a2712f425d82af868e124a12ac45509d5039e26084bf0afa17d41ed85f28173003430483db0b1101a603483d304520f2c113810b00ca007c03483d3043a08a409b8117079e144c05c8069079e08741e982270a26067412a8065003e08a409b80e705e20f2c29a80bb055d15460b680e08a6b12fc25d831502561d7c3b287690956003435283db0b61144e12a8065003e01a41e9821d045204dc08b83cf07960e8c1cd85bf03a20d4c2798535025615ec14b878b0f261e44255853d0a2514d63af87650eba1d6c3b483290956144a12ac06907760954001452b830a038228fc227043a1d7c3b2805908aa12ac275876909e20672128c34d02a1039e03483cf07520e6c18680e700ca007c03483d3043a08a409b84c109760c542a840e780d2039c11483d307961882073c065003e01a41e9821d045204dc1e783a9073601c418684c480e3019400f83d3043a08a409b83cf079612ec113824904a206943af87a3025602ec300819d095616fc3d2406987520e6c03883d10612019400f83b9097a12ec11583a300d2125424981d706a226e42c180e68997147c011855681cf0eec1cd83ad00ca007c155827d07a20f3426580ef01ce043c2ca85190a7e0a64201858b0f09146614c877e8997019400f81130aa6013c2658563004214aa034c07107a2160c03440798b020164201807880d301c428c811701ce03bc03483a907360f4418483cd0a69175626084bf097a12ec31e868f0d2a1a4434985a907b6120c3d245938b261a5228cc07107a2160c03483a9073601c41e88309079a146407780e70a6b11d429a81a50a81165625f84bb0d2a1a4431185cd08a21ea228cc069044608740ec83a9073601c41e88309075a019400f82ab0776044c26285c304fa0a0402780830aa6132e01280270a3101a603883b900d216fc1d4839b00e20f4418483ad00ca007c15583cd09820e8c0e8835309e6170c29c8595021e17542f6857909be14f426545d58bca17343d5459587520e6c18484bd097613142fc85f70be212042bc453987360e8c1a983a90612130425d8129098a15e429e869a80e314e403885948a9712fc2a54141803e0874114813707360eb415584c1097e1d7c2c2814100b2138420285d489c3130425f84e08a73019400f821d045204dc1cd83ad055601c4113819d07520c2425f84bd0976045c0df85e303f617f42c38579053204ac05d85f90bea17dc3bb85390f35178e032801f043a08a409b811700e2075c2f189d10b0917f600f821d045204dc1cd83ad05560ea418481fb05321312273c4c1097e139a2cbc34d092501e62c084bf097a01e4241859707b618fa2bcc7870af21ec22c3c5870ec917ee4f787788b9b130425e868f0d260fd42e645ed8efe1e8c17a87948bc701c40eb89d10bb71d642f187648b0b0a643ac4553898212ec2f785518bfa100c300407187360ea4185806500e20e6c1d6801f05560e8c2df821d045204dc08b81d106a613cc2e183b9097e12ec232892d0aa205642a985f10bb614f43d745538aa604ac3ac45538256154a2bdc39b07460d4c26084bf0be617d42f8857d0a7a0f6c3d2455187360eb400f82ab0b8613122a5c54b0aa216141ec857a80e301c43c28065003e0eb41d1839b045208742df87b1055604dc08b81d106a613cc2e445e783a205922f2c4bd09760e8c1cd86950d26121c241835303a218f22c3c75905ea1d720d2c4bf034a161a2f1c9530eb917861ed879e80e30ea41cd830900ca007c114821d0b7e04dc08b81d100e11716255849f008d170e14b82990ef501c61cd83a306a6007c10e8229026e089c0d08071025602ea2dfc3b9097a12ec37e45bb893e1e0a2dac18d12a61c822d9c759031a1c722cfc521004215622bcc2f50f39130e3b4818d0e59069625f857912ce130a032c3b9097a12ec03283d3034a124c193859f0e0e16cc1a3893b0e1116ce0d284bb077212f42cf806507a21c4c1e9870709260c9c27e870a834b01941e883cd0b3e1c54386871309560694006459f80ca0eec15945878af2197c1ed859e80d3045c077816480cb0ee425e84bb00ca0f3c034849503a602e60eb81510eae06fc05c4555843a089c0ce816d0b0e13ac2a0406980ca16cc03485550e2916ce03283cf0aaa1c4a034c065095601a22d7c70d034b103c3874069879e089c10e81a1001a0f2c29281a5031a01a420787248adb12ac29280590ebe063439245658ac21ea22aac3bb126d14f629e89db0e6d14f619683290e65144e25f84bb001a1b241ed85be80e30e6c1d4830d09761da439787650e3201c43ae445f898212f400684810d3d01a61e789dd0e4d01961dc84bd0976019424a849303a6075c193815100d2117c1a3859489eb06fc299406989760ee425e849503ae05443ac8493064e1d94034845f8eb2) (ReplayFast.packedGroup 6 0x33c1a484ee849312fc01383b5004a12ec2738027049206fc4e68117030a2572220c4ab0919092612484ef064e009c1db83b501ae0ea41cd8227043a0c3c0d082d702c211d407884410a1615b43d1450b817215943d644ef804e0edc2674249804e0ed406b8227043a09241cd82ad08fe0e8c1a984f309bb0a3c225c58304890ab606b802509ba1434285802709ba143415684ef022a032c3a242ad89ba1dec3bf847f01ae08a411381bf03a21cc41978475055a042449e844a8a1b11fc20a44dd804e0ed425f84bb004a1374273c46108c60bc40c28245062a038226ec4dd01ae143226ec027076a035c26e84e68a1b0874113819d075a0e6c152816d0a8e12ac29244e7804e0ed41db83a308fe0e6c1aa83a9061e0b6c1cd83a9061e0e8c23f8355075a0a9426084bb0a7a160c24386b508061aba013c0d7004a009c273850b928e0f72284c1510a07075c1bbc4bd09760dda273c027004a12fc25d83a90736109c230830b04660efa26fc49f0f41029600680a5081e0312013c0270466035c01289c5077e10b431a84750aa906960d2811689bb089c10e8248882b1e143bf87870a3a0196255800c804f009c1d483ad04ce035c03280ce834b04a420a4065877a089c10e806904920e8c1cd8231069e12ec03287850f0e12ac29e850c80cb0e8c1cd8231069e0eb415283a90612177c29e85030a1208fc285402781ae019401381a5022d105606b8550804f01a41d4839b0612035c113821d0c6a06842c180270736035c31a83a9061211d42b684dd0f450e4604680350005019603280ce834b04a42a840cf81ae0874113819d07520e6c18484c102da160c2a88525080a18aa032c025077e12fc25d83a3073601a40e8842106a601943c2877f0f0e1cc43be8783095611bc19686c880cb0e6c1d1806903a20d4c1d4830901ae1054067828102260a3c094863508ea160c0d280650f45033e20a806903a200941df815b084206fc06b85df0a7a18d4067848b0e8e1d3c24f84df0722091220ac39b074601a40e88353004a0efc0ae80d7021e139c140828f0482091431a825f0bda15e420a854a89cf0e6c1d1835307520c241d682a50bbe172405d83150a71138625e84bb069a108c24940eb804a12fc25d83a9073603aa1eec025097e12ec1d4839b044e08740cd83dc899f0ea41cd83b50125130e0eb8496887310e435e446981660232226c4bd0976075c1288496880f089c10e83b5080d0fbe02d808a87bb0c2c23443bb804a130425f83ad075208a41138107056f09a41f740f18452089c064810881d7109c4984069897a12ec4b240658b6a0382013c7b10f4a130c2734025804e089c1e98025045203c2013c027004a03ac2e54027804e01a4032801f07760eb41cd8229043a0aac09b8117056e170c2c2857d13a10ade032801f043a0e6c1d682ab045611341ee80b3056d0f761e48065004a03ec1ee84ce856f019410e8027044e0f240ce801f045204dc26084bf097608ac1d6857b00a2008415b8451129109362ac80230a41009e01283bb004e03ac0014027804a08a4113802701e30f2c085402780ca007c10e8229026e044c1dd839b075a0aac01385c304fa013c078811703a20932013c0f1004a03ec013844d0792133e06e8764889b08a43108024804f03c4032801f043a08a409b802681e30c540328229004a089c07883dd0792042a1eec12b0ec903c610e8227089a068407840218ad2008429742b78ace008429640f180ca007c10e8229026e044c1dd839b075a0aac2df83a3022e074422680f106aa09f4027822b13720ea41878071097e12ec2cf85910d2903c603483bb07720ea41cd8093861e0b6a038c4bf097601c449f852480e3113c22a8626804f0e6c1d68065003e0aac113821d089a06842bd402580e2009407885ca804b01c41e68027004a0f443d18117056e075c3d28093099d0ade1e683d307360eb4032801f0556146411589b9056d009603883d307360eb4032801f05560f4401287850532138407340ef85f616e2013c07107a60e6c1d68065003e0aac1e883cd09c2009c3d187850532039a013c5bf00e20f4c03283cd004a14643d284ab004e04a4206402780ca0f4c1e6851907360eb400f82ab097608ac08b81d113721ce42a98568804b01c427083d307360f441d48059004a03bc2758455061e0692012c22b00ca007c1dd806900e20f4c1cd83ad0556039c2e1857d137209f426081130a96013c01280270a36145c1ee851489c30f4c1e6847480e3019400f8229043a04dc03842558ab6008c291424983a2101a0a0c55f0046149a073c4c109c2039c1ef83db0ca5039e26084bf0d3a0f7432a40b980b20ea41cd8227043a0c3c0d08255034901c60348065003e0eec26084bf097608ac089807102820f2c1e787650f4604ac2a5824901ce0a5c3c8827d0afa013c4dc837b017105060388065003e0eb41cd81410aae1d941e482ab0b0a039c3af4557828201c408b806900ca007c1dd84bd09760eb41cd89c50aae2744155857d0b8617e407385f70b020f243d885630f21160603285c300d227143d2878b0ac7120413c455780ca05040388117098212fc0e8855707920fc43c2825f053209022abc39b075a019400f82ab045626e423a854b0a320ade39c82b70aa70284392424d8456019400f89b9098212ec14c837b0e62)) (q (ReplayFast.packedGroup 6 0x118417884bd04560eb41cd821d00f201a41bb8493128e075c1a380af054a142c021c133000a010a03cc0250126057421284bf0976118417882b5128e07e403c85150e1901e61cd83ad02ba024c21282b5004a251c0fc82ab046612fc25d846105e2118c111821d0a1615f40ec8475022e038c03c84d301cd142e28e824483f3009411981f8856b024c03382b488bf074408b42b582ba024c25f84bb004a109423080270ebe0bc42bf415d8126009425f84bb07520e6c0ae82af884624c20aec3a907360c2c0ae839b075a0abc1558093097e12ec232845f0f4a0ad438682990a42146a22fc15d055e117c3ce872d0e2a0bdc28a445f812612fc25d839b075a0aac232818501d60ea422f8157037e045c071826700f1117e22f82990e09138e25f84bb0b6d131e0ab877888bf1dbc38d83dd85ee0912124c025097e12ec231818504910abe0498025097e12ec1d4839b02ba00141858461077a000a0aec093019f03ac1ee4093897a12ec049845f019e10a415740cf88be05740498231019e009c1d6839b0452089c111821d0ed2142c0ec8117022a04cc155827d0a6a1d4a22fc0930462117c1408327098e112e22582990e1613f438944d385321c52263c15d0a1a024c118845f05020c9c013858705961d7222fc15d07360eb4155828f0a1a009c2ed415d812608c40678027004a0eb41d4839b00d21ec43d2876902ba10b41df845f05561c5414c8475061e134a0aec027019e01a43b48093075a0e6c0ae82ab0e2a0a64263415d80d208c40128133022e05740fcc45f077d024e0678027097a12ec1d683a907360a9428b809303f2143428e85110852124c193852f061e14e2269c071098212fc07384e301c61314269844f0b5514463d885110a73089c10e8527833e01c20fcc093004e033c28b83ad07360a9425e84bb07520c24286851d098e149c0eb8497064e07e4038852f84f21e42293c0cf004e145c049850d0a3a149c3cd87910e7e14b619582788a4f033c1d6839b054a009c28b80930a1a147426384bb097a0e8c1a88497037e0ea41848071030a148417a852382ae1dba290c4c1097e1a44262868f01c6043c2d485cd0bc114661cd83a306a20ea41848227043a067c2c180710d1a1e6c3c8832b0e7d131e1d4839b0612130425f87b10f4a15e40388691098a1a3c1ed80e30b51078e1d6839b054a1e4c4e581e28127009c0678517075a0e6c15283a900d21ec43c98519139610b40498165061e1cb426382fb0bde038c2ea4519819e01a43d880270a2e0eb41cd82a507520c2428c851d0af213140f1807101c607442ea41e387360e8c1a883a906121e4c3ce857903c61d0228cc3a907360c241d682a5026613c43c985791396131228bc3ad07360a9425e84bb0752089c10e87650eb61da41498069033a01c4184842902d7124c077c32704f101c603884bf0976164a067c3ad0736088c10e847f019e03bc0b585190a16076408b813305560e6c1d485168a3303bc0b580cf046600941d683a9073610b41df845f055615f428bc30f08ea12ec28c851705321c4c29084ab04c2198a28cc7a30e4a12ac17d85188a2f0e6c10e822b0162138c25587130e7e1cac05082610ab9138e25f84bb001a1a941ec865888bf0094099800509c603d20b5c0270ebe1d94255816b001903be01383ad07360a9428b85230a1a14741228227043a067c2a080710f2209e4077845e8a47009c06783ad07360a9428b823308fe08ac1d483a3043a10b40498163061e0b6c16b8355056602cc02d808481df103c07787a88a431c4c17d86fe8a3b170c14987088a3712f425d86930c7a120c34a4517897e12ec1d683a90ebe1d943ad84ab0526003435283d904ce1962285c233075a0e6c2be850d0555138e11482270266044c063810c812710b411983a907460e6c0e883550125033e2c180cf0a16138c1d4839b06120eb4246811702660aac28b85198976003434a82990b5d1236118839b075a06fc28682ab05020c9c246851789561c4c28ac299048914360128227043a067c273450b804e1d9425580a489c70ea41cd830908fe009c1d683a3054a0d3c084835d8b060eb41cd82a5090e170c18a82930e121e4409984ab09c504261d1839b08fe0d3c1d483090b0e1d6c1498486819f160c08483f7019e0ea41cd830908fe0eb41ae81170266059415580e30bca0a642ba435d846211fc1d683a3073607441a984f305660aaa067c10907ee0ea41cd830908fe0eb4210815d022e04cc155858308fe033c1ae82990bc9057601283ad07460e6c0e8815d06a613cc15584e78266001407c43f787520e6c18483ad054a160c1d1839b08fe0d3c25d848707ee0a4c0e887910a7a12ac35a410987520e6c18480270452089c3af87650b0e12ac067853f08de042449e8762834b08c41df40cf88fe12fc25e84bb07460e6c35e86bf0906120432186b1017307441a94027897a12ec01383b5034a02e44f58786817302e40128027097e0ed425d84e68173069401383b501ae089c10e80b9033a033c4e287790bf61494268853a89df149426083ad07360a944a480e0855b11340a840cf8172033a0d1c1d7022d03c60a885de8173035c01381a500d21ec407887a508ea02e2078c3b5044e087407881a28493055c21f82ca834b1b8c01383b5004a12fc25d84e70492069412482ad13a2) (q (ReplayFast.packedGroup 6 0xb6a084c23104fd03c625e84a681df12fc23e40ed897612ca056c0bd015902c605e80b081d312ec25840b9897a1292049c1f1134901e612f83e0809f08541c984c909c9009e04a808a804700940138023046601e421283bf07861d14011804f097601e421284bd09260d1c0138025075a0e6c1528069128e0874172822b06ee075c057804305e2142a027c02300f210941198027004a013c1df83c30e89013e25f8079004a12ec011842508c608cc1d6839b0446087405c804f00ce024c155857d03b203b205cc079009e009c01182e505e208cc159850a809f008c03c8025084a009c119804e80f3008c25e84bb00f210a42498327068e02e43bd89390f0102e60118079138a12ec25e842909260d1c23f851700d200941d6839b054a0c9c1d48227043a0c3c0cf84e70a3a01c438989750f2101e601183ad00f208cc0138025098212fc1d480b9000603a415b40b9804e008c11983ad073602e4155807913ce130425f83a9000609a418783f101ca02ec3a840b980f2008c049c233056501e60118233004e009403c87870f0a07ec255842d008e0efc1e085bb0f0101e60118233075a0e6c1148223043a02e403c8093055604dc2be813e81270ea41cd830f004602e403c8093046615f4111821d03b2045c094816d043a089c0ce85250c6e04e422780710806162a049c21d00f202e40118233044603bc1a481d9012503be05c8023046609fc0138025098212fc1d484cf137e0fa2067c129022d02ee0388315017502e61d6839b054a0ea403c830f043a089c0ce854702da01c4292829309561e4a03cc0230466009c012842d009f0efc1e183ba8047009425f84bb07520e6c01182af075a0e6c03c877d017208c402782ab09a5013e011804f00f201a43b5802509ce13d41ba40b98046013c03c878500d21dac1d4839b06120eb4152850d01de1c1a03cc3ad073601e411880b905560a04193844a8173008c0348027009e0094099800509ce0dd407a8185037e02e419385d709fa148a05cc9e7097a12ec084849280f3009c02789e707520e6c184802300d2009426084bf097a12ec1d683a3054a143428e807906a2075c24a8117076a0fac07180710ea101e6027802300d2143428e83ad07360a9425e84bb092e075c28c404f87520e6c184802300d20eb4113821d033a013c3b587850eb206240a88525089a0a9403886370806113c2c5404f809e008c034821d044e06741d4839b061213042c1816d0a4a18ac03c82510eca1d74201895280f301a425e84bb092e06fc0eb815102ae1d5a027c02300d211fc0138025098212fc25e84bb0a2e03c40eb8495076a0fac07d816d01bd008e01380790046279c3a24023819e01e43c384bb04560eb41d4839b043a1e1418484ab008e00340ae80b904620acc155870704fa1e041fa85830166174434a856f009e008c298415d80f21e1c3c284ab0f0a089c10e81a10b66149205cc0790f0e1e1425583a907360c243be84bb07461dec1a783290b061ad203cc0790172009c4f38025098212fc25d83a907360c2c23083b509460faa084c3b5094502e60678079875a0e6c113821d00f20aac05c810902ba067c0f187790f621c5414c84d483c70e6c1d682ab07520c24113821d033e160c246851b05321c1438984cd0dfd05761cd83ad05560ea41848227043a14740ae85270f6105761d1839b069e0ea4184835c8213009c05c89e707360eb403c82ab04560e8c1148223043a0424118827d05020d4c0e88115024e004c059808482130e6c11583a3043a0d3c1fb81e303a211a205cc079017216742fe85870256154205cc079043a08a409b839b075a0aac1d1810904620a0405c8116821301e410e8229026e0e6c1d682ab07520c241fb85790a3a131203cc07904620acc1d4839b06121304113821d021206740ae87690ef21ec42bc81890a4a1344315415d82120874113819d07520e6c18484bd02da160c292862f09561204109410980f208c41cd8027004a130425f83a3044e087426e828106a6074408a840703420fac4e0815e8127152408b4079875a0e6c152807906ea010c286822b07360874049407987460e6c1a783ad054a089c10e8079033a04243b487790f6206242774109843a089c0ce810902ba0a4c3c885430ed905761d4839b0612160c243407987460e6c1a783ad054a0ea418483f70af21e4c0f189cb03a213142838390804f009425f84bd097601e40ae81f900d210a43b58495037e009c2998462804f01e40ae81f9097612f42148493068e01a43b583ad07360a94013875907521e142868707061e03ba0fcc0790f0e057411980270eb2009425f84bb075a0e6c0fc82ab0e0e105403384250ed6118c0c282b50afa14a439842b58ef6170c0ab843f04f107e60ae802700f21d6420a842503f1057601284bf09760ea41cd8475055e11d403c82b50e0e0e6c1d682ab0efa05743b583a90f0a0c24077823109a70a041938583059503be25e84bb0ef6170c038818502ae06fc077849688eb01e415a870707360eb4155877d02ba1dac0138759097e12ec3c3841508ea08c4140832705960bc423284e3037e03b608b80ed000511d63bd85c3065209e220ac07908290ad601380790eb20094273818502ba1dac2c7837482bb01e4013875900d2019c20a409383a202ba03cc15d012612fc25d8025084a) (ReplayFast.packedGroup 6 0x28e00e827b01450a9601080230542036427e808f04fa0e6c10e80b3051e130425e872b0e7e028415287ad093e011c2b98029880a00a206cc0d904bd0a96011808f078a1d441e083c509560034207874a84fb1c3c38a871309560034023840f093e1c341e0871084bf0d240844151851a025404340d9876a008413d8139076e000c129802281470edc1da813904a6000a010c4fd076e15f40518023011e08ac06c810f0a6a13741cd821d015e130411482270446049c0088041000600240d080210ea2114425589490e2a0abc2bd4021844e08740d080210a49036601183b70a1a044a051c023022e0246272807f876e000a032c2eb03f5007e011801f00ca01fc05187ab098212fc1d683a3081e0242051c0a30f5501fe06c807f04fa019412f83ad073612cc28982a9000e130425f840f004a0e8c1cd89af07c604a407d81a301ea05441a8872f0eba0cac36140d980fe08bc032825f004a0eb41cd840f0966144c154800703c60bc41df84230f2226bc1f18459025203ec06c80f50eb509f611781df804a039e21483be8153009405440b787ae0124073407f84be009403f8009016e05720cec18b08b102de01283ad073601a40ef82a906ea1dcc27a80f880ff089c10e876102a201a428481a30ee61ea4239819d025225b420b4065816e008c1178065064e0f64006807f003e1bc203fc025097a12ec1df849700d2107421181bf03ae01fc0a8876483fb108c18640b784be008c004802502ba02dc25181df875a0e6c09982a8816f097c011822f001200940f1845d077d01fe237845102ae1dd2032c01f004a01943d5807f004602a611783be80ff107421187a708de1ea2024c0250452089c024406580ca007c0518023045e01fa051c2850f2501fe1428025077e1074211878f08de13da032c6e507b20f7c12f83d7004a13041d683a30452089c139828f0516008c2d180498df6057200fc4c1097e12f41d683a3073611fc22b800d00ca007c240849f00fe028c145867f069e02a413b80490f1d02a626083ad07460a2c1cd867f069e003401284bf09760b3c28884610cf6113c13b87908147130425f83ad07460246145868080ff019414286e4803f019422b800d08fe097c01284c1097e12f425d84b507460e6c10e84850d96143c1898355069e1b1421f83730a7a192c03b83fb07fa0ac41ab8119088602442a7807f0ae6007c2308465084e0a940894091816e077c048401f896a0eb41d4839b016a07f413e84d90152007c154830b0146096427286048887130425e839b001a12fc36583a909ee113c18686b886ab12f425f84c108ae1b2c2878065004a14641df841f07f613dc23782850f1d019622b84c1097a1e341aa84430d8a0ca43cb80650a35110e25e84bf0982115c1aa86cb001a11fc1d1839b069e12dc3d4846f089e1e9c35c841f0a22110a25bc3a307360d3c04782610f010d5622b800d004a12fc25d84830902008c1aa84ab0f52023c3cb84b70ee6109c25cc46105e20b2a25bc483097e12f425c81550f4e059c20d844486ab008c23f84c1097e0e8c1cd86c30c920d3c1aa808f03a21ea43b983bb0e4d115e28b825f07b2103c0118025075a0e6c28982a9000e078c17884570f52023c25b879688af12ac22b4513804a144c26e44b3804a0a3c28984b28a371ea428cc08f0045145e207878c8a2b1d8c0a887ae8a2713940ae45038046023c1d1839b069e140c1a8451187460e6c166834e881303ec204450d89ca000a285c25d05e2141e28084f289fb10a428944ef814200a2168c25d05a213ca274c19f01ed1396114821d000e002409b44e387520e8c16682ee899704ac06e402180421c0c389818d0dfd008625d8021099617e2010c4bb062a008226ec4b3098212fc25d85ac896f0ca4165445d88ba12da26ac97f00c1134e13d834e89a31dd439481870ec5133e3ca82e30f4113360c38156807f0a8437b803e89931e9425587a2898b002408344b98906181a25bc3a90736089c10e819f085a0c32259c315098212fc25d860308061822258c54b062a039a09ec7a1027a1e92253c35f06a9129621589848947002407c44a1863e0c5c12b43ff881e0ffa246c45107c5121e23783e288fb0a4c13a447584be078a238c7250e4608b213fc27f13b226c2234c2f105ba07ea226c34b06f5112e119800286c707ac0a1822c83df126c24a836303dd106639b87350459105e0c480da882b06240a9440982ce034a203c3cd080d0db617c836c85eb0bd4121440781fe03d20bdc10502f6015a1fbc327059107a624d849303d203c20f7c1ef01e10fd609485c08777062c0ab439385d204fa1c8c49901e2085c076437b885204e2025c04b00290b6600482d886ef10741e083be86db0634036435d831a0382187c28504e90c26160805085cb0c9403042db82fe035216cc22f00050b5e0b380cc85ab082405942d382ce112215bc2e3058d0ad604a801a83ab10ac0ea8162848b0a5412242af88120dea03ac1b900e90a960d689a6850312e4238427f896e128213ec4e9072502a605a80a884d312f41b6425b8366263a12cc3150b31014e061805280a3030c028409d817e0272115c23104f902ce05e80b2815f02f4057421589821062109c4c1082d07ee11982d683f308cc16a41f184660b4a0f1c22f04b505761178258827f08cc16c41398466))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc1d6802107460a2c00e82810eaa0ed425e84bb09260c9c139427f82760eb401083a30516027c1e0827f081e0fcc00e829103c307842644291813e09fc20783c107e60eb401083a3051600742188023076a009425f84bd09761184047850305e20d5c24987a509020b2a13fc27f097612f41da8493064e04ec048809f050a09ca13fc00d02760244011809f00ce09fc3aa828189561d4213fc00d07820eb401083a3051613041cd808f069e09fc3d28285090219fa13fc3a300420e6c047834f076a009425d84bf08c2003413f84810ea909fe2608697048e16f20b5c7af097612f41da816a849312ac24087ad011e0d443cc40918042130425e83ad07460a2c124801d0122100c341424982760a1404f4091813e0eb401083a30516092418a8023098202442f54267804a057427284b08493100c2ec413b8042019c3a3409f80ce1d3203cc00901ed019e375802107860f1403c878b081e019c3c5878f098212fc25e83ad07520e8c365848508de099c3c8808f0f120bbc17186aa80cf00841d683a305160f143c783c30f16103c03386f5076a130425f84bd09760fe424f8793092604ec01083c30f160f143c783b5004a130425f84bb08de10d4219879108c2138c30880cb0b9d019e26084bf00ce1a042d1843307be08ea03cc3ad00420e8c14583c3078a0ed426084bf097a12ec04f87a1050a007401181a70f4612ac3d2849303c21a0c3408079089e138c33d41e1897612f41da8493064e100c13941a7876a009425d84bf08c20bc41e183c5011e1e5426782c6813f0a1404f413b8242174a04fc40f001a0eb401083a305160f0c1e283b5004a130425f84bb096a019c34085a3034e0f7c326809f0da6279433b831106b204ec3d6828108c213ec495867106f20a44276413b834e12ac25683ff03c204ec13f409f898212fc4f8868080f3130425f8681086619da033c4c1097e12f434185a507b61a1a021c229044e1312010c021013e010c033837300ce027c0108079081e0d543ca4079808601e408c82af013d019e03c81190086027c033840f04920abe1fd82518506045408481bf064e122a124c043013e019c207800d0956127c124825084b30a3c4d74249881e0034240835080cf010c04f806707820f0c124849f0e9d092602180470956019c1e1875100ce0f0c1e0874f076a009425d84bf08c20bc415b40eb8252044a033c043013e00841da8025097e12ec1578431093e01a425587a308c2118c178818504921dc403380eb0ebe256c070870d05420962157c2af0f4101e6021809f00f20ac4021809f00f2011c24f82ce86af1e541e0879880f3008404f804300f20d5c3ca840f07fa0dce24f8799078a1d221abc02100f20d561e1874881470254031407980f2028c021809f06a212042004351876a009425d84bf0971028e1da8025097612fc03c846105e20a0c280810880f3010c04f8079062612ac05187ad093e0d441e1875086a31e8c20783fc862700341f9804680f301e42558047093e0ac4167c3c107861d3a158c00d081e01a4157c3c50e950a960b382dd088d01e603c82518f5a028e1e2875080f3127c2004069801a011c20784de808712ec25e83b50086124c04f80210212028c03c853500d21ec2051c043097612f41da84930ea901a625d84bd076a010c2498023097e0094231818509e60a84114821d0226045409b81bf00ce131a021c09f0042010c03482af0f621d5403cc79d098212fc1d483a3078a0f0c17787af0f4a0b8c207846f0d5101a603c802107460e6c034835280f3010c193809f00420ed425e84bb07460e6c0518353092a09440df802300f20a941e18743078600940ab81850e920b2c16482f105c6145400480f707ce078a152c025054a055c0aa818505621e6c3ae87950f32002407b840f01f6121a158c4c1097e12f416582c90562103c00684550f5a258c21b86ca85631e843d1896308aa011a152c0250eae1ddc3b787710eea0024165840f08de0bc423a83e080f300941e082a50eae1ddc3b7877100120b2c20782f1001a078c2278078854b009425f84bd02ae05540c28167088e0b74164879b0eba1e5400480f7081e03ec246800c8147010c1938021055e1e743d882cb05f21cb2021c32700420ed401284bf09761184178804305961e72021c4bf004a12ec1da846308c20bc41938021097a0ea41cd8495055e06fc1858069073608740578229044e088c0cd80a300860b2c38580d90831010e150804281b3028403e40a385961c8204fc72700421e5c1da84bf09760ea41cd80d9054a1cec04f830d0f52028c3b982af0f5612ac02386bf08b60b1c0c2843302c205dc3d342af876a12f425d859681471ea41da84bd0976053405184ff037e12ac282409f854a1cec1da80210f2e036401284bf0976118c27081850f56027c1248772813f01b4165809f064e074404642a5876a00843cb80d9097a12ec15287ab0a02124a152c79704fb0cb416540a3876a028c0ab40d9804a12fc25d82f105f211843d440a3804a12fc25d81850316271a014c2f905950086010828f09fa130425f839b043a008c04782a1016609f406c82a50e5a1ec43a080a1014600a42b88451089e01b2051c4fd0046023c01082a104fa0a9439680d90e8202843d5839b043a02cc29b80a2854b1bac0108023054a12ac006804707e6) (ReplayFast.packedGroup 6 0xc5c039c385001d01c61018383010602ba034c053028e044a033c325063a119202cc32501dd013e1a381088093044c1008114807f0d841b3813e804b006c00b814b00a1008e031805f036a25fa000c00106c500860008072801f00041d8400d845a0006000800f09fa1b9c0078025001a000411883bf08461bbc02c800f004a00340008231077e107423f80210f4e145401f8491022a045c08c81290092008c09e404980020ffc1418259045500fe0078025001a000411883bf083a1e9c2798109051e0a0c01f87a107fe04640898129135d00fe0078025001a000411883bf083a11fc02c85150047279c3a74021807e1b7c02481bf00ce008417082df097a003c25d8497064e008c000811709ca04a408a8059004a003411883bf097e12d41cd8229043a0b2c03482f105e602c409b825d00e20a3c0ed816912c610dc205840d0aee104420981f7016a013a038c00f083a00fc01284bf0976054c0c2845508a603dc12d8618804300040078059055a0e6c10e802080cf12f400784bb009206fc1fb849680431d841ba80b10e1e016439d800f004a00340008231077e108c01f8227043a00840cf872705f201c2024c001001e08c40108049007e0874113800f004a00340008231077e108c0cf80670922008c279828f055a0be438c84a30252055c22a840c80e302840c5855880cf003c0118001022e1394012823100ce008412e4067897a003c25d8497064e045c094828f02ae103422a82ca80b3003c00084bd09760d342614049897e12f40aa82c7086e10e201fc001001e08c4006802513010076147822a801f000400e8229043a012401f813702260e8c007842d0736117c1a98109022e0ea4049815b12a900fe0008023046224da007c0490de2007400787730ec200fc212879700b2256c034870e80b3061c393403f8f5212ac062400f8092016401f8067045200342608025097e089c1f5810701f61bc410e8069026e151408984cb0a6a1d94255800e80d3008c00080250542001c285406780b20b0c00e803f085e1b7c02486f1000212fc25e80a50992103c03384830902055415282c8808f03ec06d403f803a106c36f80490de2011c24f803f00d2120c2688156807f01243b180230002003401284c1097e08a411383eb01f6041c06e81290256044c3888121000e00fa023c00d004a130425f807107d603ec03f804700921bc4000876301ba101403340718de2000403f80710f4101fe02486f100460004114821d00fe04642008283021208ac19382a10ac204dc048c1bf022d01fe024802300021bc4114821d022a044c0df81370ac20a8419384f280e3103c033c3fd07f604641284059803a1bc402c876f083e10943ba85c50eed0166011802500020164150801d000e0b44024875d129a1304113821d0336168202cc0490046000400e8231001a009426084bf0452089c111821d026e045c0ec8059084a15f44d583e90216155202cc229043a012409b8117037e25843ae40498002008c019c23113150086006802507520e6c01081fd077d008600681de803f075c08a401d80460034054400f86260072000c023045e000c0118001001a009426084bf0012003c0108253049e0fa4019875e801f000400480070e060eb4114805107360874059800d004a130425f822703421d940078253049e0fa4024875f003e02dc02c84eb08a20502007c00100121d94113821d0342001c38186e504e20a5c03840018dca003401284c1097e0eb41d180d700020fac1f48023000e092c127800f0516008403387130f5213dc09582970bd1019e113821d01ae00840d080ba8003008c06b86e5075a08a4113800700a2042c000824b049e019c36c80d70042089c10e80d7034201fc36d818d0ddd01fe26084bf052e18942c683db0c4d019e113821d01ae00840d0839b016612fc11482230e1a11c43d18071031a1494126844f04a9000637480d70002008412980338452089c0858266800308a411380d70216001c000800d004a0ea41cd821d034200cc186806709d60d6c0b640678452089c111821d0e1a11c43d18043831a256a019c007073600941d682a904ad008601284bf0976089c10e8465136e1182006c3b700ce00341f389a1000500360338021001a00cc0638746806700841d683a30516008400686f50046008401283ad0736044c272815d055200cc00c400d801a019c1e18023008601fa006c0670452089c00683c5021900360338021075a0e8c048828b019200343cf87a1050a008c00e809f034e0782006c6eb001a019c04880c9075a00841d1828b081e0a1404fc4c1097e12f43418681086a1832006c3ad00420e8c1458067098212f43d3840f050a0034341802300920924147816a8123029c033408f86560b22033c09f0276023c02380910046019c1da8025097e12f425d826b035219d4343824708c20a0433e426b898212fc1f8809f04d6103c033874a84d70eb401084bd0982023c04f83a305161a0c09dc285027506a6010826a811f0244011809f00ce00841da84c1097e0eb41d1828b027609fc1e383f1011e00340d482850d0219c4123867b0503113c3a841a9804a130425f84bb08c2091c1428670811f0eb401083a305160ed401284bf097a12ec1d483f3003a10141408461011e091c17785e9035219cc337810f0866125412487ae8503)) (q (ReplayFast.packedGroup 6 0x23c20a6c03d027a0bdc478413d854e04f4118898b08460f240a6819b07861ee436e81ec83370e9c180826508f2119c18a8249033608540d683f0854f04f41e187f6827b08c4126403d827a0a9c1e188fb07860edc1e4803d131623e209ec2a707820edc1e48309131607041968077029a04f4169844286130704266843f05590a9e21c82e3080a0a9c2098921125208bc184441380660f2420942a7886e2484494822f054d10de1e4841307920694003841b121609ec4444413886e249a202c43905c60b740e084cd080a104c48182d9123d104e20d85c7082510162228404888f08c415944458462070419682e3079201dc0a681a5027a106c4c5844381b2221a202c1c1099a0b741e4814d04fa0bc421f841b08ee104c23384610356101221fc2e3102110e621c843f055a08c40018009105910fe156883088730ab421c403d91f2001c474827b10f1001e003803c8873200c20082c685ef100c42f419d883a0672163c767087108de17b8237058d10e60fe8852886f106c0d2427f879a09fa184c41b061104f6099813d06ea139c0ff81d8846f08dc1eb443585ee24ba219c32b059208e413b4419865a2482048c1890122253a0cec2f903160672135c2b104d50db60c4895a80ab03ec02a42d385c60ab2165c38701d106761fc8153033a0b741694107820e118203dc2f90316055c1b6807b05950b4e23682d2882f062c294441388ee11221fac3f5022d1046090859a881b11dc230440b88ee0354204c449017302e4222440784c60852088c00d048e0734088427f880e03fc069827f01a11016105819a81db0814076440383fa04840f54401830e054c20480de83e30d8c0f84047929e06240df8153022e059c094804701a50e8e09082a086830d340844337837e09c20f6c1ed06820cdc1d143ff82420fee0c382a192ba044a0f6c4f303da042201ec2a1007a05721fcc2f9058d09ee0c3895a812713cc049822a827711b42548460820f119c105813a812709ec0498107038d0fde1958938842306c407740ad839e045a055c0ad0156084424d43f384c20f5a047c2e3011d0f7e05083de87d30984171801d803a08ea134c3c5076a0d3400f81d70212047c13443e7865a07042b043e5821603321efc2fb00d90f6e1a684f2803b0a0c00e824085af037407d82d702a90d6e17b835b07b9027e207809e87b3074c08a426984d212621ebc2f704850ec608e8114875b0dfc25343a9812a017a1d1c351001e0a6c115438b87420d9c01241ed853e0d420d3c1a7002905a60da816883d702fc061801480a307b40f5838b044207b40f5805100290e6e160828a8137081c000401b8136006a080c21b044a0404274438f851600921c5c01b058200521a8c28706a10e26142847c80e713cc0af8072815b0e0c05640b3841a02ca1c2c14700a10dee10780e886f30ed41d9846708c60c741c3830a832f065c0b0426784ce119a1b9c2ef064601721b1c35f06ce04221adc28f0a0d013e0e9831e807f0d1c027803f09e50d660e8816286af061c2d34091812203821aac11506a701240ec40db8246036a1a8c289001d01fe1e2807e80d3014c03440c7818e261a053c12d014d0c46216813883b70f0c0ed40c1885a261203ac0c100e90abe1028310838f0f4c0e3421184220aba02cc1bd00b10c962168164863f10b40b1431b850608aa18cc32705e204e205cc1f306d202e218ac21b044a066a189c1c3048d0c46247830d870203a2184c3d1077d05ae24c8497084605aa179c425060e04e2170c32904ed0aee0d581a0838b0a9400741278286049a0a5c1c502c5014e0a5805284bb0a5c13c41e383c60aec12e415f82120ae427940a983a205cc0af8163076a117c08a80d30286081c08f80a885bf08c42be4247826a04bc00640c982c606ac0b2407f83fe03540648056807f0ae4214803f08520dec03f813e817b085c0e7824b048d02460948090807b030c05e8007054200f216dc3af074a0a2a168c42102c10b3e0d981ab01ed0ac608f82da81c706b40a280e302150abe1c780b2855b0cb416442a98462000a152c31f062e078a148c2f7058d0a0604a808484ff03dc10381ab000109c6090811484d72624006425384a60a5c14c890c84cf082c074425b82f20332128c11b04a1095608a8117023e046c098800c84a721fc149888084a3047c1e680ff0786043c07981ff01a606ac00641fd824207f2127c3c3049b0f244c941dd878a07720fec113022a01240fe424b841e081408b4249840e266a123c49709361074078415d845613cc0ae825d020f0df4083422d809204da0fec12100aa07840fe80d4843b0ca416441f7822a044c06880d503ee079410e4229864a25fa0fec1e503f9089e0eb808a84470454089821d840207f60a2800c83ef03540d980d083c3048402a81b301a9077e0bc800c8127002404941db81fe03420e3c00904b906a608f8112834f0c2400d416d88c611ac18d80ee82d70e2c0764169863a25fa0adc12d022505061a3837a827b045c0f3811282770e2c074410d8956116a083c3190041036e0e38114818f0f4c00480c6819306b405740c781ea06b408b81ff016302c408b40c5871202ca05dc38d016502de1c180b2816b080c05940b1822602be0a481e7001902a60d6800c814f046c08940a5885a07ea04fc26107c9024e1e9815c80ff) (ReplayFast.packedGroup 6 0x11403587db00da1fd40b380511002062c0a94051808a01ac3dc80f30466000c002805100da03f40c181b500be06dc3fa87cf0fb601bc16c87f7013e1fb4072c0e5100600fc3fc81a70ff903f6175816900c903ce02282d90fee01f63fd82370fb501be0c2804500d6059c03681530fe901b6022806b02e205bc3dc827d001a04740ad406b808a0b643fb87db00d608dc3fd406b808a1ee416c87f700d6065c400806f0ff21f6c17d84470f9e093403e81850fda0284036406f808a1ee4035806f0fda0754051880305ba01f410e87fa80fb0254126818f130501be02282d90fee01ac0cb880108661fec119824d0006061400287db07be1f3a035c04500d61fb40378003046208cc3fc84330ff501be022806b0fda1fd416c87f7000a1f6c3e7803d01421fec0378801084a03cc1788139064e03f440181c100f903f602287f500d61fb43ed803d0ff603cc17882d90fee00143e7806f1002109409c8327007e25d43fc40f3808a1fd403587ed0fb600f43fd80050f9e0b643fb80e5100600fc12287f881cb00f43fd806f1002109405081c100fa0c9c1978139027e01cc3fc406d80da1f6a037c18b07bd01ae02287f50f720b643fb80950146017403780e508961f6c4c181bd035e027c40082fb031601aa04fc3d1084a027c166846681cb01143dc80a305ba0b643fb87fb05221f6a053c05906f1027e2128139060a0dc204cc313041a0212022c04501320b643df4099814e02641e182231312094204cc04501321f24053809f0f961f1c3e2826108de103c1f040a7808a076c3e387c5022604a409980e50f65027e05387c7013e04a4098813304d61ecc1e180e50f89027e08f80a70f6a03cc0068199062a1f1413083d7013e10943e140f387a203f40c980f2813f0f440068199049605b204cc0450302015c15e80fb0f8a027c3e34045808a048404c41a7850a02fa072c299135d02660538131026609ac0d383b70132000c00680e504b50e9613082f483a710ac0e9437f86fe0ae4007439d8236092c006414587960fb420383ea81630514112821b016102be0ff80d501a606b4057438d879210320e9c1d30357058c0d5816485ff109409f81fb06620bfc00741e3871a0b7a0d5c1ab03c6045a0a4c2b101a603540a4800c812f025c4c14371800a02541b882cd01690dd61428842816b021c05a808a86e70254013807b016a021a1b8c09502d2028a120c2930481089e1a6822686a30ed41a4835102710cd619a839286c722dc18388ac82d305a402f4351876a0d24039813e805f02540174311868e04fa132c31100e6099204dc42b139e026c1ac432d84660dcc03141e783ce08a60e7800c80cb107c03241bd837a08a2008c2c100210c4e0f28201001907de08d81f7019905ae1ed834d03ae05aa180c5e706b2074422f816f03c704541038000838f0f4c0e381e306fe003a16dc1fb075a04e2146c21f036609fa03fc2610475006e00d807e80e7006c03941098036042204dc01b0135071600d81c484d7006c135419b8036066a088c01b0221024e00d809283db006c0f6403f803600fa12ac01b062502a600d80a884a3006c12a42478036091a111c01b04a102c600d80b083ef006c11140af803602ba0aec01b03ed04ee00d815c818f006c063400180360002010c01b0041003e00d800e801b006c00640c38766127c21d813b091102fe14a82748037030c05f830107560e741d783a500360a32061c2db017f1b5406180bf002d0c96146822a863b0a5c296431581fe0f340794309852a0902180c3af074a147c36e42f783760b960a4810a81ef03dc0a280f8858f0c7419181fa832f109c0cb42bd81fe26d215dc2bb11aa106448e42bb8576248c19788d685770cac19488d881e30dc407842a781d211820f5c1cd022d05660ac83ef04c9006e0f5800f06a2006a04dc1ab07b2026c2784191832205bc0b0427f80ba01841b5809c80a7074c25240118022014a0e2c1c5055509f60e4899c84cb10b409f407386c601ca071c113019a05841e180e284b30c9415d831e828704dc0a18114841302141048164849b10b40b0417583a2022a03fc42102ea058403f8162805f005c15e802f004904261dc8109027e04e41b38073862e01ca10ac2e50891015e0c0805683fb057c0efc36f051904061e68100833b06d40c1403d846e00f203dc22f126d00f603d822f131600f40ce81df086604841fd880883bf00f43e083f70f8d067601e87f907ee1ff201ec14d033a04842018113078a04a401e89c31022203c17182c9064e0964279403d807a270c406419d86ae1eea0a6c3570fe501ee03d819d0f7e209c208814c833b01ec47883f711e901ee03d82310006111c3fb87bf0dc204840248113025a03940d380cd0132077a03dc8070fee0ffc3df403d846e01ec16c803c83370f0c13f403d80f600f441582f90316066c050806c83370eec0df83750fa901ee01e819b00f60f2c11783c11322067417c827d10060b1c1e0822f0796264417c827d0802200a0cec8010302085203dc1fd05f209f403d819c83fb218420888f6833b0f040ce88fe833700f40cd82e303f908561e180d502421f2a0fec3f910021f2c1e1840283371ffc3e486ed078607f20a6c08f105104f64bf839f013900f6219803d027a05340cd83c30ff1066e117824c829b00f409e814d0786))) (q (q (ReplayFast.packedGroup 6 0x404212816505e607ec0f488a5116a22cc19382dd12b615840a7843c8203006445b406581c2015400c806481cf0154052817a80ab013c04f83c304760384027809f07860064073812b01ba015442b40e784f6038600c809f009e066c40440a5809e027c1e183cb045e039a04fc0190fc6038404f80d7009e040400c80a51031038600c80e1013e035c4178429009e08bc1e7830703ba0bcc0fd82e702860842070c0e100321f8a070c043013d029604f804f00320ffc3e0409f808a0064404406586da2292027c10900ca013c0108876809f03840848065009e004c0968878809f03840848065009e04b404f887c80cb0424052801301c2041c400803b879e0c1c179803b00c9041e05280430fb5029608481b3055100ee01d83cb060e0bcc0528331020e060c250815a80cb0cf4032412d835609940df824a813f002421683d3013e063c0d5812d018d042600c87f8801f04241a4825f0126057c14f800e82f7006445c413b818e04ec094828f09b5003e05a836f038a003c17e81f881c3038443980e1037a05ec47188930042081a0adc263036d03860de817b01c221c41ab886681c31fcc095827b01c2062444f8021879e0c1c21282f302b607ec19e822b04ae128401041bd806605ee16c801911da051643a88e701d709ec44b404f803200fc3fc401b82e6013a00cc01904de0b64075801b033e0062075c7cf01d60bcc193825c81d70b643e787f30fb6010c4004019849205ec13780eb037a1fd40a2801882f709bc07581bd028a05ec00c87da82f705ec00cc121003105ee3e7827b0fe503ae117825901d61f4c0bd898b0fa103ae12c804504461f7c40288230f7a0484075422384b6088c1ff82288447011440982230fb9096e3da827b041109663fa80450fe6024440042498412090e3da83570f7906160c2895a828b0c1c1e7814482f71ecc0bd87d8845305ec3f54227883e0bac079422383160cdc0ab421b808a2052104c0450f750506090814112f1081e02188ee836700243f9417b82420624150401b803605ea080c17b033d006e00d82430201068606982e501a905ee121817a833f08ec2168173018205840ff81a1043e06cc0fa80cd02e60c04090827e832305e44da417b860e0bcc1e78209067e01920a2c22305160afc15c825682030c1c05282f3079e10b411782e704220abc4bb84a5078d0196052842d0322019417380ef04ce084207fc42d03a2179c124825881eb0f0c20f818102f60bac0ea84d480f3002403c83cb01fe03d410383c30202067c0d88144841b106c10641658792059204cc219013104c60dc828c825b04c409641c78442071a03cc3cd00f106462138190841f245c20d891881870ed4061420d8786102a079c3c501e5076e216833f03a20d642f3805b05aa02120d3c32f04f1049e1cc838e81db036c11481da818b075c0d1802705020d1405940bd818a1132056c32b12750226056800c8033050400c403d823a0032009c03f002500ee118821b01d9004e3fd8127007a0d041ed834d017a075c0d1801f0076004c04440bd81ae0d04144834d03ae068c05e83b1026d05ae14f8372828f0d041138013003d049e093803d807a074c462825b0b4d049e1a681d70346007c093816b041e125a01ec147007a1f6a0a3c1d30fe905060a3811281db069c0a08429068e0bcc18180ed06d21264106849284db0294178892e84d70ca412e4165884a059212dc1871115050e257848f0286045a128c38104210826183842505e60b6c0fd8209094d0596183816505e50906130824084970c9c22040eb81d60d72122c189031a223a121c3c3047705cc11d419b8012066a11dc24d015e0c7a0dec425037908b614b830e827f06240c388b680e7109409f807302710846230821108d50896110813683e30a740f8420987320822111c36106ce07e20d5c42d0355054e1608384820f0f3c2128153020d07a645a88b3093e22e2076c1e901da0e4210dc3cb06ed085621483330725083618380ec837b0f441798307037a07ea084c3490211082e19c84f284130e5c1be826d04ad06de19e81b6840b20143ee880b007a1fba000c12f026a00041898114825b04b40e1800c837b00240de41f785f615fa0a5c171029507ce142823a813f027c0b0412783e6049a0d9c1ad03660932008c113002201020fac3b5035e06d40b040d9837e0c9c06c41f18546003a078c1f501e105a60b48062836f0cc4007416588ee06dc233820b0619027e04f816483b7045c06d8246837b0d7c15281bc80f303fc03c407f84c201fc23482428133086c04c41d585da0852062c34b0189072e08f839c838f08940fb41bd8012071a0ccc1cb041103e607c8198836f106c1c641a788520c420ccc36106fd051e0a3822c832f22a40c488c08327063448d40ed870e03b20c1c3cf060e095a0bbc33f001d05a60b481fa82b70f3c21283070282041c0a9833103e1054e14f829b001e0c8417f4139884a04e2099c427060103f604a8014818b08cc0eb81a30006023401a820d018903e61cb839f09a503de1cc83a7061503ce0c0859b00ae0bdc22440e588ce118c10282ca813f03dc07c82cf062501be04a805c80db0a74115402f805e08aa035c36b05dd017e0bb82d080a30b8c10e4045808a03cc1198003000a1f3c3ed87b900a202543f682d90fee01b407287f480a3) (ReplayFast.packedGroup 6 0x1efc044c7b302321f0201dc03b01c901d606b805480b70a4402d82f5118501260c080570b360f1420d820d0091016e04988ae80a7088410f817f024a0f92024c1a101e606ec05c401f827a260a00dc01f007e006a023c197030e064a00dc01f0036007c0048047102e011c00f800906ae1f82023c0470786007c21480530092016c142881e80b701fc40e4049803e10a402480f100fe0f0c081405390321f04024c12104e2044c0df812905ad011e00f80090806014c42a801f01ae012400f8233049e014c2018009008e2182029c01f00a6016c096405380a6007c02dc42901cd014e029801f01ae0122029c01f080608cc127804710c5012610a80bd08060ac404e842901920574058811b020e034a00fc053003e01d440d401f80a601d400f80cd00f602241da83c5078609a405587d300f6035c3de8121009207b40a08113074e04dc10981c700b6207c40e87f110421f7c20782e3014215aa066c01f00ea01ec3de80c5024e1fc2044c07508061ef200fc075003e041440b401f80ea007c04483c301ba036c09081130252091c0bc85c101990226201808901bb215c42a885b01ba216200fc07502560f0c09d801f021621fa00fc3c30212048400f8119121e0fdc468413b8786243448a826107ae2292095c0750806094c09588568213216c099810910fd04ce08c8854825b100c42b412b861e216a093c81907ee207a08cc29504ea08d4184410b910a042606e8882820b0d6c3ef410181221f2a078c2850f8d01d603a80d700f601dc09082710092044c0df81370b8e071a061c40300ef0d5c3da407580ea01dc09083fb0fc101de03a8357107901d603a807702420fec3f240778f8601d603b8105083a0f14208859b00ae0604158811901f604040ea80750186210406e88428187107445980f1116101d603a827f03ae030a078c40f01e1041e098810a820b01dc0828241086a22ec45e82e3056e07cc11f830e820b01dc081810506ae0fa43f4410587e61f8a081c3570fcd037613080dd0afd04060c380de81e30ff41f1849d08da135a06ec1f3058a24e203bc05f00ee166c08d81e707ea015a067c0cf01b901de02f83c3056203fc0068077039e045c09484f90786100c1ab8844817f011c20088b706ea02fc4354077839e108c12784af093607bc24a80f100ed0346023882a81130ac402f80ff048e0222058c17902020344058810a8203046c0e581e703dd03fe08d810301a10006000811281d704fc107818d114903664578401122501ce08b811b039a003202fc1050321004e3e7807300261fea021c395024d004e00980450fe5004e00980430fb609ec3fa4043830a017a009c04300261fe43dc8043018a0c743f64043808609ac401404381b21ffc40182e3055a1fd43ed80430fda04cc40040d981d603641ab88a081b3006406c85a7030e227444d896907ce0c9c445883902d613ca06cc357112901ce00482c3008a00644728101002623e408388f700e6231c06c81c102ae061c07f40d9801200640808045020e23dc03988c7058623ac13281ab01b203fa083c00911ca024400488e5002623e409688ea8203006400488f1045a23d207fc89900122252077c8ab074a229a073c92f063224ea070c3a9033a028a064c41f05d605a2012c34f07420d8401240c7810e078c05a40c3869a0d040fe808a8127098445f406580ca23c203ec07d11e501de031835f065901b61058324806710b40e885e706b20564140833f05a9006603281d30066006403e806504da200c03680930fd901b60e887b903b6009a019c019047a011400582a90ff1006603e806503a6006414980330fda069c4014033889608cc159842d03a2179c06487b90296013c07f811d032a003200cc07d00ca1fe413281ab0392070c3dc806d036e00cc00c406580ca0e243fe4065818601f411e804500ca238c476887302560a6403b889309de2312032c04501860514061823d00c9030e03e8233000600143ed814d0fe9029601680fc81270cbc49d4079864e030a036c28700d901ce1a4807280ef0d2416f825f02be0aac1ca81e302a101ae1cf8397069d0196022805580160aa2027c0fd00560a0201dc0ef02da0e5c1bd4033885a0b1c173816f00c100862a6828f063601fa00cc255001a0474089400f80c201ac02e4009845e24dc0078055003200ec004400f85b200240cf804e801300640108033001201e44378865001e0d5c436403380121f4c004800f00ca0704019886b129e21a2019c1c107760d5c43d400f80660062004c01900ee01e40048021001e2244469827b119d003e03b80790012003c446824512b5003e03b80790012003c02188c8801f01dc03c80550012013c13d800e80f30064027834904be0d4416f815f08060a7c0ef80b4801f027c0908848801301dc00c802100aa013c063809300f2003c094828f014a024c14780c7025200241e9813b11b626bc46f40a591ba26bc470407780320084027805500ee011404f812100ca029441d88450382253c3ee40a5814a2174021884a814b070420b84cd10a1027e0898115040208941a94065808a01544128055106601540278065114606241d1884680cb0154027818b00ca0e8c3e640658436015601f8018801f0024007801980aa00643eb4055809e027c1e1823b01ce015407080a5013e006411e806506c6)) (q (ReplayFast.packedGroup 6 0xea4008800300f60b740028015824200a2008c00d0752002c00280950716010c01e400d8016001404a800d018a010c01280b4801b01ec00a8011023a001400681d701da009c0da832701460b74164807c801b0044091811d0016001404a802b05ba028c01181b500d600340e68026805701ec00a800300160014014c07d00ca08740244011801602540084015801602540908011856a00ac145839f06ce008a005c09500160044013808709e6080c05d401180160d0c00880830166045a008c00b0022044c090801280230a04005810f01fa054c15a400b828e0aa40028095005e002c07c80150502004401689b2802b00d40388116800b0254225800506920104005c087006e13ca002c0950896002c17482e7006600a40048015000a048400c8033012a112c00582e905ce00a400a804d004e04840df80030fea13343ed404d812a112c00582e905ce00cc0148017050600540018009064e048413b806480770ad4015828a8067011401d402b81fa0b0415a400b8006002c027802b0099002e04a812112f2002c15a83350735000e001809503a205d401982810706045c1548035016500f61a780b48067025404d81d102ea0a041c1834f06be0d841d480a3056a06d40b8811d001a026422f4003885a02540cc8233000600f4019404f81460ea40da8233000600ac070898d03ca013a026c0e1012a028c10b81e5009900f60a5835903a205bc01e804e807305cc01c404d811602dc042404b8096240200cc01911c9012e1428906803f0a1400f4049803223e2023c04700020062023c001002601ec00087f6808302541a480c6805702540644029805601340bb8086803f0a4c1398319125d006e20183c300a5002e1da84028003000400580c102e609340548039003d002e06b80010082002c004801b00520f0c40b83b5103e208441287df103a07dc2bf807f10460bc411c80790271002e06b80010466006c06183c3001601da020c0f5044d00ee004823312f5002e09082710006014c0898353014a0162000c00f00160484000801b01ae00ec201800a8003002c090841100b2025415a804b0002018c02e83231331000606581790001002e3e1800b001f05cc01c80a9001e0ed40b18161003f070c13f81af003d003e0b98039001d002e005807b0036035c121812100b200a401dc3c3007500a620182428017002c0b98029007325ac09083b501c500a60058173015200a41da81630392070c13f81f5038e0032014c00b02e6003e05482b100ae007a005c00f0036035c01c800b0786012402a400b880600e402b82b1001e006c023801f0302002c15d883d0052218200fc01f04fd002e15880390036002c02b8247022e07641018047001e016c0348041051e014406e405b87420e9c04e405782f204c40694047801e006c0234039801600e409080fd00960edc4a281128097048404a804b056207840884039801e006c01c8055878a011c3de805186ae02443f488b700a2230a023c047107a21841ab82f9031a043448940478202041201cc7bf0036002c02a8039001e035c02384310b36015c0c080fb034206ec0dc840900c20b7406f805b01d60a441ba82e0808f006c005805500720ac400780bd02f2034c07d81b900c20b7406f805b008e0a44028813f11490156158805f016100e6158800b001e006c06b8231017a05e402f80d307aa03ec0dc83bf00c2017421782ed06d607c42798081019d002e00d80d700160f0c02a80390093048401dc05306a900e602a800b0786003c00d803b00720aec42f80f104ed00ee01d804880ab015402cc12101fa0ad40a9811280ab003c08087bc809320f41ab8854807704041ad80ee807308dc01c400b81ae002c01d896b00aa028201dc00b001e006c0b3818100ea00ec15d8969124a1054488403b88060222005c03b001625ac007807510be034409988368077002c01d80d301aa006c06b8093037610241de897a8077002c4b5800f003610bc024805f01ae0f540d2803a8093024c005c2b1001e05e4005840300e6218409484f910a9002e00780d70806002c154803b817e1ef201cc835107a046441f400f8036035c01d8049019a019c1e1800f007204d402c812f0172091a01cc3c30352044c08b812103b207fc053827e801f00ec06b801b019a019c1db800307860ed41d98049012e08640558039006a003c140808d010a0d9405780e9069e01b41d380f7042102be1cb837d04a102ae01d80cd01ae006c03380970786012408b800f84320ed41d980ab036206bc030800f072e0c5c15340ab876a0ecc05380e508f6003a04bc0970179019e024896b01a6035415880ab04fe04c412381cb022e02bc033897e81570ac406980ab0179033601d817902fe091c06680cb022503360bc803b02fe091c0b380d70036012406680d90806028206ec3dd0fbd036608b81bf02aa208408282e301b20ab446840cd82f205fc05ec24700e701cc08940b1848e03fc0f5800c807700ec1db80b080b3087c0ec827104fe01640d783788173047c1f240b181ae25ea01dc03b12d602c403a80a08163035c00d803b0092034c04980ab843206ec0dc81ad00c2003c1cb831701d21192049c0d301f605240e680ce8077006c0c0817901260ecc1da83c30196044c08a81290a5600ea04ec2ef013a008a050c7c108661eda049c0750806) (q (ReplayFast.packedGroup 3 0x82400580010805002e003801880030004001800a800309a4000400780f608240098009001e000c1024001808a001c0068001100d003600a800d00020f144088261003a0b8c008800b109d00560068001078a20441e18905119a0b4c0088908801b00041e1880d007e001c000800d076a0082003c0170766001c0088014802f00041044015824200e404f40118002074c01f8204801b2134005c01b024200e41aa40059196000e0058005012a00341d4806f000603140d180db03ae091c013828102fa0cec01882ef002e0e9c1454003801a0ea416e800b000a000c008807b00460d9c00a82b48047002c01d800b001a) (ReplayFast.packedGroup 2 0x238045000220240018009000a012c23e4003800600140008809015a10d4446400380061eea002c007000a213420888e4800b2134408800911fa0004002808f101100260058009100d002e005842500022024409892f05f61f72005c80f0002007c4044001808a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19914 : (runProg 6 (evenMask 217) (s19914,get4 s19914 0) p19914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h53 h55 h57 h68 h69 h73 h74 h75 h85 h98 h117 h118 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u10 := (R u34 (R u2 (R u1 Z44 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s19914 := ⟨⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z6804 u4 4) u18 18) u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1600 96),(R (R (R Z2759 u50 50) u53 53) u182 182),Z5576⟩,⟨⟨Z654,Z7120,Z654,Z654⟩,(R (R Z1923 u69 69) u117 117),Z3108,Z5811⟩,⟨⟨Z1022,Z7605,Z1022,Z1022⟩,Z2223,Z3881,Z6112⟩,⟨(R u74 Z1353 74),(R u112 Z2430 112),Z5335,(R Z6584 u118 118)⟩⟩,⟨⟨⟨Z308,(R (R Z6836 u4 4) u68 68),Z308,Z308⟩,(R u96 Z1649 96),(R u113 Z2928 113),Z5679⟩,⟨⟨Z735,(R (R Z7319 u18 18) u75 75),Z735,Z735⟩,Z2016,Z3181,Z5834⟩,⟨⟨(R u85 Z1127 85),Z7775,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u112 Z2280 112),Z4843,(R Z6268 u75 75)⟩,⟨(R Z1411 u75 75),(R u112 Z2478 112),Z5381,Z6664⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z6926 u6 6) u75 75),(R Z350 u69 69),(R Z350 u69 69)⟩,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z2992,Z5738⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7395 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2071 112),(R u112 (R u96 Z3310 96) 112),Z5862⟩,⟨(R u32 Z1221 32),Z2335,Z5053,Z6348⟩,⟨Z1485,(R u113 Z2550 113),Z5413,(R (R (R Z6723 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z7007 u6 6),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u34 Z1821 34),Z3046,Z5777⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z7482 u118 118),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,Z2142,Z3616,(R (R Z5994 u4 4) u68 68)⟩,⟨(R (R Z1304 u73 73) u81 81),(R u112 Z2376 112),Z5284,(R Z6432 u118 118)⟩,⟨(R u32 Z1534 32),(R (R (R Z2649 u50 50) u51 51) u180 180),Z5529,(R (R (R Z6770 u4 4) u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z6810 u4 4) u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1604 96),(R u55 Z2807 55),Z5585⟩,⟨⟨(R Z668 u69 69),Z7171,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1959,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5815⟩,⟨⟨Z1037,Z7622,Z1037,Z1037⟩,Z2236,Z4632,Z6140⟩,⟨Z1375,(R u112 Z2434 112),Z5339,Z6604⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R (R Z6853 u4 4) u68 68),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,(R u96 Z1656 96),(R u113 Z2936 113),Z5693⟩,⟨⟨Z748,(R Z7350 u75 75),Z748,Z748⟩,(R Z2027 u119 119),Z3211,Z5847⟩,⟨⟨Z1148,Z7816,Z1148,Z1148⟩,Z2312,Z4875,(R Z6284 u75 75)⟩,⟨(R u32 Z1432 32),(R u112 Z2482 112),Z5391,(R Z6684 u118 118)⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),(R Z6933 u6 6),(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,Z1797,Z2996,Z5747⟩,⟨⟨Z924,Z7412,Z924,Z924⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3339,Z5867⟩,⟨(R u96 Z1238 96),Z2339,Z5137,(R Z6376 u18 18)⟩,⟨(R u85 Z1503 85),(R u113 Z2603 113),Z5473,(R (R (R Z6728 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨Z522,(R Z7055 u75 75),Z522,Z522⟩,(R (R Z1866 u68 68) u98 98),Z3050,Z5785⟩,⟨⟨Z970,(R Z7500 u18 18),Z970,Z970⟩,(R u74 Z2169 74),Z3758,(R (R Z6008 u4 4) u68 68)⟩,⟨Z1311,(R u112 Z2386 112),Z5291,Z6448⟩,⟨(R u96 Z1549 96),Z2675,Z5551,(R (R (R Z6776 u4 4) u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z289,(R (R Z6815 u4 4) u68 68),Z289,Z289⟩,(R u96 Z1608 96),(R u55 Z2843 55),Z5634⟩,⟨⟨(R Z695 u6 6),(R Z7305 u75 75),(R Z695 u6 6),(R Z695 u6 6)⟩,(R u55 Z1980 55),Z3150,Z5825⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z7702,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u48 Z2254 48),Z4720,Z6160⟩,⟨Z1390,(R u48 Z2462 48),Z5359,Z6624⟩⟩,⟨⟨⟨Z334,(R (R Z6862 u4 4) u68 68),Z334,Z334⟩,(R u113 (R u65 Z1704 65) 113),Z2946,Z5702⟩,⟨⟨Z774,(R Z7371 u75 75),Z774,Z774⟩,(R u48 Z2041 48),(R Z3261 u119 119),Z5854⟩,⟨(R u85 Z1185 85),Z2326,Z4893,Z6316⟩,⟨(R u96 Z1446 96),(R u112 Z2487 112),Z5396,Z6712⟩⟩,⟨⟨⟨(R Z404 u68 68),(R Z6969 u6 6),(R Z404 u68 68),(R Z404 u68 68)⟩,Z1808,Z3006,Z5763⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z7435,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z2121,Z3434,Z5872⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z2343,Z5189,(R Z6396 u18 18)⟩,⟨(R u85 Z1509 85),(R u113 Z2616 113),Z5498,(R (R Z6735 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z588 u10 10),(R Z7082 u18 18),(R Z588 u10 10),(R Z588 u10 10)⟩,Z1873,Z3075,Z5792⟩,⟨⟨Z981,(R Z7531 u18 18),Z981,Z981⟩,Z2189,Z3829,(R (R Z6028 u4 4) u68 68)⟩,⟨(R u74 Z1339 74),(R u112 Z2390 112),Z5307,Z6512⟩,⟨(R u96 Z1559 96),Z2680,Z5561,(R (R Z6782 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6831 u4 4) u68 68),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1644 96),(R (R Z2890 u118 118) u119 119),Z5651⟩,⟨⟨(R u74 Z714 74),(R (R Z7313 u18 18) u75 75),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u55 Z1996 55),(R Z3156 u117 117),Z5829⟩,⟨⟨Z1095,Z7710,Z1095,Z1095⟩,(R u112 Z2273 112),Z4778,(R Z6244 u75 75)⟩,⟨Z1404,(R u112 Z2474 112),Z5369,Z6644⟩⟩,⟨⟨⟨Z345,(R (R (R Z6918 u6 6) u18 18) u75 75),Z345,Z345⟩,(R u34 (R u2 Z1730 2) 34),Z2965,Z5707⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7376 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2058 112),(R u48 (R u32 Z3283 32) 48),Z5858⟩,⟨(R u32 Z1210 32),Z2330,Z5020,Z6328⟩,⟨(R u96 Z1456 96),(R u113 Z2512 113),Z5406,(R (R (R (R Z6717 u4 4) u6 6) u18 18) u68 68)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6986 u6 6),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1814,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5767⟩,⟨⟨Z941,Z7460,Z941,Z941⟩,(R Z2134 u73 73),Z3460,(R (R Z5960 u4 4) u68 68)⟩,⟨Z1281,(R u48 Z2360 48),Z5252,Z6416⟩,⟨Z1515,Z2645,Z5508,(R (R Z6746 u4 4) u68 68)⟩⟩,⟨⟨⟨Z622,(R Z7094 u18 18),Z622,Z622⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3086,Z5801⟩,⟨⟨(R Z988 u81 81),(R Z7538 u18 18),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2205,Z3861,(R (R Z6084 u6 6) u118 118)⟩,⟨(R u74 Z1347 74),(R u48 Z2409 48),Z5312,Z6532⟩,⟨(R u32 Z1580 32),Z2754,Z5565,(R (R (R Z6798 u4 4) u18 18) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R Z6805 u4 4) u18 18) u68 68),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R u96 Z1601 96),(R u55 Z2795 55),Z5581⟩,⟨⟨Z660,Z7122,Z660,Z660⟩,Z1924,Z3109,Z5812⟩,⟨⟨Z1028,Z7609,Z1028,Z1028⟩,Z2226,Z4572,Z6120⟩,⟨Z1355,(R u112 Z2431 112),Z5336,Z6592⟩⟩,⟨⟨⟨Z309,(R (R Z6837 u4 4) u68 68),Z309,Z309⟩,(R u96 Z1651 96),(R u113 Z2930 113),Z5681⟩,⟨⟨Z738,(R Z7331 u75 75),Z738,Z738⟩,Z2018,Z3184,Z5835⟩,⟨⟨(R u85 Z1129 85),Z7781,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u112 Z2281 112),Z4846,(R Z6270 u75 75)⟩,⟨(R u32 Z1420 32),(R u112 Z2479 112),Z5386,Z6668⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (R (R Z6927 u6 6) u75 75) u118 118),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z2993,Z5740⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7397 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2083,Z3331,Z5863⟩,⟨(R u96 Z1229 96),Z2336,Z5055,(R Z6360 u18 18)⟩,⟨(R u85 Z1497 85),(R u113 Z2552 113),Z5414,(R (R (R Z6724 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z7014 u6 6),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,Z1850,Z3047,Z5778⟩,⟨⟨Z967,(R Z7490 u18 18),Z967,Z967⟩,(R u34 Z2144 34),Z3617,(R (R Z5996 u4 4) u68 68)⟩,⟨(R (R Z1305 u73 73) u81 81),(R u112 Z2377 112),Z5286,Z6440⟩,⟨(R u32 Z1535 32),(R (R (R Z2650 u50 50) u51 51) u180 180),Z5543,(R (R (R Z6771 u4 4) u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z6811 u4 4) u68 68),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,(R u96 Z1605 96),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z5586⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7293 u18 18) u75 75),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R Z1971 u98 98) u118 118),(R (R (R Z3130 u53 53) u57 57) u189 189),Z5816⟩,⟨⟨(R Z1040 u68 68),Z7631,(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R Z2237 u75 75),Z4676,Z6144⟩,⟨Z1376,(R u112 Z2435 112),Z5353,Z6608⟩⟩,⟨⟨⟨Z331,(R (R Z6854 u4 4) u68 68),Z331,Z331⟩,(R u96 Z1657 96),(R u113 Z2937 113),Z5694⟩,⟨⟨(R Z771 u75 75),(R Z7351 u75 75),(R Z771 u75 75),(R Z771 u75 75)⟩,(R Z2028 u119 119),(R u55 Z3222 55),Z5848⟩,⟨(R u55 Z1167 55),Z2313,Z4877,(R Z6288 u75 75)⟩,⟨(R u96 Z1440 96),(R u112 Z2483 112),Z5393,(R Z6688 u118 118)⟩⟩,⟨⟨⟨Z382,(R Z6960 u6 6),Z382,Z382⟩,Z1798,Z2998,Z5748⟩,⟨⟨Z927,Z7414,Z927,Z927⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3393,Z5869⟩,⟨(R u96 Z1241 96),Z2340,Z5156,(R Z6380 u18 18)⟩,⟨Z1504,(R u113 Z2604 113),Z5480,(R (R (R Z6729 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R Z7066 u75 75),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,(R Z1869 u68 68),Z3051,Z5787⟩,⟨⟨Z972,(R Z7513 u18 18),Z972,Z972⟩,(R u74 Z2172 74),Z3759,(R (R (R Z6012 u4 4) u68 68) u118 118)⟩,⟨(R Z1330 u10 10),(R u112 Z2387 112),Z5294,Z6500⟩,⟨(R u96 Z1556 96),Z2676,Z5555,(R (R (R Z6777 u4 4) u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z293,(R (R Z6816 u4 4) u68 68),Z293,Z293⟩,(R u32 Z1633 32),(R u55 Z2844 55),Z5643⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R (R Z7309 u18 18) u75 75),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,(R u55 Z1989 55),(R Z3152 u117 117),Z5826⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z7704,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2259 48),Z4732,Z6164⟩,⟨Z1395,(R u48 Z2471 48),Z5360,Z6628⟩⟩,⟨⟨⟨Z336,(R (R Z6883 u4 4) u68 68),Z336,Z336⟩,(R u113 (R u65 Z1705 65) 113),Z2958,Z5703⟩,⟨⟨(R Z775 u75 75),(R (R Z7372 u75 75) u118 118),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u48 Z2044 48),(R Z3262 u119 119),Z5855⟩,⟨(R u85 Z1186 85),Z2327,Z4900,Z6320⟩,⟨(R u96 Z1450 96),(R u113 Z2506 113),Z5403,(R (R (R Z6713 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨(R Z405 u68 68),(R Z6970 u6 6),(R Z405 u68 68),(R Z405 u68 68)⟩,Z1809,Z3009,Z5764⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z7442,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z2130,Z3437,Z5942⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z2344,Z5227,(R Z6398 u18 18)⟩,⟨(R u85 Z1510 85),(R u113 Z2617 113),Z5503,(R (R Z6737 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z591 u4 4) u10 10),(R Z7084 u18 18),(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,(R (R (R Z1892 u33 33) u53 53) u165 165),Z3077,Z5793⟩,⟨⟨(R Z984 u81 81),(R Z7532 u18 18),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2201,Z3830,(R (R Z6040 u6 6) u75 75)⟩,⟨(R u74 Z1341 74),(R u48 Z2404 48),Z5308,(R Z6516 u118 118)⟩,⟨(R u96 Z1560 96),Z2748,Z5562,(R (R (R Z6793 u4 4) u18 18) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6832 u4 4) u68 68),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1645 96),(R u113 Z2921 113),Z5668⟩,⟨⟨(R u74 Z715 74),(R (R (R Z7315 u18 18) u75 75) u118 118),(R u74 Z715 74),(R u74 Z715 74)⟩,Z2004,(R Z3157 u117 117),Z5831⟩,⟨⟨(R u85 Z1122 85),Z7730,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u112 Z2274 112),Z4780,(R Z6252 u75 75)⟩,⟨(R Z1407 u75 75),(R u112 Z2475 112),Z5370,Z6648⟩⟩,⟨⟨⟨Z346,(R (R Z6921 u6 6) u75 75),Z346,Z346⟩,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R Z2967 u50 50) u57 57) u186 186),Z5713⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7383 u75 75) u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2061 112),(R u112 (R u96 Z3300 96) 112),Z5859⟩,⟨(R u32 Z1212 32),Z2331,Z5028,(R Z6332 u118 118)⟩,⟨(R u96 Z1457 96),(R u113 Z2513 113),Z5407,(R (R (R Z6718 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z6987 u6 6) u118 118),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1815,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5774⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z7477,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,(R Z2135 u73 73),Z3564,(R (R (R Z5968 u4 4) u68 68) u75 75)⟩,⟨Z1287,(R u48 Z2362 48),Z5255,Z6420⟩,⟨(R u32 Z1520 32),Z2646,Z5513,(R (R (R (R Z6765 u4 4) u18 18) u68 68) u75 75)⟩⟩,⟨⟨⟨Z634,Z7105,Z634,Z634⟩,Z1899,Z3088,Z5803⟩,⟨⟨Z989,(R Z7545 u18 18),Z989,Z989⟩,Z2209,Z3863,(R Z6092 u6 6)⟩,⟨Z1348,(R u48 Z2410 48),Z5330,Z6572⟩,⟨(R u32 Z1581 32),(R (R (R Z2755 u50 50) u53 53) u182 182),Z5572,(R (R (R Z6799 u4 4) u18 18) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z126 65),(R (R Z6807 u4 4) u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1602 96),(R u55 Z2796 55),Z5582⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7123 u118 118),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u34 Z1930 34),Z3115,Z5813⟩,⟨⟨Z1030,Z7612,Z1030,Z1030⟩,Z2227,Z4620,Z6128⟩,⟨Z1360,(R u112 Z2432 112),Z5337,Z6596⟩⟩,⟨⟨⟨Z310,(R (R Z6838 u4 4) u68 68),Z310,Z310⟩,(R u96 Z1652 96),(R u113 Z2933 113),Z5683⟩,⟨⟨Z739,(R Z7345 u75 75),Z739,Z739⟩,(R Z2024 u119 119),(R Z3208 u118 118),Z5836⟩,⟨⟨Z1138,Z7794,Z1138,Z1138⟩,(R u112 Z2287 112),Z4848,(R Z6272 u75 75)⟩,⟨(R u32 Z1426 32),(R u112 Z2480 112),Z5388,Z6672⟩⟩,⟨⟨⟨(R Z377 u6 6),(R (R Z6930 u6 6) u75 75),(R Z377 u6 6),(R Z377 u6 6)⟩,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z2994,Z5741⟩,⟨⟨Z920,(R Z7400 u18 18),Z920,Z920⟩,Z2084,Z3333,Z5864⟩,⟨(R u96 Z1232 96),Z2337,Z5056,(R Z6368 u18 18)⟩,⟨Z1498,(R u113 Z2557 113),Z5416,(R (R (R Z6725 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨Z518,(R Z7053 u75 75),Z518,Z518⟩,Z1852,Z3048,Z5779⟩,⟨⟨Z968,(R Z7492 u18 18),Z968,Z968⟩,(R Z2159 u10 10),Z3619,(R (R Z6000 u4 4) u68 68)⟩,⟨(R (R Z1306 u73 73) u81 81),(R u112 Z2378 112),Z5288,Z6444⟩,⟨(R u96 Z1546 96),(R (R (R Z2651 u50 50) u51 51) u180 180),Z5547,(R (R (R Z6772 u4 4) u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z287,(R (R Z6812 u4 4) u68 68),Z287,Z287⟩,(R u96 Z1606 96),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z5621⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7294 u75 75),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R Z1976 u98 98) u118 118),(R (R (R Z3131 u53 53) u57 57) u189 189),Z5823⟩,⟨⟨(R Z1041 u68 68),Z7697,(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R Z2238 u75 75),Z4708,Z6148⟩,⟨Z1380,(R u112 Z2436 112),Z5355,(R Z6612 u118 118)⟩⟩,⟨⟨⟨Z332,(R (R Z6855 u4 4) u68 68),Z332,Z332⟩,(R u96 Z1658 96),(R u113 Z2939 113),Z5695⟩,⟨⟨(R Z772 u75 75),(R Z7362 u75 75),(R Z772 u75 75),(R Z772 u75 75)⟩,(R u48 Z2032 48),(R u55 Z3229 55),Z5849⟩,⟨(R u85 Z1175 85),Z2314,Z4880,(R Z6292 u75 75)⟩,⟨(R u96 Z1444 96),(R u112 Z2484 112),Z5394,Z6704⟩⟩,⟨⟨⟨Z383,(R Z6962 u6 6),Z383,Z383⟩,Z1799,Z2999,Z5757⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z7417,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z2110,Z3394,Z5870⟩,⟨Z1254,Z2341,Z5164,(R (R Z6384 u18 18) u118 118)⟩,⟨(R u85 Z1506 85),(R u113 Z2605 113),Z5482,(R (R (R Z6730 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z7069,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,(R (R Z1870 u68 68) u98 98),Z3052,Z5788⟩,⟨⟨Z979,(R Z7514 u18 18),Z979,Z979⟩,(R u74 Z2178 74),Z3762,(R (R Z6018 u4 4) u68 68)⟩,⟨(R (R Z1333 u10 10) u18 18),(R u112 Z2388 112),Z5298,Z6504⟩,⟨(R u96 Z1557 96),Z2678,Z5558,(R (R (R Z6779 u4 4) u18 18) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6817 u4 4) u68 68),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1642 32),Z2866,Z5646⟩,⟨⟨(R u74 Z702 74),(R (R Z7311 u18 18) u75 75),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1990,(R Z3153 u117 117),Z5827⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7706,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2261 48),Z4768,Z6168⟩,⟨Z1399,(R u112 Z2472 112),Z5363,Z6632⟩⟩,⟨⟨⟨Z343,(R (R Z6885 u6 6) u75 75),Z343,Z343⟩,(R u34 (R u2 Z1725 2) 34),Z2959,Z5704⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7374 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2045 48),Z3264,Z5856⟩,⟨(R u85 Z1188 85),Z2328,Z4903,Z6322⟩,⟨(R u96 Z1451 96),(R u113 Z2508 113),Z5404,(R (R (R (R Z6715 u4 4) u6 6) u68 68) u75 75)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z6983 u6 6),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1810,Z3018,Z5765⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z7453,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R Z2131 u73 73),Z3452,(R (R (R Z5954 u4 4) u6 6) u68 68)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z2345,Z5231,(R Z6400 u18 18)⟩,⟨Z1511,(R Z2626 u119 119),Z5505,(R (R Z6739 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u75 75),(R Z7087 u18 18),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3078,Z5794⟩,⟨⟨(R Z985 u81 81),(R (R Z7534 u18 18) u118 118),(R Z985 u81 81),(R Z985 u81 81)⟩,Z2203,Z3859,(R Z6072 u6 6)⟩,⟨Z1342,(R u48 Z2405 48),Z5309,Z6524⟩,⟨(R u96 Z1561 96),Z2749,Z5563,(R (R (R Z6795 u4 4) u18 18) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R Z299 u66 66),(R (R Z6833 u4 4) u68 68),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1647 96),(R u113 Z2924 113),Z5669⟩,⟨⟨Z721,(R (R Z7317 u18 18) u75 75),Z721,Z721⟩,Z2007,Z3158,Z5832⟩,⟨⟨(R u85 Z1124 85),Z7769,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2275 112),Z4822,(R Z6260 u75 75)⟩,⟨Z1408,(R u112 Z2476 112),Z5374,Z6652⟩⟩,⟨⟨⟨(R Z348 u69 69),(R (R Z6923 u6 6) u75 75),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1765,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5726⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7385 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2065 112),(R u112 (R u96 Z3306 96) 112),Z5860⟩,⟨(R u32 Z1215 32),Z2332,Z5042,Z6340⟩,⟨(R u96 Z1458 96),(R u113 Z2518 113),Z5408,(R (R (R Z6720 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6990 u6 6),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,Z1817,Z3041,Z5775⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z7478,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,Z2136,Z3566,(R (R (R Z5974 u4 4) u18 18) u68 68)⟩,⟨Z1293,(R u48 Z2364 48),Z5269,Z6424⟩,⟨(R u32 Z1532 32),Z2647,Z5524,(R (R (R Z6766 u4 4) u68 68) u75 75)⟩⟩,⟨⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z7106,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,(R (R Z1920 u69 69) u117 117),Z3104,Z5805⟩,⟨⟨Z1017,Z7598,Z1017,Z1017⟩,Z2217,Z3874,(R Z6096 u6 6)⟩,⟨(R u74 Z1349 74),(R u112 Z2428 112),Z5332,Z6576⟩,⟨(R u32 Z1582 32),(R (R (R Z2756 u50 50) u53 53) u182 182),Z5573,(R (R (R (R Z6801 u4 4) u18 18) u68 68) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z127 65),(R (R Z6809 u4 4) u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1603 96),(R u55 Z2797 55),Z5584⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z7142,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1954,Z3121,Z5814⟩,⟨⟨(R Z1036 u68 68),(R Z7613 u118 118),(R Z1036 u68 68),(R Z1036 u68 68)⟩,Z2229,Z4628,Z6136⟩,⟨Z1374,(R u112 Z2433 112),Z5338,Z6600⟩⟩,⟨⟨⟨Z320,(R (R Z6848 u4 4) u68 68),Z320,Z320⟩,(R u96 Z1654 96),(R u113 Z2934 113),Z5684⟩,⟨⟨Z741,(R Z7347 u75 75),Z741,Z741⟩,Z2025,(R Z3210 u118 118),Z5837⟩,⟨⟨(R Z1147 u118 118),Z7795,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2295,Z4865,(R (R Z6276 u75 75) u118 118)⟩,⟨(R u32 Z1431 32),(R u112 Z2481 112),Z5389,(R Z6680 u118 118)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R (R Z6931 u6 6) u75 75),(R Z378 u4 4),(R Z378 u4 4)⟩,Z1796,Z2995,Z5742⟩,⟨⟨Z922,(R Z7402 u18 18),Z922,Z922⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3337,Z5865⟩,⟨(R u96 Z1235 96),Z2338,Z5132,(R Z6372 u18 18)⟩,⟨(R u85 Z1501 85),(R (R Z2574 u98 98) u118 118),Z5453,(R (R (R (R Z6726 u4 4) u6 6) u68 68) u118 118)⟩⟩,⟨⟨⟨Z519,(R (R Z7054 u18 18) u75 75),Z519,Z519⟩,(R Z1865 u98 98),Z3049,Z5784⟩,⟨⟨Z969,(R Z7493 u18 18),Z969,Z969⟩,(R u74 Z2166 74),Z3708,(R (R Z6004 u4 4) u68 68)⟩,⟨Z1307,(R u112 Z2385 112),Z5289,Z6446⟩,⟨(R u96 Z1547 96),Z2670,Z5548,(R (R (R Z6773 u4 4) u68 68) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z288,(R (R (R Z6813 u4 4) u68 68) u118 118),Z288,Z288⟩,(R u96 Z1607 96),(R u55 Z2841 55),Z5624⟩,⟨⟨Z671,(R Z7296 u75 75),Z671,Z671⟩,Z1977,Z3147,Z5824⟩,⟨⟨(R u85 Z1070 85),(R Z7700 u118 118),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2240 u75 75),Z4716,(R Z6152 u118 118)⟩,⟨Z1388,(R u112 Z2437 112),Z5357,Z6620⟩⟩,⟨⟨⟨Z333,(R (R Z6861 u4 4) u68 68),Z333,Z333⟩,(R u113 (R u65 Z1701 65) 113),Z2942,Z5696⟩,⟨⟨(R Z773 u75 75),(R Z7369 u75 75),(R Z773 u75 75),(R Z773 u75 75)⟩,(R u48 Z2038 48),Z3250,Z5853⟩,⟨(R u85 Z1177 85),Z2315,Z4882,Z6300⟩,⟨(R u96 Z1445 96),(R u112 Z2485 112),Z5395,Z6708⟩⟩,⟨⟨⟨Z403,(R Z6964 u6 6),Z403,Z403⟩,Z1800,Z3005,Z5760⟩,⟨⟨(R Z931 u81 81),Z7421,(R Z931 u81 81),(R Z931 u81 81)⟩,Z2115,Z3433,Z5871⟩,⟨Z1255,Z2342,Z5188,(R Z6392 u18 18)⟩,⟨(R u85 Z1507 85),(R u113 Z2615 113),Z5490,(R (R (R Z6734 u4 4) u18 18) u68 68)⟩⟩,⟨⟨⟨Z565,Z7071,Z565,Z565⟩,Z1871,Z3054,Z5789⟩,⟨⟨Z980,(R Z7520 u18 18),Z980,Z980⟩,(R Z2183 u98 98),Z3764,(R (R Z6024 u4 4) u68 68)⟩,⟨(R u74 Z1336 74),(R u112 Z2389 112),Z5302,Z6508⟩,⟨(R u96 Z1558 96),Z2679,Z5560,(R (R Z6780 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6830 u4 4) u68 68),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1643 96),(R (R Z2887 u118 118) u119 119),Z5649⟩,⟨⟨(R u74 Z703 74),(R (R Z7312 u18 18) u75 75),(R u74 Z703 74),(R u74 Z703 74)⟩,(R u55 Z1993 55),(R Z3155 u117 117),Z5828⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z7709,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2269 112),Z4774,(R Z6236 u75 75)⟩,⟨Z1401,(R u112 Z2473 112),Z5365,(R Z6636 u118 118)⟩⟩,⟨⟨⟨Z344,(R Z6892 u6 6),Z344,Z344⟩,(R u34 (R u2 Z1727 2) 34),Z2962,Z5706⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7375 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2050 48),(R u48 (R u32 Z3280 32) 48),Z5857⟩,⟨(R Z1199 u119 119),Z2329,Z4951,Z6324⟩,⟨(R u96 Z1452 96),(R u113 Z2509 113),Z5405,(R (R (R Z6716 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨(R u74 Z498 74),(R Z6984 u6 6),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1812,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5766⟩,⟨⟨Z936,Z7454,Z936,Z936⟩,(R Z2133 u73 73),Z3454,(R (R (R Z5956 u4 4) u6 6) u68 68)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R u48 Z2350 48),Z5234,Z6408⟩,⟨(R u85 Z1512 85),Z2628,Z5506,(R (R Z6740 u4 4) u68 68)⟩⟩,⟨⟨⟨Z618,(R Z7093 u18 18),Z618,Z618⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3080,Z5798⟩,⟨⟨(R Z986 u81 81),(R Z7537 u18 18),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2204,Z3860,(R Z6080 u6 6)⟩,⟨(R u74 Z1343 74),(R u48 Z2408 48),Z5310,Z6528⟩,⟨(R u32 Z1576 32),Z2750,Z5564,(R (R (R Z6797 u4 4) u18 18) u68 68)⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R (R Z6834 u4 4) u68 68) u118 118),Z300,Z300⟩,(R u96 Z1648 96),(R u113 Z2927 113),Z5674⟩,⟨⟨Z724,(R (R Z7318 u18 18) u75 75),Z724,Z724⟩,Z2014,Z3163,Z5833⟩,⟨⟨(R u85 Z1126 85),Z7773,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2279 112),Z4825,(R Z6264 u75 75)⟩,⟨(R Z1409 u75 75),(R u112 Z2477 112),Z5376,(R Z6656 u118 118)⟩⟩,⟨⟨⟨(R Z349 u69 69),(R (R Z6924 u6 6) u75 75),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1770,Z2982,Z5729⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7387 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2067 112),(R u112 (R u96 Z3309 96) 112),Z5861⟩,⟨(R u32 Z1219 32),Z2334,Z5046,Z6344⟩,⟨Z1466,(R (R u113 (R Z2521 u81 81) 113) u117 117),Z5411,(R (R (R Z6722 u4 4) u6 6) u68 68)⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z7001 u6 6),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,Z1818,Z3045,Z5776⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z7481 u118 118),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,Z2139,Z3615,(R (R Z5988 u4 4) u68 68)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u112 Z2375 112),Z5274,Z6428⟩,⟨(R u32 Z1533 32),Z2648,Z5526,(R (R (R Z6768 u4 4) u68 68) u75 75)⟩⟩,⟨⟨⟨Z647,Z7119,Z647,Z647⟩,(R (R Z1922 u69 69) u117 117),Z3105,Z5807⟩,⟨⟨Z1019,Z7604,Z1019,Z1019⟩,Z2218,Z3875,(R Z6108 u75 75)⟩,⟨(R u74 Z1350 74),(R u112 Z2429 112),Z5334,Z6580⟩,⟨(R u96 Z1599 96),(R (R (R Z2757 u50 50) u53 53) u182 182),Z5574,(R (R (R Z6803 u4 4) u18 18) u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19914 ok19914)
